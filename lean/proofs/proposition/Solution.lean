-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Quantum.Algebra.CStarDeBruinSharma

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open D5.S3.Quantum.Algebra.CStarSchoenberg

universe u

private theorem deBruinSharmaMatrixDefect :
    ((2 / (3 : ℂ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
      (((3 : ℂ) - 4) / 3) • (∑ j, (a j * star (a j)) * (a j * star (a j)))) -
      (∑ k, (b k * star (b k)) * (b k * star (b k))) =
        (-4 / 27 : ℂ) • Matrix.single 0 0 (1 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a, b, u, Matrix.single, y, Fin.sum_univ_succ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, map_ofNat, map_natCast,
      Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, dotProduct]

private theorem deBruinSharmaCounterexample : ¬ wishpool_target_prop.{u} := by
  intro h
  let e : Fin 2 ≃ ULift.{u} (Fin 2) := Equiv.ulift.symm
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hStar (M : Matrix (Fin 2) (Fin 2) ℂ) : star (f M) = f (star M) := rfl
  have hFactor (z : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) :
      deBruinSharmaDerivative (fun j => f (a j)) z =
        3 • deBruinSharmaOrderedProduct (List.ofFn fun k : Fin 2 => z - f (b k)) := by
    let w := f.symm z
    have hz : z = f w := (f.apply_symm_apply z).symm
    rw [hz]
    have hw := congrArg f (factorization w)
    simpa [orderedDeriv, deBruinSharmaDerivative, deBruinSharmaOrderedProduct,
      Fin.sum_univ_succ, List.ofFn_succ, map_ofNat, map_nsmul, three_nsmul] using hw
  have hSum : (∑ j, f (a j)) = 0 := by rw [← map_sum, sum_a, map_zero]
  have hLeft := (h (Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) 3 (by decide)
    (fun j => f (a j)) (fun k => f (b k)) hFactor hSum).1
  dsimp only at hLeft
  simp only [hStar, ← map_mul, ← map_sum, ← map_smul, ← map_add] at hLeft
  have hPositive := (Matrix.le_iff.mp hLeft).submatrix e
  rw [← map_sub] at hPositive
  have reindexBack (M : Matrix (Fin 2) (Fin 2) ℂ) : (f M).submatrix e e = M := by
    ext i j
    change M (e.symm (e i)) (e.symm (e j)) = M i j
    simp
  rw [reindexBack] at hPositive
  simp only [Nat.cast_ofNat] at hPositive
  rw [deBruinSharmaMatrixDefect] at hPositive
  exact negative_e11_not_posSemidef (-4 / 27) (by norm_num) (by simpa using hPositive)

theorem wishpool_disproof : ¬ wishpool_target_prop := deBruinSharmaCounterexample
