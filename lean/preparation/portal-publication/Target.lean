import Mathlib.Analysis.Matrix.Order

open scoped BigOperators

universe u

/-- Multiply the factors in their given order. The empty case is unused for degrees at least two. -/
def deBruinSharmaOrderedProduct {A : Type*} [Mul A] [Zero A] : List A → A
  | [] => 0
  | x :: xs => xs.foldl (· * ·) x

/-- Sum the ordered products obtained by removing one factor at a time. -/
def deBruinSharmaDerivative {A : Type*} [NonUnitalRing A] {d : ℕ}
    (a : Fin d → A) (z : A) : A :=
  ∑ j : Fin d, deBruinSharmaOrderedProduct ((List.ofFn fun i => z - a i).eraseIdx j)

/-- Krishna's C*-algebraic de Bruin–Sharma Conjecture, Conjecture 2.3. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d : ℕ), 2 ≤ d → ∀ (a : Fin d → A) (b : Fin (d - 1) → A),
    (∀ z : A, deBruinSharmaDerivative a z =
      d • deBruinSharmaOrderedProduct (List.ofFn fun k => z - b k)) →
    (∑ j, a j) = 0 →
    let leftA := fun j => a j * star (a j)
    let leftB := fun k => b k * star (b k)
    let rightA := fun j => star (a j) * a j
    let rightB := fun k => star (b k) * b k
    ((∑ k, leftB k * leftB k) ≤
      (2 / (d : ℂ) ^ 2) • ((∑ j, leftA j) * (∑ j, leftA j)) +
      (((d : ℂ) - 4) / d) • (∑ j, leftA j * leftA j)) ∧
    ((∑ k, rightB k * rightB k) ≤
      (2 / (d : ℂ) ^ 2) • ((∑ j, rightA j) * (∑ j, rightA j)) +
      (((d : ℂ) - 4) / d) • (∑ j, rightA j * rightA j))
