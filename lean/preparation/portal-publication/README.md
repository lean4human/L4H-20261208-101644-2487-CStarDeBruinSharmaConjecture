# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The C*-Algebraic de Bruin–Sharma Conjecture (Krishna, Conjecture 2.3)

## Original statement

    Under the assumptions below, do both inequalities hold in the C*-order for every such choice?
    
    $$
    \sum_{k=1}^{d-1}(b_k b_k^*)^2
    \le \frac{2}{d^2}\left(\sum_{j=1}^{d}a_j a_j^*\right)^2
         +\frac{d-4}{d}\sum_{j=1}^{d}(a_j a_j^*)^2
    $$
    
    $$
    \sum_{k=1}^{d-1}(b_k^* b_k)^2
    \le \frac{2}{d^2}\left(\sum_{j=1}^{d}a_j^* a_j\right)^2
         +\frac{d-4}{d}\sum_{j=1}^{d}(a_j^* a_j)^2.
    $$

## Source or original work

    K. Mahesh Krishna, *C\*-algebraic Schoenberg Conjecture*, arXiv:2206.06653v1 (submitted 14 June 2022), §2, Conjecture 2.3, p. 3. The ordered derivative is defined at the start of §2 on p. 2. Krishna records the degree-two case.

## Definitions and assumptions

    Let $A$ be a complex C*-algebra with its C*-order, and let $d\ge 2$ be an integer. Choose ordered lists $a_1,\ldots,a_d$ and $b_1,\ldots,b_{d-1}$ in $A$ with $\sum_{j=1}^{d}a_j=0$. Form $P(z)=(z-a_1)\cdots(z-a_d)$ and define its ordered derivative
    
    $$
    P'(z)=\sum_{j=1}^{d}
     (z-a_1)\cdots\widehat{(z-a_j)}\cdots(z-a_d).
    $$
    
    The hat omits that factor and each remaining product keeps its given order. Assume
    
    $$
    P'(z)=d(z-b_1)\cdots(z-b_{d-1})\quad\text{for every }z\in A.
    $$
