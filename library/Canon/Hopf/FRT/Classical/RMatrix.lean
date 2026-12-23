/-
The standard R-matrices of the classical series.
-/
import Canon.Hopf.FRT.Classical.Datum
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The standard R-matrices of the classical series

The standard matrices `R` of types `A`, `B`, `C` and `D` on the square of the vector
representation, and the matrix of the invariant form in the types with a form. A parameter `t` is
given, with `q = t ^ scale`: `t` is a square root of `q` in type `B` and is `q` otherwise.
-/

namespace ClassicalSeries

/-- The `a`-th entry of `ρ`, times `scale`: the vector `(n - 1/2, …, 1/2, 0, -1/2, …)` doubled in
type `B`, `(n, …, 1, -1, …, -n)` in type `C`, `(n - 1, …, 0, 0, …, 1 - n)` in type `D`, and zero
in type `A`, where it does not occur. -/
def rhoExponent : (S : ClassicalSeries) → (n : ℕ) → Fin (S.dim n) → ℤ
  | A, _, _ => 0
  | B, n, a => if (a : ℕ) < n then 2 * (n - a : ℤ) - 1 else
      if (a : ℕ) = n then 0 else 1 - 2 * (a - n : ℤ)
  | C, n, a => if (a : ℕ) < n then (n - a : ℤ) else (n - a - 1 : ℤ)
  | D, n, a => if (a : ℕ) < n then (n - a - 1 : ℤ) else (n - a : ℤ)

variable {k : Type*} [Field k]

/-- The sign `ε` of an index: `-1` on the second half in type `C` and `1` otherwise. -/
def formSign (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) : k :=
  if S = C ∧ n ≤ (a : ℕ) then -1 else 1

/-- The standard `R`-matrix of a classical series on the square of the vector representation,
in the normalisation of Faddeev, Reshetikhin and Takhtajan: the `R` of the relations
`R T₁ T₂ = T₂ T₁ R` of the FRT bialgebra. A multiple `c R` is the action of the universal R-matrix,
with `c ^ n = q⁻¹` in type `A` and `c = 1` in the other types. `R` carries the coproduct of the
quantum group to the opposite one and satisfies `R₁₂R₁₃R₂₃ = R₂₃R₁₃R₁₂`; the transposition `τ`
after it satisfies the braid relation and has the eigenvalue `q` of the quantum exterior algebra.
Its entry at the row `(i, j)` and the column `(a, b)` is the coefficient of `E i a ⊗ E j b`. With
`q = t ^ scale` and `i' = N - 1 - i` for indices from zero it is, in type `A`,
`q ∑ E ii ⊗ E ii + ∑_{i ≠ j} E ii ⊗ E jj + (q - q⁻¹) ∑_{i > j} E ij ⊗ E ji`; in the other types
the middle sum leaves out `j = i'`, the first has `i ≠ i'`, there are the further terms
`q⁻¹ ∑_{i ≠ i'} E ii ⊗ E i'i'`, `E mm ⊗ E mm` at the middle index `m = m'` of type `B`, and
`- (q - q⁻¹) ∑_{i > j} q ^ (ρ i - ρ j) ε i ε j E ij ⊗ E i'j'`.

See more: sikora-skein-theory-su p.14
See more: chari-a-n-pressley-quantum-affine-algebras p.4
See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
(3.4.8) for A; (3.10.1) for B, C, D (after Faddeev–Reshetikhin–Takhtajan, 1990); Hu, Hu,
Double-bosonization and Majid's conjecture, (I), arXiv:1505.02612, Definition 2.1)
See more: crampe-d-andecy-fused-braids-centralisers p.27
Convention: sources differ by τ and, in type A, a scalar: this is FRT's R, not flipped, without the scalar q^(-1/n): Ř of Crampé–d'Andecy is τ ∘ R, Sikora's image of the universal R-matrix is q^(-1/n) R; types B, C, D from FRT §1.4; q = t ^ scale, q ^ ρ i = t ^ rhoExponent i; indices from 0. -/
def rMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    Matrix (Fin (S.dim n) × Fin (S.dim n)) (Fin (S.dim n) × Fin (S.dim n)) k :=
  let q : kˣ := t ^ S.scale
  Matrix.of fun x y =>
    (if y.1 = x.1 ∧ y.2 = x.2 then
      if x.1 = x.2 then (if S ≠ A ∧ x.1 = x.1.rev then 1 else (q : k))
      else (if S ≠ A ∧ x.2 = x.1.rev then (↑q⁻¹ : k) else 1)
    else 0) +
    (if y.1 < x.1 ∧ x.2 = y.1 ∧ y.2 = x.1 then (q : k) - ↑q⁻¹ else 0) -
    (if S ≠ A ∧ y.1 < x.1 ∧ x.2 = x.1.rev ∧ y.2 = y.1.rev then
      ((q : k) - ↑q⁻¹) * ((t ^ (S.rhoExponent n x.1 - S.rhoExponent n y.1) : kˣ) : k) *
        (S.formSign n x.1 * S.formSign n y.1)
    else 0)

/-- The matrix of the invariant form of types `B`, `C` and `D`: `C i j = ε i δ i' j q ^ ρ j`.

See more: standard notion (Isaev, Lectures on quantum groups and Yang-Baxter equations, arXiv:2206.08902,
(3.11.19), (3.11.24) and (3.11.31) (after Faddeev–Reshetikhin–Takhtajan, 1990))
Convention: q ^ ρ j = t ^ rhoExponent j as for the R-matrix; type A has no form and gets the reversal matrix. -/
def formMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
  Matrix.of fun i j =>
    if j = i.rev then S.formSign n i * ((t ^ S.rhoExponent n j : kˣ) : k) else 0

end ClassicalSeries
