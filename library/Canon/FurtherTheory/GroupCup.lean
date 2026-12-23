/-
The cup product of group cochains.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The cup product of group cochains

Let `A` and `B` be representations of a group `Γ` over a commutative ring `k`.  An `n`-cochain of
`Γ` with coefficients in `A` is a function `(Fin n → Γ) → A`, as in Mathlib's complex of
inhomogeneous cochains (`groupCohomology.inhomogeneousCochains`).

## Main definition

* `FurtherTheory.groupCup A B u v`: the cup product of a `p`-cochain `u` with coefficients in `A`
  and a `q`-cochain `v` with coefficients in `B`, a `(p + q)`-cochain with coefficients in
  `A ⊗[k] B`.
-/

open scoped TensorProduct

namespace FurtherTheory

/-- The **cup product of group cochains**: for a `p`-cochain `u` of `Γ` with coefficients in `A` and
a `q`-cochain `v` with coefficients in `B`, the `(p + q)`-cochain with coefficients in `A ⊗ B` whose
value on `x 0, …, x (p + q - 1)` is `(-1) ^ (p * q)` times the tensor of the value of `u` on the
front face `x 0, …, x (p - 1)` and the value of `v` on the back face `x p, …, x (p + q - 1)`, moved
by the product `x 0 ⋯ x (p - 1)`.

Original citation: Brown, Cohomology of Groups.
See more: Rognes, Lecture Notes on Algebraic Topology II, 4.3; Löh, Group Cohomology & Bounded
Cohomology, Definition 1.8.11
Convention: inhomogeneous cochains; the sign `(-1) ^ (p * q)` is Brown's, of the cochain `v` passing the front face; authors who omit it have `(-1) ^ (p * q)` times this product. -/
def groupCup {k Γ : Type*} [CommRing k] [Group Γ] (A B : Rep k Γ) {p q : ℕ}
    (u : (Fin p → Γ) → A) (v : (Fin q → Γ) → B) (x : Fin (p + q) → Γ) : A ⊗[k] B :=
  (-1 : k) ^ (p * q) • (u fun i => x (Fin.castAdd q i)) ⊗ₜ[k]
    B.ρ (List.ofFn fun i => x (Fin.castAdd q i)).prod (v fun j => x (Fin.natAdd p j))

end FurtherTheory
