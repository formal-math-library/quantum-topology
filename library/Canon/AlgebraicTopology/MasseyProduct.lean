/-
Massey products of cohomology classes of degree one.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Massey products of classes of degree one

For classes `u_1, …, u_n` of `H¹(X; R)` a defining system is a family of 1-cochains `a_{ij}`,
`0 ≤ i < j ≤ n`, `(i, j) ≠ (0, n)`, with `a_{i,i+1}` a cocycle representing `u_{i+1}` and
`δ a_{ij} = ∑_{i<l<j} a_{il} ∪ a_{lj}`.  The Massey product `⟨u_1, …, u_n⟩` is the set of the
classes of the cocycles `∑_{0<l<n} a_{0l} ∪ a_{ln}`; it is defined when it is not empty.

## Main definitions

* `AlgebraicTopology.IsMasseyProduct u m`: the class `m` belongs to `⟨u_1, …, u_n⟩`.
-/

universe u v

namespace AlgebraicTopology

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The class `m ∈ H²(X; R)` belongs to the **Massey product** `⟨u 0, …, u (n - 1)⟩` of classes
of degree one, in Dwyer's formulation: there is a defining system `a` of 1-cochains, with
`a i (i + 1)` a cocycle representing `u i` and `δ (a i j) = ∑_{i<l<j} a i l ∪ a l j` for every
`i < j ≤ n` with `(i, j) ≠ (0, n)`, such that the cocycle `∑_{0<l<n} a 0 l ∪ a l n` represents
`m`.  The product is defined when some class belongs to it; for `n = 2` it is the cup product.

See more: garoufalidis-levine-tree-level-invariants p.20
See more: garoufalidis-levine-tree-level-invariants p.5
Convention: classes are numbered from 0; δ is the coboundary (δφ)(σ) = φ(∂σ), and in degree one Dwyer's formulation has no further sign; the source has n ≥ 2, and for n < 2 the sum is empty and m is zero. -/
def IsMasseyProduct {n : ℕ} (u : Fin n → singularCohomologyB R X R 1)
    (m : singularCohomologyB R X R 2) : Prop :=
  ∃ a : ℕ → ℕ → singularCochain X R 1,
    (∀ i : Fin n, ∃ α : singularCocyclesB R X R 1,
      (α : singularCochain X R 1) = a i (i + 1) ∧ Submodule.Quotient.mk α = u i) ∧
    (∀ i j : ℕ, i + 1 < j → j ≤ n → ¬(i = 0 ∧ j = n) →
      singularCoboundary R X R 1 (a i j) =
        ∑ l ∈ Finset.Ioo i j, cochainCup (LinearMap.mul R R) 1 1 (a i l) (a l j)) ∧
    ∃ b : singularCocyclesB R X R 2,
      (b : singularCochain X R 2) =
          ∑ l ∈ Finset.Ioo 0 n, cochainCup (LinearMap.mul R R) 1 1 (a 0 l) (a l n) ∧
      Submodule.Quotient.mk b = m

end AlgebraicTopology
