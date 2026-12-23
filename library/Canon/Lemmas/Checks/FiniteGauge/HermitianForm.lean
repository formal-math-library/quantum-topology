/-
The hermitian form of a state space may be written on any flat bundles that represent the classes.
-/
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# The terms of the hermitian form of a state space

In the hermitian form of the state space of a closed manifold every isomorphism class of flat
bundles has one term.  The phases that the two states take up under a gauge transformation cancel,
so the term is the same on all path transports of a class, and the form may be written on any
representatives.

## Main statements

* `Checks.HermitianForm.conj_apply_gauge_mul_apply_gauge`
* `Checks.HermitianForm.apply_eq_finsum_of_representatives`
-/

open AlgebraicTopology BordismB FiniteGauge FiniteGauge.StateSpace
open scoped ComplexConjugate

namespace Checks.HermitianForm

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {S : ClosedOrientedManifold d}

/-- The product of a state with the conjugate of another one does not change under gauge
transformations. -/
theorem conj_apply_gauge_mul_apply_gauge (f f' : StateSpace α hα S)
    (τ : PathTransport S.carrier G) (k : S.carrier → G) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    conj (f (τ.gauge k) y) * f' (τ.gauge k) y = conj (f τ y) * f' τ y := by
  have h := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f).2.1 τ k y hy
  have h' := (Subtype.property (p := fun t => t ∈ stateSubmodule α S) f').2.1 τ k y hy
  change f (τ.gauge k) y = _ * f τ y at h
  change f' (τ.gauge k) y = _ * f' τ y at h'
  rw [h, h', map_mul, mul_mul_mul_comm, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    inv_mul_cancel, Circle.coe_one, one_mul]

/-- The hermitian form of a state space is the sum of its terms on any path transports that
represent the isomorphism classes of flat bundles. -/
theorem apply_eq_finsum_of_representatives {B : StateSpace α hα S → StateSpace α hα S → ℂ}
    (hB : IsInner B) {y : singularChain S.carrier d}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (r : Quotient (gaugeSetoid (G := G) (∅ : Set S.carrier) Set.univ) →
      (Set.univ : Set (PathTransport S.carrier G))) (hr : ∀ c, ⟦r c⟧ = c)
    (f f' : StateSpace α hα S) :
    B f f' = ∑ᶠ c, conj (f (r c).1 y) * f' (r c).1 y /
      (Nat.card {k : S.carrier → G // (∀ x ∈ (∅ : Set S.carrier), k x = 1) ∧
        (r c).1.gauge k = (r c).1} : ℂ) :=
  (hB y hy f f').trans (bundleIntegral_eq_finsum_of_rep _ _ _
    (fun τ k _ _ _ => conj_apply_gauge_mul_apply_gauge f f' τ k hy) r hr)

end Checks.HermitianForm
