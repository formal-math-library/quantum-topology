/-
The integral over flat bundles as a sum over representatives.
-/
import Canon.Lemmas.FiniteGauge.BundleIntegralGauge

/-!
# The integral over flat bundles on representatives

The integral over flat bundles is a sum over the classes of path transports, each taken on
the member that `Quotient.out` gives.  For a gauge invariant function it is the sum over any
family of path transports that meets every class exactly once.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The integral over flat bundles as a sum over any family of path transports which
meets every class once. -/
theorem bundleIntegral_eq_finsum_of_bijective (B : Set X) (C : Set (PathTransport X Γ))
    (F : PathTransport X Γ → ℂ)
    (hF : ∀ (ρ : PathTransport X Γ) (k : X → Γ), ρ ∈ C → ρ.gauge k ∈ C → (∀ x ∈ B, k x = 1) →
      F (ρ.gauge k) = F ρ)
    {K : Type*} (r : K → C)
    (hr : Function.Bijective fun i => Quotient.mk (gaugeSetoid B C) (r i)) :
    bundleIntegral B C F = ∑ᶠ i, F (r i).1 /
      (Nat.card {k : X → Γ // (∀ x ∈ B, k x = 1) ∧ (r i).1.gauge k = (r i).1} : ℂ) := by
  let e : K ≃ Quotient (gaugeSetoid B C) := Equiv.ofBijective _ hr
  rw [bundleIntegral_eq_finsum_of_rep B C F hF (fun c => r (e.symm c)) fun c =>
    e.apply_symm_apply c]
  exact finsum_comp_equiv e.symm (f := fun i => F (r i).1 /
    (Nat.card {k : X → Γ // (∀ x ∈ B, k x = 1) ∧ (r i).1.gauge k = (r i).1} : ℂ))

end FiniteGauge
