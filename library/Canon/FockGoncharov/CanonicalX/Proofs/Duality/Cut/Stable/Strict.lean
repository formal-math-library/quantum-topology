import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Rigidity
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanA.Peel

/-!
# Strict states from the segment criterion nearby

When the segment criterion holds at a point and at the points obtained from it by adding or
subtracting each of some directions, a state whose weight at the point is zero has weight zero in
all the directions. If no other exponent of sum zero around the holes has this property, the
states are strict.

## Main results

* `Stable.strictStates_of_directions`: strict states.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IXStates

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E} {v m : E → ℤ}

/-- The weight of a state at a point with the segment criterion is not positive. -/
theorem pairing_stateShift_nonpos (h : RightLeftNonpos Γ m (shear Γ v)) {n : E → ℕ}
    (hn : n ∈ states (XTropicalPoint.ofCoord m : XTropicalPoint Γ)) :
    pairing v (stateShift Γ n) ≤ 0 := by
  rw [pairing_stateShift]
  exact sum_mul_nonpos (XTropicalPoint.ofCoord m : XTropicalPoint Γ) h hn

/-- **Strict states.** -/
theorem strictStates_of_directions {ι : Type*} (t : ι → E → ℤ)
    (h : RightLeftNonpos Γ m (shear Γ v))
    (hadd : ∀ i, RightLeftNonpos Γ m (shear Γ (v + t i)))
    (hsub : ∀ i, RightLeftNonpos Γ m (shear Γ (v - t i)))
    (hrigid : ∀ x : E → ℤ, (∀ p, (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum p = 0) →
      pairing v x = 0 → (∀ i, pairing (t i) x = 0) → x = 0) :
    SpanA.StrictStates Γ v m := by
  intro n hn
  have hn' : n ∈ states (XTropicalPoint.ofCoord m : XTropicalPoint Γ) :=
    AddSubmonoid.subset_closure hn
  refine (pairing_stateShift_nonpos h hn').lt_or_eq.imp_right fun h0 =>
    hrigid _ (Cut.holeSum_stateShift Γ n) h0 fun i => ?_
  have h1 := pairing_stateShift_nonpos (hadd i) hn'
  have h2 := pairing_stateShift_nonpos (hsub i) hn'
  rw [pairing_add_left] at h1
  rw [pairing_comm, pairing_sub_right, pairing_comm _ v, pairing_comm _ (t i)] at h2
  omega

end ConjectureProofs.FGDuality.Stable
