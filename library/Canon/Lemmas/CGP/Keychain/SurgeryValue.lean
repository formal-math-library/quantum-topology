/-
A value of the invariant `N` on three framed circles in the product of a sphere and a circle.
-/
import Canon.Lemmas.CGP.Keychain.Deformation
import Canon.Lemmas.CGP.Keychain.Instance

/-!
# A value of the invariant `N` on `S² × S¹`

Surgery on the round circle with framing `0` gives `S² × S¹`.  A class with the value of `α`, not an
integer, on the meridians of the round circle makes the presentation of three circles computable,
and the sum over the Kirby colour of degree `α` gives their value.

## Main results

* `CGP.Keychain.isSurgeryValue_loops`
-/

open AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB

noncomputable section

namespace CGP.Keychain

variable {r : ℕ} [NeZero r]

/-- **A value of `N` on `S² × S¹`.**  At an odd level `r ≥ 3` let the three circles in `S² × S¹`
over poles of the sphere be coloured `σ ^ k`, `V_0`, `V_0`, and let `α` be the value of a class of
`S² × S¹` on a loop that winds once around the circle, no integer.  Then `r ^ 3 q ^ (2 r k α)` is
the value of `N` that is computed from the surgery on the unknot with framing `0`. -/
theorem isSurgeryValue_loops (hr2 : 2 ≤ r) (hr : Odd r) (k : ℤ) {α : ℂ} (hα : ∀ m : ℤ, α ≠ m) :
    IsSurgeryValue r
      (drawing isSurgeryMap_surgeryMap loops.isLoopSystem (loopColours r k (typicalModule r 0))
        (isAnnulusOf_loops _)).graph
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (complVal isSurgeryMap_surgeryMap loops.isLoopSystem _ (isAnnulusOf_loops _))
        (windingClass (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))))
      ((r : ℂ) ^ 3 * qPow r (2 * r * k * α)) := by
  obtain ⟨δ₀, hδ₀, hlinks⟩ := RibbonDiagramB.HopfRing.exists_isPresentedBy_threeLinks
    (C := WeightModuleB r) (θ := loopAngle)
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp [loopAngle] at h ⊢ <;> norm_num)
    (fun j k => by fin_cases j <;> fin_cases k <;> simp [loopAngle] <;> norm_num)
  have hδ : 0 < min δ₀ (1 / 8) := lt_min hδ₀ (by norm_num)
  refine isSurgeryValue_of_class (fun h4 => (Nat.not_even_iff_odd.2 hr)
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4))) hα
    (isSurgeryPresentation_drawing isSurgeryMap_surgeryMap loops.isLoopSystem _
      (isAnnulusOf_loops _)) sphereLinkingNumber_corePair_tube (fun e X he => ?_) _ (fun _ => rfl) _
    (fun p u v hd μ hμ => evalLoop_meridian_loops _ _ hd μ hμ)
    (isKirbyColouredValue_loops hr2 hr hα k _ hδ ((min_le_right _ _).trans_lt (by norm_num))
      (μ := fun _ => 1) (fun _ => one_ne_zero) fun b _ => ?_)
  · obtain ⟨ρ, rfl⟩ := he.exists_ribbon
    exact hasDegree_tail_loopColours r hr k (typicalModule r 0) ρ
  · obtain ⟨h, hp⟩ := hlinks (min δ₀ (1 / 8)) ⟨hδ, min_le_left _ _⟩ (typicalModule r b)
      ![sigmaModule r k, typicalModule r 0, typicalModule r 0]
    exact ⟨_, RibbonDiagramB.IsotopicB.refl _, hp⟩

end CGP.Keychain
