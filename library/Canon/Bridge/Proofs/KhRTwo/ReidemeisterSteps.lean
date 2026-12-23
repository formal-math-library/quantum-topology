/-
Reidemeister steps have maps that agree.
-/
import Canon.Bridge.Proofs.KhRTwo.Products
import Canon.Bridge.Proofs.KhRTwo.ThirdDetour.Detour
import Canon.Bridge.Proofs.KhRTwo.ThirdMoves

/-!
# Reidemeister steps have maps that agree

First and second moves have maps that agree, and so have positive third moves whose disc can be
cleared.  Every isotopy is a composite of these.

## Main results

* `KhRTwo.hasAgreeingSteps_reidemeister`.
-/

noncomputable section

open FloerLinks.CyclicThird FloerLinks.MovieExist

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Having maps that agree passes to composites of clearable moves. -/
theorem isClearClosed_hasAgreeingMap (n : ℕ) :
    IsClearClosed (n := n) fun L₀ L₁ (S : Knot.LinkCobordism L₀ L₁) =>
      HoldsAlong (fun _ _ S => HasAgreeingMap S) S where
  toIsTrackStable := isTrackStable_holdsAlong isStackClosed_hasAgreeingMap
    FloerLinks.Picture.hasDrawnSlices holdsOnProducts_hasAgreeingMap hasAgreeingSteps_isotopy n
  small h D H c r hD hH hdisc hkind := by
    obtain ⟨⟨t₀, -, -, hgen⟩, hoff, -⟩ := hdisc
    obtain ⟨-, η, hη, h0, h1⟩ := id h
    simp only [IsRestingOff, h0 0 hη] at hoff
    obtain ⟨_, _, _, hT, hA⟩ := exists_hasAgreeingMap_of_kink_or_bigon (isTrace_track h hD hH)
      (by rw [h1 1 (by linarith)]; exact hH) hgen hoff hkind
    exact isStackClosed_hasAgreeingMap.holdsAlong_of_drawings holdsOnProducts_hasAgreeingMap hT hA
  third h D H c r hD hH hdisc hslide hclear :=
    have ⟨_, _, _, hT, hA⟩ := exists_hasAgreeingMap_of_isClearable h hD hH hdisc hslide hclear
    isStackClosed_hasAgreeingMap.holdsAlong_of_drawings holdsOnProducts_hasAgreeingMap hT hA

/-- **Reidemeister steps have maps that agree.** -/
theorem hasAgreeingSteps_reidemeister : HasAgreeingSteps .reidemeister :=
  holdsOnSteps_of_track FloerLinks.Picture.hasDrawnSlices
    (isClearClosed_hasAgreeingMap _).track_of_clearable

end KhRTwo

end
