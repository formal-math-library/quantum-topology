/-
The hump framed by a sign as the closure of one crossing.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Unknot.FramedType
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureKnot

/-!
# The hump as a closed kink

The hump is an unknot, so with the framing `±1` it is a closure of the one crossing of that sign
on two strands, with both positions on its only component.

## Main results

* `Kontsevich.Invariance.exists_isLabelledClosure_hump`
-/

noncomputable section

open Canon

namespace Kontsevich.Invariance

/-- The hump has a framing with number `ε` in which it closes the crossing of sign `ε` on two
strands. -/
theorem exists_isLabelledClosure_hump (ε : ℤˣ) :
    ∃ (fr : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3))
      (hfr : ∀ i, IsFraming (hump.toPeriodOne.curve i) (fr i)),
      (∀ i, (⟨hump.toPeriodOne, fr, hfr⟩ : SpatialFramedLink).framingNumber i = ε) ∧
      (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)).IsLabelledClosure ⟨hump.toPeriodOne, fr, hfr⟩
        (fun _ => (0 : Fin 1)) := by
  obtain ⟨fr, hfr, hn⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply hump.toPeriodOne fun _ => (ε : ℤ)
  refine ⟨fr, hfr, hn, ?_⟩
  have hu : Knot.unlink 1 = Knot.unknot := by
    refine Knot.Link.ext fun i t => ?_
    change Knot.unlinkCurve i t = Knot.unknotCurve t
    simp [Knot.unlinkCurve, Knot.unknotCurve, Fin.fin_one_eq_zero i]
  have hiso : hump.toPeriodOne.IsIsotopic (Link.unlink 1) := by
    have h := (Knot.Link.isIsotopic_toPeriodOne unknot_isotopic_hump).symm
    rwa [← hu, Knot.Link.toPeriodOne_unlink] at h
  set F : SpatialFramedLink := ⟨hump.toPeriodOne, fr, hfr⟩
  have hclosed : (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)).IsFramedClosure F := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · refine ⟨[(0, true)], ?_, ?_⟩
      · simp [BraidGroup.ofWord]
      have hF : CircleFraming.plusUnknot.IsIsotopic F :=
        (SpatialFramedLink.isIsotopic_of_isIsotopic_unlink_one hiso (Canon.Link.isIsotopic_refl _)
          hn fun i => CircleFraming.framingNumber_plusUnknot i).symm
      obtain ⟨L', hL', hiso'⟩ := KnotExample.curl_representsFramed_plusUnknot
      exact LinkDiagram.RepresentsFramed.of_isIso ⟨L', hL', hiso'.trans hF⟩
        MelvinMorton.curl_isIso_closureDiagram
    · refine ⟨[(0, false)], ?_, ?_⟩
      · simp [BraidGroup.ofWord]
      have hF : CircleFraming.twistedUnknot.IsIsotopic F :=
        (SpatialFramedLink.isIsotopic_of_isIsotopic_unlink_one hiso (Canon.Link.isIsotopic_refl _)
          hn fun i => CircleFraming.framingNumber_twistedUnknot i).symm
      obtain ⟨L', hL', hiso'⟩ := KnotExample.curlMirror_representsFramed_twistedUnknot
      refine LinkDiagram.RepresentsFramed.of_isIso ⟨L', hL', hiso'.trans hF⟩ ?_
      exact ⟨by decide, Equiv.refl _, by decide, by decide⟩
  obtain ⟨f, hf⟩ := BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.1 hclosed
  have hone : Subsingleton (Fin F.numComponents) := Fin.subsingleton_one
  rwa [show (fun _ => (0 : Fin 1)) = f from funext fun p => Subsingleton.elim _ _]

end Kontsevich.Invariance

end
