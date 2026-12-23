/-
Classes of links with a null square.
-/
import Canon.Bridge.Proofs.Skein.Marked.Bridge
import Canon.Bridge.Proofs.Skein.Marked.Sweep.LinkSquare
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.Main
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Vanishing

/-!
# Classes of links with a null square

When the tangle of the axis of good bands of a link is isotopic to one with a null square over a
boundary circle, a correspondence of classes takes the link into the kernel of the passage to the
reduced algebra of tangles.

## Main results

* `Skein.MarkedBridge.toReduced_tangleSkein_eq_zero_of_isNullSquare`
* `Skein.MarkedBridge.toReduced_tangleSkein_eq_zero_of_hasBoundaryParallelArc`
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A link one of whose tangles has a null square over a boundary circle goes to zero. -/
theorem toReduced_tangleSkein_eq_zero_of_isNullSquare (hB : IsDual S B)
    {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ} (he : IsAxisCorrespondence hB e)
    (R : Type*) [CommRing R] (A : Rˣ) {T : MarkedCurves S.carrier B}
    {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ} {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ}
    {L : MarkedLink (𝓡∂ 2) B} (hg : IsGoodParam B c a) (hax : IsAxis B c a T.loop T.arc)
    (hL : L.1 = bandSystemSet c a) {α : Canon.Skein.StatedTangle S.punctured}
    (hiso : (T.toTangle hB).IsIsotopic α) (hα : S.IsLink α) {π : ℝ × ℝ → S.carrier}
    (hπ : IsBoundaryStrip S π) (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain)
    (hd : ∀ θ, depthVelocity π θ 0 ≠ 0)
    (hi : ∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0)))
    {x : α.End → ℝ × ℝ}
    (hx : ∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p))
    {i : Fin α.numArcs} {w : ℝ → ℝ × ℝ} {Q : ℝ × ℝ → S.carrier × ℝ}
    (hQ : IsNullSquare π α i x w Q) :
    S.toReducedSkeinAlgebra R A (tangleSkein R A e (MarkedLinkClass.mk L)) = 0 := by
  obtain ⟨π', β, i', δ, x', Q', hiso', hβ, hstr, hQ'⟩ :=
    exists_straightened hB.boundaryMarked hπ hs hd hi hα hx hQ
  have hc : CorrespondsTo e L β := by
    refine ⟨hβ, ?_⟩
    rw [he T c a L hg hax hL]
    exact Quotient.sound (hiso.trans _ _ _ hiso')
  rw [hc.tangleSkein_eq R A]
  exact hQ'.toReduced_mk_eq_zero hstr hB.boundaryMarked R A hβ

/-- **A link with an arc parallel to the boundary goes to zero** in the reduced algebra of
tangles. -/
theorem toReduced_tangleSkein_eq_zero_of_hasBoundaryParallelArc (hB : IsDual S B)
    {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ} (he : IsAxisCorrespondence hB e)
    (R : Type*) [CommRing R] (A : Rˣ) (L : MarkedLink (𝓡∂ 2) B) (h : L.HasBoundaryParallelArc) :
    S.toReducedSkeinAlgebra R A (tangleSkein R A e (MarkedLinkClass.mk L)) = 0 := by
  obtain ⟨n, m, c, a, L', loop, arc, hT, hgp, hL', hcl, π, i, w, Q, x, hπ, hs, hd, hi, hx, hQ⟩ :=
    exists_nullSquare_of_hasBoundaryParallelArc S.orientation hB h
  rw [hcl]
  exact toReduced_tangleSkein_eq_zero_of_isNullSquare hB he R A
    (T := ⟨n, m, loop, arc, hT.1⟩) hgp hT hL' (.refl _) (MarkedCurves.isLink_toTangle hB _)
    hπ hs hd hi hx hQ

end Skein.MarkedBridge
