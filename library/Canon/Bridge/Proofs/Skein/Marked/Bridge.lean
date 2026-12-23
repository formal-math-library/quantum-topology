/-
The correspondence of links and framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodParam
import Canon.Bridge.Proofs.Skein.Marked.ParallelLink
import Canon.Bridge.Proofs.Skein.Marked.RelationsAlgebra

/-!
# The correspondence of links and framed curves

A correspondence of classes of the two kinds of links of a marked surface takes a link to the class
of the lowered axis of good bands of it.

## Main definitions

* `Skein.MarkedBridge.IsAxisCorrespondence`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A correspondence of classes takes a link to the class of the lowered axis of good bands of
it. -/
def IsAxisCorrespondence (hB : IsDual S B)
    (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ) : Prop :=
  ∀ (T : MarkedCurves S.carrier B) (c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ)
    (a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ) (L : MarkedLink (𝓡∂ 2) B),
    IsGoodParam B c a → IsAxis B c a T.loop T.arc → L.1 = bandSystemSet c a →
      e (MarkedLinkClass.mk L) = .op (lowerClass hB (Quot.mk _ T))

end Skein.MarkedBridge
