/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OrientedTurnedExterior
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.System
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.ExteriorBook
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map

/-!
# Systems carried by the cut book onto an exterior are oriented

The cut book of the layout of a presentation is the exterior, and right of the box about the slots
it lies over the turned disc of the binding.  So a system on the cut book with the tetrahedra of
the cut system among its own is oriented after it is carried onto the exterior, also followed by a
homeomorphism homotopic to the identity through maps that keep the boundary.

## Main results

* `FieldTheoryResults.CutOrientation.isOriented_map_exteriorBook`: orientation of the carried system.
-/

open Set Function CategoryTheory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookFlips bookLayering turnedLayering)
open SurgeryHQFT (Filling SurgeryPresentation)
open FurtherProofs.HQFTComparison (ExteriorData)
open CutExterior (exteriorBook)
open RimSystem (IsPart)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (D : ExteriorData P)

/-- **A system on the cut book with the cut system as a part is oriented on the exterior**, after
the book is moved along a homotopy from the identity that keeps the boundary. -/
theorem isOriented_map_exteriorBook [ConnectedSpace D.cob.W] [T2Space (CutBook Q.word ∅)]
    [T2Space (CutBook Q.word Q.layout.rects)]
    {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
    {B : Set (CutBook Q.word Q.layout.rects)} {U : TetraSystem (CutBook Q.word Q.layout.rects) B}
    {ι₁ : Fin (Layering.cutSystem (isBookMap_turnedBook Q.word)
      (Q.layout.isCutMap hd hd₀)).card → Fin U.card}
    (h₁ : IsPart (Layering.cutSystem (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀)) U
      ⟨Subtype.val, continuous_subtype_val⟩ ι₁)
    (he : exteriorBook Q D '' B = (𝓡∂ (2 + 1)).boundary D.cob.W)
    (h : D.cob.W ≃ₜ D.cob.W)
    (F : ContinuousMap.Homotopy (ContinuousMap.id D.cob.W) (h : C(D.cob.W, D.cob.W)))
    (hF : ∀ t, ∀ p ∈ (𝓡∂ (2 + 1)).boundary D.cob.W, F (t, p) ∈ (𝓡∂ (2 + 1)).boundary D.cob.W)
    (he' : (exteriorBook Q D).trans h '' B = (𝓡∂ (2 + 1)).boundary D.cob.W) :
    (U.map ((exteriorBook Q D).trans h) he').IsOriented D.cob.orientation.toOrientation := by
  -- before the motion
  have hU : (U.map (exteriorBook Q D) he).IsOriented D.cob.orientation.toOrientation := by
    refine isOriented_exterior_turned (R := Q.layout.rects) (d := d) Q D hd
      (fun y => exteriorBook Q D y.val) (fun i => ?_)
      (Out := {q : ℂ | (Q.slots : ℝ) - 1 / 2 < q.re})
      (isOpen_lt continuous_const Complex.continuous_re) ?_ fun p t hp _ => ?_
    · exact ⟨ι₁ _, h₁.positive_eq _, fun z => congrArg (exteriorBook Q D) (h₁.cell_eq _ z)⟩
    · show (Q.slots : ℝ) - 1 / 2 < ((Q.slots : ℂ)).re
      rw [Complex.natCast_re]
      linarith
    · refine CutExterior.place_exteriorBook_of_notMem_box Q D
        (y := timeLift Q.word d ((bookSchedule Q.word).isotopy (t, p), t)) fun hb => ?_
      exact lt_irrefl _ ((show (Q.slots : ℝ) - 1 / 2 < _ from hp).trans hb.2.1)
  -- along the motion
  have hA : h '' (𝓡∂ (2 + 1)).boundary D.cob.W = (𝓡∂ (2 + 1)).boundary D.cob.W := by
    conv_lhs => rw [← he]
    rw [image_image]
    exact he'
  exact hU.map_of_homotopy h hA F hF

end FieldTheoryResults.CutOrientation

end
