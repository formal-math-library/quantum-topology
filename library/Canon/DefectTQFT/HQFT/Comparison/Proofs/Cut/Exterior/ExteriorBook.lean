/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Map
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data

/-!
# The cut book is every exterior of the graph

An exterior of the graph of a filling maps homeomorphically onto the complement of the interior of
the thickened graph, and so does the cut book of a surgery presentation.

## Main definitions

* `FieldTheoryResults.CutExterior.exteriorBook`: the homeomorphism of the cut book with an exterior.

## Main results

* `FieldTheoryResults.CutExterior.place_exteriorBook`: it lies over the map of the cut book.
* `FieldTheoryResults.CutExterior.place_exteriorBook_of_notMem_box`: its formula outside the box.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (D : ExteriorData P)

/-- The cut book is compact and placed injectively, so it is embedded. -/
theorem isClosedEmbedding_bookPlace : Topology.IsClosedEmbedding (bookPlace Q) :=
  haveI : CompactSpace (DefectTQFT.SurgeryHQFT.OpenBook.page Q.slots) :=
    isCompact_iff_compactSpace.1 (DefectTQFT.SurgeryHQFT.OpenBook.isCompact_page _)
  (bookPlace Q).continuous.isClosedEmbedding (bookPlace_injective Q)

/-- **The cut book is the exterior.** -/
def exteriorBook : CutBook Q.word Q.layout.rects ≃ₜ D.cob.W :=
  (isClosedEmbedding_bookPlace Q).toIsEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr ((range_bookPlace Q).trans D.range_eq.symm)).trans
      D.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm)

/-- The homeomorphism lies over the two maps into the manifold. -/
theorem place_exteriorBook (q : CutBook Q.word Q.layout.rects) :
    D.place (exteriorBook Q D q) = bookPlace Q q :=
  congrArg Subtype.val (D.isClosedEmbedding.toIsEmbedding.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr ((range_bookPlace Q).trans D.range_eq.symm)
      ((isClosedEmbedding_bookPlace Q).toIsEmbedding.toHomeomorph q)))

/-- **Outside the box about the slots the exterior goes to the turned disc of the binding, followed
by the surgery map, at every time.** -/
theorem place_exteriorBook_of_notMem_box
    {y : DefectTQFT.SurgeryHQFT.OpenBook.page Q.slots × Icc (0 : ℝ) 1}
    (h : (y.1 : ℂ) ∉ DefectTQFT.SurgeryHQFT.OpenBook.box Q.slots) :
    D.place (exteriorBook Q D
        (DefectTQFT.SurgeryHQFT.OpenBook.cutQuot Q.word Q.layout.rects y)) =
      Q.surgery (DefectTQFT.SurgeryHQFT.OpenBook.binding Q.slots
        ((y.1 : ℂ), 2 * Real.pi * (y.2 : ℝ))) :=
  (place_exteriorBook Q D _).trans (bookPlace_of_notMem_box Q h)

end FieldTheoryResults.CutExterior

end
