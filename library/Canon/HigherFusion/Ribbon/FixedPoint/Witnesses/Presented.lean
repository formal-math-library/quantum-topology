import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameDescent
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Interval
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Every homotopy fixed point is presented by a diagram on pictures

The homotopy fixed points of the rotations on rigid braided monoidal (∞,1)-categories are diagrams
on the boxes with families of frames.  As the families of frames of a box form a contractible space,
such a diagram descends to the boxes, and this diagram on all pictures presents the fixed point.

## Main results

* `Supplements.exists_presents`
* `Supplements.exists_extension_presents`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-- Every homotopy fixed point is presented by a diagram on all pictures. -/
theorem exists_presents (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) :
    ∃ (G : PictureCellᵒᵖ ⥤ SSet.{0})
      (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G)),
      SSet.π₀.mk x = SSet.π₀.mk (Brd.fixedPoint G h) := by
  obtain ⟨F, hF, rfl⟩ := exists_fixedPointOf x
  have hK (q : frameFamilies.Elements) : SSet.KanComplex (F.obj q) :=
    (congrArg (fun g => SSet.KanComplex (F.obj ⟨q.1, g⟩)) (solidFramings.frames_one q.1 q.2)).mp
      (kanComplex_of_isInjectivelyFibrant (hF ⦋q.1.unop.cell.dim⦌ q.2).1 ⟨q.1, (1, OrderHom.id)⟩)
  have hI := isInjectivelyFibrant_cobar hK
  have hH := hF.of_isWeakEquivalence hI (cobar.unit F) (cobar.isWeakEquivalence_unit_app F)
  have hc := isWeakEquivalence_counit hI hH.isLocallyConstant
  have hI' := isInjectivelyFibrant_descend hI
  have hG : IsFrameFamily (CategoryOfElements.π frameFamilies ⋙ descend (cobar F)) :=
    hH.of_isWeakEquivalence' (isInjectivelyFibrant_constant hI' _) (descend.counit (cobar F)) hc
  refine ⟨descend (cobar F), hG ⦋0⦌ 1, ?_⟩
  refine (mk_fixedPointOf_eq_of_isWeakEquivalence hF hH hI (cobar.unit F)
    (cobar.isWeakEquivalence_unit_app F)).trans ?_
  refine (mk_fixedPointOf_eq_of_isWeakEquivalence hG hH hI (descend.counit _) hc).symm.trans ?_
  exact congrArg SSet.π₀.mk (Subtype.ext (Functor.functorHom_ext fun c b => rfl))

/-- Every homotopy fixed point is presented by an extension to all pictures of the graphical
calculus of a rigid braided monoidal (∞,1)-category. -/
theorem exists_extension_presents (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) :
    ∃ C : RotatedPictureExtension, IsKMonoidal 2 0 C.Y ∧ HasAdjoints C.Y ∧
      IsHomotopyRightKanExtension BoxCell.toFramed
        (𝟙 (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ C.G)) ∧ Presents C.G x := by
  obtain ⟨G, h, hx⟩ := exists_presents x
  obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := h.2.2 0 1
  have hK (J : PictureCellᵒᵖ) : SSet.KanComplex (G.obj J) :=
    kanComplex_of_isInjectivelyFibrant h.1 ⟨J, (1, OrderHom.const _ 0)⟩
  obtain ⟨⟨G', hG', comparison, hcomparison, hkan⟩, hG⟩ :=
    exists_calculus (G := FramedPictureCell.incl.op ⋙ G) (fun k => hY.1.2.1 k.unop) Γ
      (fun J => hK _) e.hom fun J => isWeakEquivalence_of_isIso (e.hom.app J)
  obtain rfl : G' = FramedPictureCell.incl.op ⋙ G := hG
  exact ⟨{ Y := Y
           isPresentation := ⟨hY.1.1, hY.2 1 rfl, Y, 𝟙 Y, isDwyerKanEquivalence_id_hom Y, hY, ha⟩
           G := G
           kanComplex := hK
           comparison := comparison
           isWeakEquivalence_comparison := hcomparison }, hY, ha, hkan,
    G, 𝟙 G, h, fun J => isWeakEquivalence_id _, hx⟩

end Supplements
