import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.Proofs.OrientedLabels
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse

/-!
# The ribbon category of tangles from a comparison on the operators of cells

Any diagram on cells and pictures whose restriction to the operators is joined to the values of
oriented framed tangles by a zigzag of weak equivalences presents a ribbon category: its values
are a Kan replacement and its underlying category is that of oriented framed tangles.

## Main results

* `HigherFusion.exists_ribbonCategory_of_zigzag`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- A zigzag of weak equivalences on operators from the restriction of a diagram on pictures to
the values of oriented framed tangles gives a ribbon category with levelwise weak equivalences
from the diagram and from the tangles, related by the comparison: there is a coherent
transformation from the middle of the zigzag that restricts to the map of the tangles, and whose
restriction to the left end is that of the comparison. -/
theorem exists_ribbonCategory_of_zigzag (X : PictureCellᵒᵖ ⥤ SSet.{0})
    {F M : BoxCellᵒᵖ ⥤ SSet.{0}} (a : F ⟶ BoxCell.toPicture.op ⋙ X) (b : F ⟶ M)
    (d : BoxCell.toIndex.op ⋙ OrientedTang ⟶ M) (ha : ∀ J, IsWeakEquivalence (a.app J))
    (hb : ∀ J, IsWeakEquivalence (b.app J)) (hd : ∀ J, IsWeakEquivalence (d.app J)) :
    ∃ (C : RotatedPictureExtension) (j : X ⟶ C.G) (i : OrientedTang ⟶ C.Y)
      (w : coherentNat M (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌),
      (∃ (T : NUpleSimplicialSpace.{0} 3) (c : C.Y ⟶ T),
        Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c ∧
          IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T) ∧
      (∀ J, IsWeakEquivalence (j.app J)) ∧ (∀ K, IsWeakEquivalence (i.app K)) ∧
        SSet.π₀.mk ((coherentNat.precomp d (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
          SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)) ∧
        SSet.π₀.mk ((coherentNat.precomp (a ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
            (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
          SSet.π₀.mk ((coherentNat.precomp b (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) := by
  obtain ⟨T₀, T, i, c, hi, hK, hS, hC, hI, hc, hT, hA⟩ :=
    exists_completion_orientedTang
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{0}
  let j : X ⟶ X ⋙ R := Functor.whiskerLeft X η
  obtain ⟨w, hw, hw'⟩ := coherentNat.exists_isWeakEquivalence_component d
    (Functor.whiskerLeft BoxCell.toIndex.op i) hd (fun J => hi _) fun J => hK _
  obtain ⟨v, hv, hv'⟩ := coherentNat.exists_extension_component
    (a ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
    ((coherentNat.precomp b (BoxCell.toIndex.op ⋙ T₀)).app (op ⦋0⦌) w)
    (fun J => (ha J).comp (hη _))
    (fun J => by rw [FusionFieldTheory.component_precomp]; exact (hb J).comp (hw J)) fun J => hK _
  exact ⟨⟨T₀, ⟨hS, hC, T, c, hc, hT, hA⟩, X ⋙ R, fun J => hR _, v, hv⟩, j, i, w,
    ⟨T, c, hI, hc, hT, hA⟩, fun J => hη _, hi, hw', hv'⟩

end HigherFusion

end
