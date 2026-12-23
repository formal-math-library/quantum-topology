/-
The calculus condition holds out of every diagram on framed pictures.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Strict
import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherFusion.Ribbon.FixedPoint

/-!
# The calculus out of every diagram

Restriction of coherent transformations along a functor is a weak equivalence out of every diagram
when it is one out of the corepresented ones, as a bar resolution is made of these.  So for a
complete ribbon category the transformations out of any diagram on framed pictures into the values
on framed pictures are those out of its restriction to the operators of cells.

## Main results

* `HigherFusion.isWeakEquivalence_reindex_of_corep`
* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_reindex`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion

open HigherCat.Bridge

variable {D E : Type} [SmallCategory D] [SmallCategory E] (Φ : D ⥤ E) {G : E ⥤ SSet.{0}}

/-- Restriction along a functor is a weak equivalence out of a bar resolution when it is one out
of every corepresented diagram. -/
theorem isWeakEquivalence_reindex_bar (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence
      (coherentNat.reindex Φ (corepresented.{0} e ⋙ discrete) G))
    (F : E ⥤ SSet.{0}) : IsWeakEquivalence (coherentNat.reindex Φ (coherentBar F) G) := by
  have hw : IsWeakEquivalence (coherentNat.postcomp F (ranReindex Φ G)) :=
    isWeakEquivalence_postcomp F (fun d => h d) (fun d => kanComplex_coherentNat (G := G) _ hG)
      fun d => kanComplex_coherentNat (G := Φ ⋙ G) _ fun _ => hG _
  have hm : IsWeakEquivalence (Canon.mapSpace.postcomp (coherentBar F) (ranReindex Φ G)) := by
    rw [← (Iso.inv_comp_eq _).2 (postcomp_barMapIso F (ranReindex Φ G))]
    exact (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso _))
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    (ranMapIso (𝟭 E) (coherentBar F) G).hom) ?_
  rw [ranMapIso_reindex]
  exact hm.comp (isWeakEquivalence_of_isIso _)

/-- Restriction along a functor is a weak equivalence out of every diagram, into a diagram of Kan
complexes, when it is one out of every corepresented diagram. -/
theorem isWeakEquivalence_reindex_of_corep (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence (coherentNat.reindex Φ (Canon.mapSpace.corep e) G))
    (F : E ⥤ SSet.{0}) : IsWeakEquivalence (coherentNat.reindex Φ F G) := by
  have h' : ∀ e, IsWeakEquivalence
      (coherentNat.reindex Φ (corepresented.{0} e ⋙ discrete) G) := fun e => by
    have hα : ∀ d, IsWeakEquivalence ((Canon.mapSpace.corepIso e).hom.app d) :=
      fun d => isWeakEquivalence_of_isIso _
    have h1 := (isWeakEquivalence_precomp hα hG).comp (h e)
    rw [coherentNat.precomp_reindex] at h1
    exact (isWeakEquivalence_precomp (G := Φ ⋙ G)
      (α := Functor.whiskerLeft Φ (Canon.mapSpace.corepIso e).hom) (fun d => hα _)
        fun d => hG _).of_comp_right h1
  have hε : IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft Φ (coherentBar.counit F)) (Φ ⋙ G)) :=
    isWeakEquivalence_precomp (fun d => coherentBar.isWeakEquivalence_counit_app F _)
      fun d => hG _
  refine hε.of_comp_right ?_
  rw [← coherentNat.precomp_reindex]
  exact (isWeakEquivalence_precomp (coherentBar.isWeakEquivalence_counit_app F) hG).comp
    (isWeakEquivalence_reindex_bar Φ hG h' F)

/-- For a complete ribbon category, restriction to the operators of cells loses nothing of the
coherent transformations out of any diagram on framed pictures. -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_reindex {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) (F : FramedPictureCellᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence
      (coherentNat.reindex BoxCell.toFramed.op F (FramedPictureCell.incl.op ⋙ C.G)) := by
  refine isWeakEquivalence_reindex_of_corep BoxCell.toFramed.op
    (G := FramedPictureCell.incl.op ⋙ C.G) (fun J => C.kanComplex _) (fun J => ?_) F
  let e : coyoneda.obj (op J) ≅ yoneda.obj J.unop :=
    NatIso.ofComponents (fun K => (CategoryTheory.opEquiv J K).toIso) fun _ => rfl
  let α : Canon.mapSpace.corep J ⟶ yoneda.obj J.unop ⋙ SimplicialObject.const Type :=
    Functor.whiskerRight e.hom _
  have hα : ∀ K, IsWeakEquivalence (α.app K) := fun K => isWeakEquivalence_of_isIso _
  have h2 : IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toFramed.op α)
      (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ C.G)) :=
    isWeakEquivalence_precomp (fun K => hα _) fun K => C.kanComplex _
  have h3 := ((isHomotopyRightKanExtension_id_iff (f := BoxCell.toFramed)
    (G := FramedPictureCell.incl.op ⋙ C.G) fun _ => C.kanComplex _).1
      hC.isRightKanExtension J.unop).comp h2
  rw [← coherentNat.precomp_reindex] at h3
  exact (isWeakEquivalence_precomp hα fun K => C.kanComplex _).of_comp_left h3

end HigherFusion
