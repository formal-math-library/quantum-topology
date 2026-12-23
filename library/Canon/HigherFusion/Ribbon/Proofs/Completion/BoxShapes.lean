import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.BoxIndex
import Canon.HigherFusion.Ribbon.Proofs.Completion.MonoReplacement
import Canon.HigherFusion.Ribbon.Proofs.Completion.RotationInvariance
import Canon.HigherFusion.Ribbon.Proofs.Completion.Shapes

/-!
# The shapes of ribbon categories on boxes

A diagram of Kan complexes on boxes is local when it inverts completeness in the last direction,
the boxes among the cells of their numbers of intervals and the boxes among framed pictures.
Two-monoidal complete Segal spaces with adjoints give local diagrams.  A local diagram with
invariant lifts inverts the extensions to all pictures of the maps that it inverts.

## Main definitions

* `StatementNotions.RibbonCompletion.IsBoxLocal`
* `StatementNotions.RibbonCompletion.extendMap`: the strict extension of a map to all pictures.

## Main results

* `StatementNotions.RibbonCompletion.isBoxLocal_of_isKMonoidal`
* `StatementNotions.RibbonCompletion.exists_boxShapes`
* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_extendMap`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherFusion
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- A diagram on boxes inverting completeness, the indices and the framed pictures. -/
structure IsBoxLocal (H : BoxCellᵒᵖ ⥤ SSet.{0}) : Prop where
  /-- Completeness in the last direction is inverted. -/
  inner : ∀ s, IsWeakEquivalence
    (coherentNat.precomp (Functor.whiskerLeft BoxCell.toIndex.op (innerShape s).hom) H)
  /-- Boxes are inverted among the cells of their numbers of intervals. -/
  index : ∀ J, IsWeakEquivalence
    (coherentNat.precomp (RightExtension.cellMap BoxCell.toIndex.op J) H)
  /-- The graphical calculus holds. -/
  framed : ∀ J, IsWeakEquivalence
    (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op J) H)

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- Numbers of intervals lose nothing: maps restricted to boxes are inverted together. -/
theorem isWeakEquivalence_precomp_toIndex_iff (hY : ∀ k, SSet.KanComplex (Y.obj k))
    {A B : NUpleSimplicialSpace.{0} 3} (f : A ⟶ B) :
    IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toIndex.op f)
      (BoxCell.toIndex.op ⋙ Y)) ↔ IsWeakEquivalence (coherentNat.precomp f Y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_reindex_toIndex hY A) ?_
    rw [coherentNat.precomp_reindex]
    exact (isWeakEquivalence_reindex_toIndex hY B).comp h
  · refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_reindex_toIndex hY B) ?_
    rw [← coherentNat.precomp_reindex]
    exact h.comp (isWeakEquivalence_reindex_toIndex hY A)

/-- Diagrams indexed by numbers of intervals invert the boxes among these. -/
theorem isWeakEquivalence_precomp_cellMap_toIndex (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (J : BoxCellᵒᵖ) :
    IsWeakEquivalence (coherentNat.precomp (RightExtension.cellMap BoxCell.toIndex.op J)
      (BoxCell.toIndex.op ⋙ Y)) := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_reindex_toIndex hY
    (corepresented.{0} (BoxCell.toIndex.op.obj J) ⋙ discrete)) ?_
  refine IsWeakEquivalence.of_comp_right
    ((corepresented.universalElement.{0} J).isWeakEquivalence_evalAt (BoxCell.toIndex.op ⋙ Y)) ?_
  rw [Category.assoc, coherentNat.precomp_evalAt]
  erw [coherentNat.reindex_evalAt]
  have e : (corepresented.universalElement.{0} (BoxCell.toIndex.op.obj J)).elt =
      ((RightExtension.cellMap BoxCell.toIndex.op J).app J).app (op ⦋0⦌)
        (corepresented.universalElement.{0} J).elt :=
    ULift.ext _ _ (BoxCell.toIndex.op.map_id J).symm
  exact e ▸ (corepresented.universalElement.{0}
    (BoxCell.toIndex.op.obj J)).isWeakEquivalence_evalAt Y

/-- **A 2-monoidal complete Segal space with adjoints gives a local diagram on boxes.** -/
theorem isBoxLocal_of_isKMonoidal (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y) :
    IsBoxLocal (BoxCell.toIndex.op ⋙ Y) where
  inner s := (isWeakEquivalence_precomp_toIndex_iff (fun k => hY.1.1.kanComplex_level k) _).2
    ((isWeakEquivalence_coherentNat_precomp_iff _ Y).2
      (isWeakEquivalence_precomp_innerShape hY s))
  index J := isWeakEquivalence_precomp_cellMap_toIndex (fun k => hY.1.1.kanComplex_level k) J
  framed J := hasCalculusAt_of_isKMonoidal hY ha J.unop

/-- The indices of the shapes. -/
abbrev BoxShapeIndex : Type :=
  InnerShapeIndex ⊕ BoxCellᵒᵖ ⊕ BoxCellᵒᵖ

/-- **The shapes can be taken to be monomorphisms.** -/
theorem exists_boxShapes :
    ∃ f : BoxShapeIndex → Arrow (BoxCellᵒᵖ ⥤ SSet.{0}), (∀ t, Mono (f t).hom) ∧
      ∀ H : BoxCellᵒᵖ ⥤ SSet.{0}, (∀ J, SSet.KanComplex (H.obj J)) →
        ((∀ t, IsWeakEquivalence (coherentNat.precomp (f t).hom H)) ↔ IsBoxLocal H) := by
  choose B₁ f₁ p₁ m₁ e₁ w₁ using fun J : BoxCellᵒᵖ =>
    exists_mono_replacement (corepresented.{0} J) (RightExtension.cellMap BoxCell.toIndex.op J)
  choose B₂ f₂ p₂ m₂ e₂ w₂ using fun J : BoxCellᵒᵖ =>
    exists_mono_replacement (corepresented.{0} J) (RightExtension.cellMap BoxCell.toFramed.op J)
  refine ⟨Sum.elim (fun s => Arrow.mk (Functor.whiskerLeft BoxCell.toIndex.op (innerShape s).hom))
    (Sum.elim (fun J => Arrow.mk (f₁ J)) fun J => Arrow.mk (f₂ J)), ?_, fun H hH => ?_⟩
  · rintro (s | J | J)
    · have := mono_innerShape s
      exact (NatTrans.mono_iff_mono_app _).2 fun J =>
        (NatTrans.mono_iff_mono_app _).1 this (BoxCell.toIndex.op.obj J)
    exacts [m₁ J, m₂ J]
  · have key : ∀ {A B B' : BoxCellᵒᵖ ⥤ SSet.{0}} {f : A ⟶ B} {f' : A ⟶ B'} (p : B' ⟶ B),
        f' ≫ p = f → (∀ d, IsWeakEquivalence (p.app d)) →
        (IsWeakEquivalence (coherentNat.precomp f' H) ↔
          IsWeakEquivalence (coherentNat.precomp f H)) := fun p e hp => by
      rw [← e, coherentNat.precomp_comp]
      exact ⟨fun h => (Bridge.isWeakEquivalence_precomp hp hH).comp h,
        fun h => (Bridge.isWeakEquivalence_precomp hp hH).of_comp_left h⟩
    refine ⟨fun h => ⟨fun s => h (.inl s), fun J => (key _ (e₁ J) (w₁ J)).1 (h (.inr (.inl J))),
      fun J => (key _ (e₂ J) (w₂ J)).1 (h (.inr (.inr J)))⟩, fun h => ?_⟩
    rintro (s | J | J)
    exacts [h.inner s, (key _ (e₁ J) (w₁ J)).2 (h.index J), (key _ (e₂ J) (w₂ J)).2 (h.framed J)]

/-- The strict extension to all pictures of the resolution of a map on boxes. -/
def extendMap {A B : BoxCellᵒᵖ ⥤ SSet.{0}} (f : A ⟶ B) :
    FramedPictureCell.incl.op.lan.obj (BoxCell.toFramed.op.lan.obj (coherentBar A)) ⟶
      FramedPictureCell.incl.op.lan.obj (BoxCell.toFramed.op.lan.obj (coherentBar B)) :=
  FramedPictureCell.incl.op.lan.map (BoxCell.toFramed.op.lan.map (barHom f))

variable {A B : BoxCellᵒᵖ ⥤ SSet.{0}}

/-- Strict maps out of an extended map are coherent transformations into the restriction. -/
theorem nonempty_arrowIso_extendMap (f : A ⟶ B) (Z : PictureCellᵒᵖ ⥤ SSet.{0}) :
    Nonempty (Arrow.mk (mapSpace.precomp (extendMap f) Z) ≅
      Arrow.mk (coherentNat.precomp f (BoxCell.toPicture.op ⋙ Z))) := by
  obtain ⟨e₁⟩ := nonempty_arrowIso_lan_map FramedPictureCell.incl.op
    (BoxCell.toFramed.op.lan.map (barHom f)) Z
  obtain ⟨e₂⟩ := nonempty_arrowIso_lan_map BoxCell.toFramed.op (barHom f)
    (FramedPictureCell.incl.op ⋙ Z)
  obtain ⟨e₃⟩ := nonempty_arrowIso_barHom f
    (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ Z)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

/-- **Maps inverted by a diagram with the calculus and invariant lifts stay inverted when
extended to all pictures.** -/
theorem isWeakEquivalence_precomp_extendMap {H : BoxCellᵒᵖ ⥤ SSet.{0}}
    (hH : ∀ J, SSet.KanComplex (H.obj J)) (hL : HasInvariantLifts boxParam H)
    (hc : ∀ J, IsWeakEquivalence
      (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op J) H))
    (f : A ⟶ B) (hf : IsWeakEquivalence (coherentNat.precomp f H)) :
    IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op (extendMap f)) H) := by
  refine isWeakEquivalence_precomp_extension_of_framed hH hL _ ?_
  refine (isWeakEquivalence_precomp_coherentRan_iff (H := H) BoxCell.toFramed.op _).1 ?_
  obtain ⟨e₁⟩ := nonempty_arrowIso_lan_map BoxCell.toFramed.op (barHom f)
    (coherentRan BoxCell.toFramed.op H)
  obtain ⟨e₂⟩ := nonempty_arrowIso_barHom f
    (BoxCell.toFramed.op ⋙ coherentRan BoxCell.toFramed.op H)
  refine (isWeakEquivalence_iff_of_arrowIso (e₁ ≪≫ e₂)).2 ((Bridge.isWeakEquivalence_iff _).2 ?_)
  exact isWeakEquivalence_precomp_of_component (RightExtension.comparison BoxCell.toFramed.op H)
    (fun J => RightExtension.isWeakEquivalence_component _ J (hc J))
    (fun _ => Bridge.kanComplex_coherentNat _ hH) hH f hf

end StatementNotions.RibbonCompletion

end
