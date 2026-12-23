import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.Proofs.CalculusExtension
import Canon.HigherFusion.Ribbon.Proofs.ComponentTransport
import Canon.HigherFusion.Ribbon.Proofs.FramedDetection
import Canon.HigherFusion.Ribbon.Proofs.ParameterProjection
import Canon.HigherFusion.Ribbon.Proofs.PictureLifts

/-!
# Ribbon functors out of a diagram are determined by its values on boxes

Let `D` be a complete ribbon category.  Operators that only move the parameters act on its values
by weak equivalences, since they act trivially on its underlying category, so its values on framed
pictures forget the operators to cells without gaps, and by completeness they are determined by
those on boxes.  With the detection of equivalences on framed pictures, a map of diagrams on
pictures is inverted by the ribbon functors into `D` as soon as its restriction to boxes is
inverted by the coherent transformations into the restriction of `D`.

## Main results

* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_precomp`
* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_precomp_toPicture`
* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_evalAt`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- The simplex of parameters, functorial in framed pictures. -/
noncomputable def framedParam : FramedPictureCell ⥤ SimplexCategory :=
  FramedPictureCell.incl ⋙ pictureParam

/-- The inclusion of a restricted cell as an operator of cells. -/
noncomputable def restrictOperator (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    @Quiver.Hom BoxCell _ (J.restrictParam α) J :=
  ⟨(α, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The picture of the operator is the inclusion of the restricted cell. -/
theorem toPicture_map_restrictOperator (J : Cell) {m : ℕ}
    (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    BoxCell.toPicture.map (restrictOperator J α) = restrictPicture J α :=
  rfl

/-- In a ribbon category the inclusions of restricted cells act by weak equivalences. -/
theorem RotatedPictureExtension.isWeakEquivalence_map_restrictPicture (C : RotatedPictureExtension) (J : Cell)
    {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)) :
    HigherCat.IsWeakEquivalence (C.G.map (restrictPicture J α).op) := by
  rw [← toPicture_map_restrictOperator]
  refine isWeakEquivalence_map_of_component (F := BoxCell.toPicture.op ⋙ C.G) C.comparison
    C.isWeakEquivalence_comparison (restrictOperator J α).op ?_
  change HigherCat.IsWeakEquivalence
    (C.Y.map (𝟙 (op fun i => (⦋J.len i⦌ : SimplexCategory))))
  rw [C.Y.map_id]
  exact HigherCat.isWeakEquivalence_id _

/-- A presheaf on framed pictures inverted by the inclusions of restricted cells has invariant
lifts. -/
theorem hasInvariantLifts_framedParam {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (h : ∀ (J : Cell) (m : ℕ) (α : Fin (m + 1) →o Fin (J.dim + 1)),
      HigherCat.IsWeakEquivalence (G.map (restrictPicture J α).op)) :
    HasInvariantLifts framedParam (FramedPictureCell.incl.op ⋙ G) := fun J m α => by
  obtain ⟨h₁, h₂⟩ := isParameterLift_restrictPicture (PictureCell.mk J.cell) α
  refine ⟨FramedPictureCell.mk (J.cell.restrictParam α.toOrderHom),
    BoxCell.toFramed.map (restrictOperator J.cell α.toOrderHom), 𝟙 m, ⟨h₁, fun K f r hr => ?_⟩,
    (Bridge.isWeakEquivalence_iff _).2 (h J.cell _ α.toOrderHom)⟩
  obtain ⟨g, ⟨hg, hgr⟩, huniq⟩ := h₂ (PictureCell.mk K.cell) f.1 r hr
  have hrot : g.rot = 1 :=
    ((comp_restrictPicture (J := J.cell) (α := α.toOrderHom) g).2.2.1.symm.trans
      (congrArg Picture.rot hg)).trans f.2
  refine ⟨⟨g, hrot⟩, ⟨Subtype.ext hg, hgr⟩, ?_⟩
  rintro g' ⟨hg', hr'⟩
  exact Subtype.ext (huniq g'.1 ⟨congrArg Subtype.val hg', hr'⟩)

/-- The framed pictures into a cell without gaps are the operators on parameters. -/
theorem exists_iso_operators (n : ℕ) :
    ∃ e : coyoneda.obj (op (op (FramedPictureCell.mk (gapless n)))) ⟶
      operators framedParam ⦋n⦌, IsIso e := by
  let e : coyoneda.obj (op (op (FramedPictureCell.mk (gapless n)))) ⟶
      operators framedParam ⦋n⦌ :=
    { app := fun _ => ↾fun q => framedParam.map q.unop
      naturality := fun _ _ g => TypeCat.homEquiv.injective (funext fun q =>
        framedParam.map_comp g.unop q.unop) }
  have hbij : ∀ J, Function.Bijective (e.app J) := fun J => by
    refine ⟨fun q q' h => ?_, fun r => ?_⟩
    · refine Quiver.Hom.unop_inj (Subtype.ext (picture_ext_of_empty (U_eq_empty_of_gapless _)
        (U_eq_empty_of_gapless _) (congrArg SimplexCategory.Hom.toOrderHom h) ?_))
      exact q.unop.2.trans q'.unop.2.symm
    · let q : J.unop ⟶ FramedPictureCell.mk (gapless n) :=
        ⟨emptyPicture (PictureCell.mk J.unop.cell) (PictureCell.mk (gapless n))
          (SimplexCategory.Hom.toOrderHom r) 1, rfl⟩
      exact ⟨q.op, SimplexCategory.Hom.ext _ _ rfl⟩
  have : ∀ J, IsIso (e.app J) := fun J => (isIso_iff_bijective _).2 (hbij J)
  exact ⟨e, NatIso.isIso_of_isIso_app _⟩

/-- Products with the framed pictures into cells without gaps keep the maps inverted by a presheaf
with invariant lifts. -/
theorem isWeakEquivalence_precomp_whiskerRight_gapless {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ J, SSet.KanComplex (G.obj J)) (hL : HasInvariantLifts framedParam G) (n : ℕ)
    {X Y : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (m : X ⟶ Y)
    (hm : HigherCat.IsWeakEquivalence (coherentNat.precomp m G)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (m ▷ discreteDiagram (coyoneda.obj (op (op (FramedPictureCell.mk (gapless n)))))) G) := by
  have key : ∀ {A B : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (f : A ⟶ B),
      HigherCat.IsWeakEquivalence (coherentNat.precomp f G) ↔ Canon.IsWeakEquivalence
        (mapSpace.precomp f (Canon.InjectiveReplacement.obj G)) := fun {A B} f => by
    rw [← Bridge.isWeakEquivalence_iff,
      ← Canon.IsWeakEquivalence.comp_iff_left (f := coherentNat.precomp f G)
        (Canon.IsWeakEquivalence.of_isIso (Bridge.coherentNatIso A G).hom),
      Bridge.precomp_coherentNatIso,
      Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)]
  obtain ⟨e, he⟩ := exists_iso_operators n
  let e' := Functor.whiskerRight e (Functor.const SimplexCategoryᵒᵖ)
  have : IsIso e' := inferInstance
  have hiso : ∀ {A B : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (f : A ⟶ B) [IsIso f],
      Canon.IsWeakEquivalence (mapSpace.precomp f (Canon.InjectiveReplacement.obj G)) :=
    fun f _ =>
      have : IsIso (mapSpace.precomp f (Canon.InjectiveReplacement.obj G)) :=
        ⟨mapSpace.precomp (inv f) _,
          by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id],
          by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
      Canon.IsWeakEquivalence.of_isIso _
  rw [key]
  refine (Canon.IsWeakEquivalence.comp_iff_right (hiso (Y ◁ e'))).1 ?_
  rw [← mapSpace.precomp_comp, ← whisker_exchange, mapSpace.precomp_comp]
  exact (isWeakEquivalence_precomp_whiskerRight_operators
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG) hL.injectiveReplacement ⦋n⦌ m
    ((key m).1 hm)).comp (hiso (X ◁ e'))

/-- **Ribbon functors into a complete ribbon category are determined on boxes**: a map of
diagrams on pictures is inverted by them as soon as its restriction to boxes is. -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_precomp {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) {X Y : PictureCellᵒᵖ ⥤ SSet.{0}} (m : X ⟶ Y)
    (hm : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op m) (BoxCell.toPicture.op ⋙ C.G))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp m C.G) := by
  refine isWeakEquivalence_precomp_of_framed m C.kanComplex fun n => ?_
  refine isWeakEquivalence_precomp_whiskerRight_gapless (fun J => C.kanComplex _)
    (hasInvariantLifts_framedParam fun J _ α => C.isWeakEquivalence_map_restrictPicture J α) n _ ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right (hC.isWeakEquivalence_reindex _) ?_
  rw [coherentNat.precomp_reindex]
  exact (hC.isWeakEquivalence_reindex _).comp hm

/-- For a complete ribbon category a map on boxes that the transformations into the underlying
category invert is inverted by those into the values on boxes. -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_precomp_toPicture {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) {X Y : BoxCellᵒᵖ ⥤ SSet.{0}} (m : X ⟶ Y)
    (hm : HigherCat.IsWeakEquivalence
      (coherentNat.precomp m (BoxCell.toIndex.op ⋙ C.Y))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp m (BoxCell.toPicture.op ⋙ C.G)) :=
  isWeakEquivalence_precomp_of_component C.comparison C.isWeakEquivalence_comparison
    (fun _ => C.kanComplex _) (fun _ => hC.isKMonoidal.1.2.1 _) m hm

/-- The map out of the pictures into a cell given by a point over it. -/
noncomputable def elementMap (X : PictureCellᵒᵖ ⥤ SSet.{0}) (c : PictureCellᵒᵖ) (x : (X.obj c) _⦋0⦌)
    :
    mapSpace.corep c ⟶ X where
  app K :=
    { app := fun l => ↾fun f =>
        (X.obj K).map (SimplexCategory.const l.unop ⦋0⦌ 0).op ((X.map f).app _ x)
      naturality := fun l l' a => TypeCat.homEquiv.injective (funext fun f => by
        refine Eq.trans ?_ (Functor.map_comp_apply (X.obj K) _ _ _)
        exact congrArg (fun g => (X.obj K).map g ((X.map f).app _ x))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))) }
  naturality K K' g := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (X.map g) _ _).symm
    exact congrArg ((X.obj K').map _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f g) _) x)

/-- **A diagram on pictures is free on a point for a complete ribbon category as soon as, on
boxes, it receives the pictures into the cell of the point by a map that the restriction of the
category inverts.** -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_evalAt {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) {X : PictureCellᵒᵖ ⥤ SSet.{0}} (c : PictureCellᵒᵖ)
    (x : (X.obj c) _⦋0⦌)
    (hm : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op (elementMap X c x))
      (BoxCell.toPicture.op ⋙ C.G))) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := X) (G := C.G) c x) := by
  have hx : ((elementMap X c x).app c).app _ (𝟙 c) = x := by
    change (X.obj c).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((X.map (𝟙 c)).app _ x) = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _]
    refine ((X.obj c).map_id_apply _ _).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id c) _) x
  have key := (hC.isWeakEquivalence_precomp _ hm).comp
    ((corepUniversalElement c).isWeakEquivalence_evalAt C.G)
  erw [coherentNat.precomp_evalAt (elementMap X c x) c] at key
  change HigherCat.IsWeakEquivalence
    (coherentNat.evalAt (F := X) c (((elementMap X c x).app c).app _ (𝟙 c))) at key
  rwa [hx] at key

end HigherFusion

end
