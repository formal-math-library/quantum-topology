import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherFusion.Ribbon.Proofs.RotationKanEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Restricting fibrant diagrams to the framed pictures

The extension of diagrams from framed pictures to all pictures is a disjoint union over the
rotations, so it keeps monomorphisms as well as weak equivalences, and restriction keeps injective
fibrancy.  Hence the maps into a restricted cobar construction are the coherent transformations
into the restricted diagram.

## Main results

* `HigherFusion.isInjectivelyFibrant_incl_comp`
* `HigherFusion.isWeakEquivalence_precomp_incl_iff`
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- Restriction along a functor keeps injective fibrancy when its left adjoint keeps monomorphisms
and levelwise weak equivalences. -/
theorem isInjectivelyFibrant_comp {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    {L : (C ⥤ SSet.{0}) ⥤ (D ⥤ SSet.{0})}
    (adj : L ⊣ (Functor.whiskeringLeft C D SSet.{0}).obj F)
    (hm : ∀ ⦃A B : C ⥤ SSet.{0}⦄ (i : A ⟶ B), Mono i → Mono (L.map i))
    (hw : ∀ ⦃A B : C ⥤ SSet.{0}⦄ (i : A ⟶ B), Canon.IsLevelwiseWeakEquivalence i →
      Canon.IsLevelwiseWeakEquivalence (L.map i))
    {Z : D ⥤ SSet.{0}} (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (F ⋙ Z) := fun A B i hi hiw u ↦ by
  obtain ⟨v, hv⟩ := hZ (L.map i) (hm i hi) (hw i hiw) ((adj.homEquiv _ _).symm u)
  exact ⟨adj.homEquiv _ _ v, (adj.homEquiv _ _).symm.injective
    ((adj.homEquiv_naturality_left_symm _ _).trans
      ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

/-- The extension to all pictures keeps monomorphisms. -/
theorem mono_lan_map {X X' : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (φ : X ⟶ X') (hφ : Mono φ) :
    Mono (FramedPictureCell.incl.op.lan.map φ) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun J ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
    (mono_iff_injective _).2 ?_
  suffices h : ∀ J₀ : FramedPictureCell, Function.Injective
      (((FramedPictureCell.incl.op.lan.map φ).app (op (FramedPictureCell.incl.obj J₀))).app l) from
    h (FramedPictureCell.mk J.unop.cell)
  intro J₀
  have hc := Ribbon.isColimit_rotationCofan X J₀
  have hd := Ribbon.isColimit_rotationCofan X' J₀
  have hl := isColimitCofanMkObjOfIsColimit ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj l) _ _ hc
  have hl' := isColimitCofanMkObjOfIsColimit ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj l) _ _ hd
  intro a b hab
  obtain ⟨⟨γ⟩, a, rfl⟩ := Types.jointly_surjective _ hl a
  obtain ⟨⟨γ'⟩, b, rfl⟩ := Types.jointly_surjective _ hl b
  let split := Cofan.IsColimit.desc hl' fun γ₁ ↦
    (↾fun x ↦ (⟨γ₁, x⟩ : Σ _ : C(HigherBord.ExtSimplex J₀.cell.dim, Matrix.rotationGroup 3),
      (X'.obj (op J₀)).obj l))
  have hfac := fun γ₁ x ↦ ConcreteCategory.congr_hom
    (Cofan.IsColimit.fac hl' (fun γ₁ ↦ (↾fun x ↦ (⟨γ₁, x⟩ :
      Σ _ : C(HigherBord.ExtSimplex J₀.cell.dim, Matrix.rotationGroup 3),
        (X'.obj (op J₀)).obj l))) γ₁) x
  have hnat : ∀ γ₁ : C(HigherBord.ExtSimplex J₀.cell.dim, Matrix.rotationGroup 3),
      ((FramedPictureCell.incl.op.lanUnit.app X).app (op J₀) ≫
        (FramedPictureCell.incl.op.lan.obj X).map
          (Ribbon.rotationIso (FramedPictureCell.incl.obj J₀) γ₁).hom.op) ≫
          (FramedPictureCell.incl.op.lan.map φ).app (op (FramedPictureCell.incl.obj J₀)) =
        φ.app (op J₀) ≫ ((FramedPictureCell.incl.op.lanUnit.app X').app (op J₀) ≫
          (FramedPictureCell.incl.op.lan.obj X').map
            (Ribbon.rotationIso (FramedPictureCell.incl.obj J₀) γ₁).hom.op) := fun γ₁ ↦ by
    have h := congr_app (FramedPictureCell.incl.op.lanUnit.naturality φ) (op J₀)
    refine (Category.assoc _ _ _).trans ?_
    refine ((congrArg ((FramedPictureCell.incl.op.lanUnit.app X).app (op J₀) ≫ ·)
      ((FramedPictureCell.incl.op.lan.map φ).naturality _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _)
  have hx := fun γ₁ x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hnat γ₁) l) x
  have := congrArg split ((hx γ a).symm.trans (hab.trans (hx γ' b)))
  have h' := (hfac γ _).symm.trans (this.trans (hfac γ' _))
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 h'
  have : Mono ((φ.app (op J₀)).app l) := inferInstance
  exact congrArg _ ((mono_iff_injective _).1 this (eq_of_heq he))

/-- Restriction to the framed pictures keeps injective fibrancy. -/
theorem isInjectivelyFibrant_incl_comp {Z : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (FramedPictureCell.incl.op ⋙ Z) :=
  isInjectivelyFibrant_comp _ (FramedPictureCell.incl.op.lanAdjunction SSet.{0})
    (fun _ _ i hi ↦ mono_lan_map i hi) (fun _ _ i hi J ↦ (Bridge.isWeakEquivalence_iff _).2
      (Ribbon.isWeakEquivalence_lan_map i (fun J₀ ↦ (Bridge.isWeakEquivalence_iff _).1 (hi J₀)) J))
    hZ

/-- The maps into the restricted cobar construction invert a map of diagrams exactly when the
coherent transformations into the restricted diagram do. -/
theorem isWeakEquivalence_precomp_incl_iff {A B : FramedPictureCellᵒᵖ ⥤ SSet.{0}} (m : A ⟶ B)
    {G : PictureCellᵒᵖ ⥤ SSet.{0}} (hG : ∀ J, SSet.KanComplex (G.obj J)) :
    Canon.IsWeakEquivalence (mapSpace.precomp m
        (FramedPictureCell.incl.op ⋙ Canon.InjectiveReplacement.obj G)) ↔
      HigherCat.IsWeakEquivalence
        (coherentNat.precomp m (FramedPictureCell.incl.op ⋙ G)) := by
  let ρ := Canon.InjectiveReplacement.reindex FramedPictureCell.incl.op G
  have hf := isInjectivelyFibrant_incl_comp
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG)
  have hf' := Canon.InjectiveReplacement.isInjectivelyFibrant
    (Y := FramedPictureCell.incl.op ⋙ G) fun J ↦ hG _
  have hρ : Canon.IsLevelwiseWeakEquivalence ρ := fun J ↦ by
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (f := (Canon.InjectiveReplacement.unit G).app (FramedPictureCell.incl.op.obj J))
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G _)).1 ?_
    rw [show (Canon.InjectiveReplacement.unit G).app (FramedPictureCell.incl.op.obj J) ≫ ρ.app J =
        (Canon.InjectiveReplacement.unit (FramedPictureCell.incl.op ⋙ G)).app J from
      congr_app (Canon.InjectiveReplacement.whiskerLeft_unit_reindex FramedPictureCell.incl.op G) J]
    exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ J
  have hp := fun W ↦ Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hρ hf hf' W
  have e : mapSpace.precomp m _ ≫ Canon.mapSpace.postcomp A ρ =
      Canon.mapSpace.postcomp B ρ ≫ mapSpace.precomp m _ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.ext (funext fun _ ↦ Category.assoc _ _ _)
  rw [← Canon.IsWeakEquivalence.comp_iff_left (hp A), e,
    Canon.IsWeakEquivalence.comp_iff_right (hp B), Bridge.isWeakEquivalence_iff,
    Bridge.precomp_eq]
  constructor
  · exact fun h ↦ (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))
  · intro h
    have e' : mapSpace.precomp m (Canon.InjectiveReplacement.obj (FramedPictureCell.incl.op ⋙ G)) =
        (Bridge.coherentNatIso B _).inv ≫ ((Bridge.coherentNatIso B _).hom ≫
          mapSpace.precomp m _ ≫ (Bridge.coherentNatIso A _).inv) ≫
            (Bridge.coherentNatIso A _).hom := by simp
    rw [e']
    exact (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))

end HigherFusion

end
