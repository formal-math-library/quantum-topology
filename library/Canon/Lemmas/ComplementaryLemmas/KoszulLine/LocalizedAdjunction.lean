import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Adjoint functors between localized categories

Two functors that are adjoint only up to morphisms to be inverted become adjoint after localization.

## Main definitions

* `ComplementaryLemmas.adjunctionOfIso`: functors `F` and `G` with `𝟭 ≅ G ⋙ F` and a transformation
  `𝟭 ⟶ F ⋙ G` that is invertible on the image of `G` and inverted by `F` are adjoint.
* `ComplementaryLemmas.localizedAdjunction`: the version for localized functors.
-/

open CategoryTheory Functor

namespace ComplementaryLemmas

section Formal

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

theorem bijective_map_comp_inv_app (u : 𝟭 C ⟶ F ⋙ G) (e : 𝟭 D ≅ G ⋙ F)
    (hF : ∀ X, IsIso (F.map (u.app X))) (hG : ∀ Y, IsIso (u.app (G.obj Y))) (X : C) (Y : D) :
    Function.Bijective fun f : X ⟶ G.obj Y => F.map f ≫ e.inv.app Y := by
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · have h' : F.map f = F.map g := (cancel_mono (e.inv.app Y)).1 h
    rw [← cancel_mono (u.app (G.obj Y))]
    exact (u.naturality f).trans ((congrArg (u.app X ≫ G.map ·) h').trans (u.naturality g).symm)
  · let α := F.map (u.app X) ≫ e.inv.app (F.obj X)
    refine ⟨u.app X ≫ G.map (inv α ≫ g), ?_⟩
    change F.map (u.app X ≫ G.map (inv α ≫ g)) ≫ e.inv.app Y = g
    rw [F.map_comp, Category.assoc]
    refine (congrArg (F.map (u.app X) ≫ ·) (e.inv.naturality (inv α ≫ g))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id_assoc α g)

/-- Functors `F` and `G` with an isomorphism `𝟭 ≅ G ⋙ F` are adjoint if there is a natural
transformation `𝟭 ⟶ F ⋙ G` that `F` inverts and that is invertible on the image of `G`. -/
noncomputable def adjunctionOfIso (u : 𝟭 C ⟶ F ⋙ G) (e : 𝟭 D ≅ G ⋙ F)
    (hF : ∀ X, IsIso (F.map (u.app X))) (hG : ∀ Y, IsIso (u.app (G.obj Y))) : F ⊣ G :=
  let E X Y := Equiv.ofBijective _ (bijective_map_comp_inv_app u e hF hG X Y)
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => (E X Y).symm
      homEquiv_naturality_left_symm := fun f g => by
        change F.map (f ≫ g) ≫ _ = F.map f ≫ F.map g ≫ _
        rw [F.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        obtain ⟨f, rfl⟩ := (E X Y).surjective f
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]
        change (F.map f ≫ e.inv.app Y) ≫ g = F.map (f ≫ G.map g) ≫ e.inv.app Y'
        rw [F.map_comp, Category.assoc, Category.assoc]
        exact congrArg (F.map f ≫ ·) (e.inv.naturality g).symm }

end Formal

section Localized

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂] {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} {P : C₁ ⥤ C₁}
  {F' : D₁ ⥤ D₂} {G' : D₂ ⥤ D₁} [Localization.Lifting L₁ W₁ (F ⋙ L₂) F']
  [Localization.Lifting L₂ W₂ (G ⋙ L₁) G']

/-- The localized functors of `F` and `G` are adjoint if `𝟭` is related to `F ⋙ G` by natural
transformations `𝟭 ⟵ P ⟶ F ⋙ G` and to `G ⋙ F` by a natural transformation `𝟭 ⟶ G ⋙ F`, where
the first and the third are inverted, as well as the second one on the image of `G` and after
applying `F`. -/
noncomputable def localizedAdjunction (p : P ⟶ 𝟭 C₁) (q : P ⟶ F ⋙ G) (e : 𝟭 C₂ ⟶ G ⋙ F)
    (hp : ∀ X, W₁ (p.app X)) (hF : ∀ X, W₂ (F.map (q.app X))) (hG : ∀ Y, W₁ (q.app (G.obj Y)))
    (he : ∀ Y, W₂ (e.app Y)) : F' ⊣ G' :=
  have : L₁.EssSurj := Localization.essSurj L₁ W₁
  have : L₂.EssSurj := Localization.essSurj L₂ W₂
  have hp' : IsIso (whiskerRight p L₁) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun X => Localization.inverts L₁ W₁ _ (hp X)
  have he' : IsIso (whiskerRight e L₂) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun Y => Localization.inverts L₂ W₂ _ (he Y)
  let iF := Localization.Lifting.iso L₁ W₁ (F ⋙ L₂) F'
  let iG := Localization.Lifting.iso L₂ W₂ (G ⋙ L₁) G'
  let _ : Localization.Lifting L₁ W₁ (F ⋙ G ⋙ L₁) (F' ⋙ G') :=
    ⟨isoWhiskerRight iF G' ≪≫ isoWhiskerLeft F iG⟩
  let _ : Localization.Lifting L₂ W₂ (G ⋙ F ⋙ L₂) (G' ⋙ F') :=
    ⟨isoWhiskerRight iG F' ≪≫ isoWhiskerLeft G iF⟩
  let τ : L₁ ⟶ F ⋙ G ⋙ L₁ := inv (whiskerRight p L₁) ≫ whiskerRight q L₁
  let u : 𝟭 D₁ ⟶ F' ⋙ G' := Localization.liftNatTrans L₁ W₁ L₁ (F ⋙ G ⋙ L₁) (𝟭 D₁) (F' ⋙ G') τ
  have hu X : u.app (L₁.obj X) = (Localization.Lifting.iso L₁ W₁ L₁ (𝟭 D₁)).hom.app X ≫
      τ.app X ≫ (Localization.Lifting.iso L₁ W₁ (F ⋙ G ⋙ L₁) (F' ⋙ G')).inv.app X :=
    Localization.liftNatTrans_app _ _ _ _ _ _ τ X
  have hτ X : τ.app X = (inv (whiskerRight p L₁)).app X ≫ L₁.map (q.app X) := rfl
  adjunctionOfIso u (Localization.liftNatIso L₂ W₂ L₂ (G ⋙ F ⋙ L₂) (𝟭 D₂) (G' ⋙ F')
    (asIso (whiskerRight e L₂)))
    (fun X => by
      refine (NatTrans.isIso_app_iff_of_iso (whiskerRight u F') (L₁.objObjPreimageIso X)).1 ?_
      have := (NatIso.isIso_map_iff iF (q.app (L₁.objPreimage X))).2
        (Localization.inverts L₂ W₂ _ (hF _))
      change IsIso (F'.map (L₁.map _)) at this
      rw [whiskerRight_app, hu, hτ]
      simp only [F'.map_comp]
      infer_instance)
    fun Y => by
      refine (NatTrans.isIso_app_iff_of_iso u
        (iG.symm.app (L₂.objPreimage Y) ≪≫ G'.mapIso (L₂.objObjPreimageIso Y))).1 ?_
      have := Localization.inverts L₁ W₁ _ (hG (L₂.objPreimage Y))
      change IsIso (u.app (L₁.obj (G.obj _)))
      rw [hu, hτ]
      infer_instance

end Localized

end ComplementaryLemmas
