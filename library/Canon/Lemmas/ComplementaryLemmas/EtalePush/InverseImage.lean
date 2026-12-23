import Canon.Lemmas.ComplementaryLemmas.EtalePush.Correspondence
import Canon.Lemmas.ComplementaryLemmas.EtalePush.GeometricFibre
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Stalk

/-!
# Inverse images and stalks at geometric points

Let `q : Y ⟶ X` be a morphism of schemes. A map `u : F ⟶ q_* G` of étale sheaves makes `G` the
inverse image of `F` if it is bijective on the stalks at geometric points
(`ComplementaryLemmas.isIso_of_bijective_stalkPullback`). For associated sheaves this can be checked on the
stalks of presheaves (`ComplementaryLemmas.bijective_stalkPullback_sheafifyPush`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {q : Y ⟶ X} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}

/-- If a map `u : F ⟶ q_* G` is bijective on the stalks at geometric points, then it makes `G` the
inverse image of `F`. -/
theorem isIso_of_bijective_stalkPullback (u : F ⟶ (etalePush q).obj G)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y),
      Function.Bijective (stalkPullback u (rfl : y ≫ q = y ≫ q))) :
    IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).homEquiv F G).symm
      u) := by
  let a := q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} X.smallEtaleTopology
    Y.smallEtaleTopology
  let v := (a.homEquiv F G).symm u
  let w : F ⟶ (etalePush q).obj _ := a.unit.app F
  have hw : IsIso ((a.homEquiv F _).symm w) := by
    rw [show (a.homEquiv F _).symm w = 𝟙 _ from
      (Equiv.symm_apply_eq _).2 (a.homEquiv_id F).symm]
    infer_instance
  have hu : w ≫ (etalePush q).map v = u :=
    (a.homEquiv_unit F G v).symm.trans ((a.homEquiv F G).apply_symm_apply u)
  choose Ω h1 h2 y hy using fun z : Y ↦ exists_geometricPoint z
  have hv (z : Y) : IsIso ((pointSmallEtale (y z)).sheafFiber.map v) := by
    have h3 : stalkPullback w rfl ≫ (pointSmallEtale (y z)).presheafFiber.map v.hom =
        stalkPullback u rfl := by
      refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V t ↦ ?_
      rw [toPresheafFiber_stalkPullback, ← Category.assoc, toPresheafFiber_stalkPullback,
        Category.assoc]
      refine (congrArg (w.hom.app (op V) ≫ ·)
        ((pointSmallEtale (y z)).toPresheafFiber_naturality v.hom _ _)).trans ?_
      rw [← hu]
      exact (Category.assoc _ _ _).symm
    have h4 : IsIso (stalkPullback u (rfl : y z ≫ q = _)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (h (Ω z) (y z))
    have h5 : IsIso (stalkPullback w (rfl : y z ≫ q = _)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_stalkPullback hw rfl)
    rw [← h3] at h4
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ ((pointSmallEtale (y z)).presheafFiber.map v.hom)
      h5 h4
  have hc := (isConservative_pointSmallEtale y (Set.eq_univ_of_forall fun z ↦
    Set.mem_iUnion.2 ⟨z, default, hy z⟩)).jointlyReflectIsomorphisms AddCommGrpCat.{u}
  have hc' (Φ : (ObjectProperty.ofObj fun z ↦ pointSmallEtale (y z)).FullSubcategory) :
      IsIso (Φ.obj.sheafFiber.map v) := by
    obtain ⟨_, ⟨z⟩⟩ := Φ
    exact hv z
  exact hc.isIso v

/-- The map of the associated sheaves that a map `c : P ⟶ q_* P'` of presheaves induces. -/
lemma toSheafify_sheafifyPush {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {P' : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} (c : P ⟶ q.etaleBaseChange.op ⋙ P') :
    toSheafify X.smallEtaleTopology P ≫
        ((presheafToSheaf _ _).map c ≫ (sheafifyPush q).app P').hom =
      c ≫ Functor.whiskerLeft q.etaleBaseChange.op (toSheafify Y.smallEtaleTopology P') := by
  let a := sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{u}
  have h := unit_mateEquiv_symm (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}) a
    (.mk _ _ _ _ (q.etaleBaseChange.sheafPushforwardContinuousCompSheafToPresheafIso
      AddCommGrpCat.{u} X.smallEtaleTopology Y.smallEtaleTopology).inv) P'
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ((sheafifyPush q).app P').hom) (a.unit.naturality c).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (c ≫ ·) ?_)
  exact h.symm.trans (Category.comp_id _)

/-- The maps of stalks of a map of associated sheaves `a P ⟶ q_* (a P')` are bijective if those of
the map `P ⟶ q_* P'` of presheaves are. This is expressed by isomorphisms of the stalks to given
groups. -/
lemma bijective_stalkPullback_sheafifyPush {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {P' : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} (c : P ⟶ q.etaleBaseChange.op ⋙ P')
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {y : Spec (.of Ω) ⟶ Y} {x : Spec (.of Ω) ⟶ X}
    (h : y ≫ q = x) {D D' : AddCommGrpCat.{u}} (f : (pointSmallEtale x).presheafFiber.obj P ⟶ D)
    (f' : (pointSmallEtale y).presheafFiber.obj P' ⟶ D') (e : D ⟶ D')
    (hf : Function.Bijective f) (hf' : Function.Bijective f') (he : Function.Bijective e)
    (H : ∀ (V : X.Etale) (v : (pointSmallEtale x).fiber.obj V),
      (pointSmallEtale x).toPresheafFiber V v P ≫ f ≫ e =
        c.app (op V) ≫ (pointSmallEtale y).toPresheafFiber _ (geomLift h v) P' ≫ f') :
    Function.Bijective
      (stalkPullback ((presheafToSheaf _ _).map c ≫ (sheafifyPush q).app P') h) := by
  have := (ConcreteCategory.isIso_iff_bijective _).2 hf
  have := (ConcreteCategory.isIso_iff_bijective _).2 hf'
  have := (ConcreteCategory.isIso_iff_bijective _).2 he
  let u := (presheafToSheaf X.smallEtaleTopology _).map c ≫ (sheafifyPush q).app P'
  let i := (pointSmallEtale x).presheafFiber.map (toSheafify X.smallEtaleTopology P)
  let i' := (pointSmallEtale y).presheafFiber.map (toSheafify Y.smallEtaleTopology P')
  have hi : IsIso i := GrothendieckTopology.Point.W_isInvertedBy_presheafFiber _ _
    (GrothendieckTopology.W_toSheafify _ P)
  have hi' : IsIso i' := GrothendieckTopology.Point.W_isInvertedBy_presheafFiber _ _
    (GrothendieckTopology.W_toSheafify _ P')
  have key : i ≫ stalkPullback u h = f ≫ e ≫ inv f' ≫ i' := by
    refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V v ↦ ?_
    have h1 : (pointSmallEtale x).toPresheafFiber V v P ≫ i ≫ stalkPullback u h =
        c.app (op V) ≫ (pointSmallEtale y).toPresheafFiber _ (geomLift h v) P' ≫ i' := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ stalkPullback u h)
        ((pointSmallEtale x).toPresheafFiber_naturality _ V v)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((toSheafify X.smallEtaleTopology P).app (op V) ≫ ·)
        (toPresheafFiber_stalkPullback u h V v)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (NatTrans.congr_app (toSheafify_sheafifyPush c) (op V))).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (c.app (op V) ≫ ·) ?_)
      exact ((pointSmallEtale y).toPresheafFiber_naturality _ _ _).symm
    have h2 := congrArg (· ≫ inv f' ≫ i') (H V v)
    simp only [Category.assoc, IsIso.hom_inv_id_assoc] at h2
    exact h1.trans h2.symm
  have : IsIso (stalkPullback u h) := by
    have h1 : IsIso (i ≫ stalkPullback u h) := by
      rw [key]
      infer_instance
    exact IsIso.of_isIso_comp_left i _
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end ComplementaryLemmas
