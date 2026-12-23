/-
Composition with a summand of an identity along a composition of arrow spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose

/-!
# Composition with a summand, one variable held

Let `S` compose arrows of `U` and `V` to arrows of `W`, let `y : b ⟶ t'` be a split summand
inclusion (`p` after `y` is the identity, and some arrow from `y` after `p` to the identity becomes
invertible after `y`). If `x ↦ x ⊗ k` is fully faithful into the arrows to a pair over `t` and
`b`, so is `x ↦ x ⊗ (k ; y)` into the arrows to a pair over `t` and `t'`: it is the first functor
followed by composition with `id ⊗ y`, which has `id ⊗ p` as a one-sided inverse.

* `HigherFusion.full_faithful_of_retraction_counit`: the categorical criterion.
* `HigherFusion.IsSplitInclusion`: a summand inclusion; `full_faithful_compRight_of_retraction`:
  composition with one is fully faithful.
* `HigherFusion.CompSpan.full_faithful_comp_summand`: **the product with a summand.**
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

/-- Images of invertible arrows are invertible, the hypothesis given by hand. -/
theorem isIso_map_of_isIso {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {x y : 𝒞}
    {f : x ⟶ y} (h : IsIso f) : IsIso (F.map f) :=
  have := h
  inferInstance

/-- A functor with a retraction and a comparison back which is invertible on its values is fully
faithful. -/
theorem full_faithful_of_retraction_counit {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {R : 𝒞 ⥤ 𝒟} {S : 𝒟 ⥤ 𝒞} (η : R ⋙ S ≅ 𝟭 𝒞) (ε : S ⋙ R ⟶ 𝟭 𝒟)
    (hε : ∀ x, IsIso (ε.app (R.obj x))) : R.Full ∧ R.Faithful := by
  have : (R ⋙ S).Full := Functor.Full.of_iso η.symm
  have : (R ⋙ S).Faithful := Functor.Faithful.of_iso η.symm
  refine ⟨⟨fun {x y} g => ?_⟩, Functor.Faithful.of_comp R S⟩
  obtain ⟨f, hf⟩ := (R ⋙ S).map_surjective (S.map g)
  refine ⟨f, ?_⟩
  have := hε x
  have h₁ := ε.naturality g
  have h₂ := ε.naturality (R.map f)
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ hf
  rw [hf, h₁] at h₂
  exact ((cancel_epi (ε.app (R.obj x))).1 h₂).symm

section Fixed

variable {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {a b c : Y.Obj}

/-- An arrow with a left inverse whose composite back has a map to the identity that becomes
invertible after the arrow. -/
def IsSplitInclusion (k : hoCat (Y.homSpace b c)) : Prop :=
  ∃ (l : hoCat (Y.homSpace c b))
    (ε : (compFunctor hY c b c).obj (l, k) ⟶ hoCat.mk (Y.idHom c)),
    Nonempty ((compFunctor hY b c b).obj (k, l) ≅ hoCat.mk (Y.idHom b)) ∧
      IsIso ((compFunctor hY b c c).map (Prod.mkHom (𝟙 k) ε))

/-- Composition with a summand inclusion last is fully faithful. -/
theorem full_faithful_compRight_of_retraction (k : hoCat (Y.homSpace b c))
    (l : hoCat (Y.homSpace c b)) (η : (compFunctor hY b c b).obj (k, l) ≅ hoCat.mk (Y.idHom b))
    (ε : (compFunctor hY c b c).obj (l, k) ⟶ hoCat.mk (Y.idHom c))
    (hε : IsIso ((compFunctor hY b c c).map (Prod.mkHom (𝟙 k) ε))) :
    (compRight hY a k).Full ∧ (compRight hY a k).Faithful := by
  let m := hoCat.mk (Y.idHom c)
  let o := hoCat.mk (Y.idHom b)
  obtain ⟨e⟩ := nonempty_compRight_comp hY (a := a) k l
  obtain ⟨e'⟩ := nonempty_compRight_comp hY (a := a) l k
  obtain ⟨ub⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := b)
  obtain ⟨uc⟩ := nonempty_compFunctor_rightUnit hY (a := a) (b := c)
  obtain ⟨A⟩ := nonempty_compFunctor_assoc hY (a := a) (b := b) (c := c) (d := c)
  let F : Prod.sectL (hoCat (Y.homSpace a b)) ((compFunctor hY b c b).obj (k, l)) ≅
      Prod.sectL _ o :=
    NatIso.ofComponents (fun x => (Iso.refl x).prod η) fun f =>
      Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
  let G : Prod.sectL (hoCat (Y.homSpace a c)) ((compFunctor hY c b c).obj (l, k)) ⟶
      Prod.sectL _ m :=
    { app := fun z => Prod.mkHom (𝟙 z) ε
      naturality := fun _ _ f => Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm) }
  refine full_faithful_of_retraction_counit (S := compRight hY a l)
    (e ≪≫ Functor.isoWhiskerRight F _ ≪≫ ub)
    (e'.hom ≫ Functor.whiskerRight G _ ≫ uc.hom) fun x => ?_
  have h : IsIso ((compFunctor hY a c c).map
      (Prod.mkHom (𝟙 ((compFunctor hY a b c).obj (x, k))) ε)) := by
    have h' := (NatIso.isIso_map_iff A (Prod.mkHom (𝟙 x) (Prod.mkHom (𝟙 k) ε))).1
      (isIso_map_of_isIso (compFunctor hY a b c) ((isIso_prod_iff _ _).2 ⟨IsIso.id x, hε⟩))
    have e₀ : (compFunctor hY a b c).map (Prod.mkHom (𝟙 x) (𝟙 k)) = 𝟙 _ :=
      (compFunctor hY a b c).map_id (x, k)
    rw [← e₀]
    exact h'
  exact IsIso.comp_isIso' (Iso.isIso_hom (e'.app _)) (IsIso.comp_isIso' h
    (Iso.isIso_hom (uc.app _)))

end Fixed

namespace CompSpan

variable {n : ℕ} {U V W : NUpleSimplicialSpace.{v} (n + 2)} (S : CompSpan U V W)
  (hW : IsCompleteNFoldSegal W) {o t : U.Obj} {o' b t' : V.Obj} {o'' d₁ d : W.Obj}

include hW in
/-- Identities compose to an identity in both variables. -/
theorem nonempty_comp_idHom_iso (τ : S.Point t b d₁) {k : hoCat (U.homSpace t t)}
    {l : hoCat (V.homSpace b b)} (i : k ≅ hoCat.mk (U.idHom t))
    (j : l ≅ hoCat.mk (V.idHom b)) :
    Nonempty ((S.comp τ τ).obj (k, l) ≅ hoCat.mk (W.idHom d₁)) :=
  (nonempty_comp_idHom S hW τ).map fun e => (S.comp τ τ).mapIso (i.prod j) ≪≫ e

include hW in
/-- **The product with a summand.** If composing with `k` is fully faithful, so is composing with
`k` followed by a summand inclusion. -/
theorem full_faithful_comp_summand (τo : S.Point o o' o'') (τ₁ : S.Point t b d₁)
    (τ : S.Point t t' d) (k : hoCat (V.homSpace o' b))
    (hk : (Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁).Full ∧
      (Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁).Faithful)
    {y₁ : hoCat (V.homSpace b t')} {y : hoCat (V.homSpace o' t')}
    (j : (compFunctor S.isPairSpan.snd_complete o' b t').obj (k, y₁) ≅ y)
    (hy₁ : IsSplitInclusion S.isPairSpan.snd_complete y₁) :
    (Prod.sectL (hoCat (U.homSpace o t)) y ⋙ S.comp τo τ).Full ∧
      (Prod.sectL (hoCat (U.homSpace o t)) y ⋙ S.comp τo τ).Faithful := by
  obtain ⟨p, ε, ⟨η⟩, hε⟩ := hy₁
  let hU := S.isPairSpan.fst_complete
  let hV := S.isPairSpan.snd_complete
  let it := hoCat.mk (U.idHom t)
  obtain ⟨ut⟩ := nonempty_compFunctor_rightUnit hU (a := t) (b := t)
  obtain ⟨uo⟩ := nonempty_compFunctor_rightUnit hU (a := o) (b := t)
  -- the arrows `id ⊗ y₁` and `id ⊗ p`
  let c := (S.comp τ₁ τ).obj (it, y₁)
  let c' := (S.comp τ τ₁).obj (it, p)
  obtain ⟨I₁⟩ := nonempty_arrowComp_interchange S.isPairSpan hW τ₁ τ τ₁
  obtain ⟨I₂⟩ := nonempty_arrowComp_interchange S.isPairSpan hW τ τ₁ τ
  obtain ⟨I₃⟩ := nonempty_arrowComp_interchange S.isPairSpan hW τ₁ τ τ
  obtain ⟨I⟩ := nonempty_arrowComp_interchange S.isPairSpan hW τo τ₁ τ
  obtain ⟨z₁⟩ := nonempty_comp_idHom_iso S hW τ₁ (ut.app it) η
  obtain ⟨z⟩ := nonempty_comp_idHom S hW τ
  let εc : (compFunctor hW d d₁ d).obj (c', c) ⟶ hoCat.mk (W.idHom d) :=
    (I₂.app ((it, p), (it, y₁))).hom ≫ (S.comp τ τ).map (Prod.mkHom (ut.app it).hom ε) ≫ z.hom
  have hεc : IsIso ((compFunctor hW d₁ d d).map (Prod.mkHom (𝟙 c) εc)) := by
    have e : Prod.mkHom (𝟙 c) εc = Prod.mkHom (𝟙 c) (I₂.app ((it, p), (it, y₁))).hom ≫
        Prod.mkHom (𝟙 c) ((S.comp τ τ).map (Prod.mkHom (ut.app it).hom ε)) ≫
          Prod.mkHom (𝟙 c) z.hom :=
      Prod.ext ((Category.comp_id _).trans (Category.comp_id _)).symm rfl
    have h₁ : IsIso ((compFunctor hW d₁ d d).map
        (Prod.mkHom (𝟙 c) ((S.comp τ τ).map (Prod.mkHom (ut.app it).hom ε)))) := by
      rw [show 𝟙 c = (S.comp τ₁ τ).map (𝟙 (it, y₁)) from ((S.comp τ₁ τ).map_id _).symm]
      refine (NatIso.isIso_map_iff I₃
        (Prod.mkHom (𝟙 (it, y₁)) (Prod.mkHom (ut.app it).hom ε))).2 ?_
      exact isIso_map_of_isIso (S.comp τ₁ τ) ((isIso_prod_iff _ _).2
        ⟨isIso_map_of_isIso (compFunctor hU t t t) ((isIso_prod_iff _ _).2
          ⟨IsIso.id it, Iso.isIso_hom (ut.app it)⟩), hε⟩)
    have h₀ : ∀ {a a' : hoCat (W.homSpace d d)} (i : a ≅ a'),
        IsIso ((compFunctor hW d₁ d d).map (Prod.mkHom (𝟙 c) i.hom)) := fun i =>
      isIso_map_of_isIso _ ((isIso_prod_iff _ _).2 ⟨IsIso.id _, Iso.isIso_hom i⟩)
    rw [e, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (h₀ _) (IsIso.comp_isIso' h₁ (h₀ _))
  obtain ⟨hc, hc'⟩ := full_faithful_compRight_of_retraction hW (a := o'') c c'
    (I₁.app ((it, y₁), (it, p)) ≪≫ z₁) εc hεc
  -- composing with `y` is composing with `k`, then with `id ⊗ y₁`
  let F : Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁ ⋙ compRight hW o'' c ≅
      Prod.sectL (hoCat (U.homSpace o t)) y ⋙ S.comp τo τ :=
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {x x'} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (compFunctor hW o'' d₁ d).map
        (Prod.ext rfl ((S.comp τ₁ τ).map_id (it, y₁)).symm) :
      Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁ ⋙ compRight hW o'' c ≅
        (Prod.sectL (hoCat (U.homSpace o t)) k).prod' ((Functor.const _).obj (it, y₁)) ⋙
          (S.comp τo τ₁).prod (S.comp τ₁ τ) ⋙ compFunctor hW o'' d₁ d) ≪≫
    Functor.isoWhiskerLeft _ I ≪≫
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents (fun x => (uo.app x).prod j) fun {x x'} f => by
        refine Prod.ext (uo.hom.naturality f) ?_
        exact (congrArg (· ≫ j.hom) ((compFunctor hV o' b t').map_id (k, y₁))).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)) _
  obtain ⟨hk₁, hk₂⟩ := hk
  have h₁ : (Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁ ⋙ compRight hW o'' c).Full :=
    Functor.Full.of_iso (Functor.associator _ _ _)
  have h₂ : (Prod.sectL (hoCat (U.homSpace o t)) k ⋙ S.comp τo τ₁ ⋙
      compRight hW o'' c).Faithful :=
    Functor.Faithful.of_iso (Functor.associator _ _ _)
  exact ⟨Functor.Full.of_iso F, Functor.Faithful.of_iso F⟩

end CompSpan

end HigherFusion

end
