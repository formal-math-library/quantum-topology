import Canon.Lemmas.ComplementaryLemmas.EtalePush.StalkMap
import Canon.Lemmas.EtaleDuality.Stalk

/-!
# A criterion for inverse images of étale sheaves

A morphism `u : F ⟶ g_* G` of étale sheaves has an adjoint `g^* F ⟶ G`. This adjoint is an
isomorphism if `u` extends to isomorphisms of the stalks of `F` and `G` at geometric points.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}}

variable {g : Y ⟶ X} {F : EtaleSheaf κ X} {G : EtaleSheaf κ Y} (u : F ⟶ (push κ g).obj G)

/-- A map of stalks that extends `u : F ⟶ g_* G` is the map of stalks of the inverse image. -/
theorem isIso_stalk_map {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ Y}
    {x : Spec (.of Ω) ⟶ X} (hx : s ≫ g = x) (t : (stalk κ x).obj F ⟶ (stalk κ s).obj G) [IsIso t]
    (h : ∀ (V : X.Etale) (v : (pointSmallEtale x).fiber.obj V)
      (z : (pointSmallEtale s).fiber.obj (g.etaleBaseChange.obj V)),
        z.left ≫ pullback.fst V.hom g = v.left →
          (pointSmallEtale x).toPresheafFiber V v F.obj ≫ t =
            u.hom.app (op V) ≫ (pointSmallEtale s).toPresheafFiber _ z G.obj) :
    IsIso ((stalk κ s).map (((pullPushAdj κ g).homEquiv F G).symm u)) := by
  subst hx
  let Φ := pointSmallEtale s
  have := initiallySmall_elements_fiber g s
  let hg := coverPreserving_etaleBaseChange g
  let e := fiberPointSmallEtaleIso g s
  let a : pointSmallEtale (s ≫ g) ⟶ Φ.comap g.etaleBaseChange hg := ⟨e.inv⟩
  let b : Φ.comap g.etaleBaseChange hg ⟶ pointSmallEtale (s ≫ g) := ⟨e.hom⟩
  have hab : a ≫ b = 𝟙 _ := GrothendieckTopology.Point.hom_ext (Iso.hom_inv_id _)
  have hba : b ≫ a = 𝟙 _ := GrothendieckTopology.Point.hom_ext (Iso.inv_hom_id _)
  have ha : IsIso (a.presheafFiber.app F.obj) := ⟨b.presheafFiber.app F.obj, by
    rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.presheafFiber_comp, hba,
      GrothendieckTopology.Point.Hom.presheafFiber_id, NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.presheafFiber_comp, hab,
      GrothendieckTopology.Point.Hom.presheafFiber_id, NatTrans.id_app]⟩
  have h₁ : a.presheafFiber.app F.obj ≫ t =
      (Φ.comap g.etaleBaseChange hg).sheafFiber.map u ≫ stalkMap Φ g.etaleBaseChange hg G := by
    refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V z ↦ ?_
    have h₃ := h V (e.inv.app V z) z rfl
    have h₄ : (Φ.comap g.etaleBaseChange hg).toPresheafFiber V z F.obj ≫
        a.presheafFiber.app F.obj = (pointSmallEtale (s ≫ g)).toPresheafFiber V (e.inv.app V z)
          F.obj := by
      rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
      exact (Φ.comap g.etaleBaseChange hg).toPresheafFiber_presheafFiberDesc _ _ V z
    have h₅ := toPresheafFiber_stalkMap Φ g.etaleBaseChange hg G V z
    have h₆ := (Φ.comap g.etaleBaseChange hg).toPresheafFiber_naturality u.hom V z
    rw [← Category.assoc, h₄, h₃]
    exact (congrArg (u.hom.app (op V) ≫ ·) h₅.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ stalkMap Φ _ _ G) h₆.symm).trans (Category.assoc _ _ _)))
  have h₂ : (Φ.comap g.etaleBaseChange hg).sheafFiber.map u ≫ stalkMap Φ g.etaleBaseChange hg G =
      (Φ.sheafFiberComapIso g.etaleBaseChange hg (ModuleCat.{u} κ)).hom.app F ≫
        (stalk κ s).map (((pullPushAdj κ g).homEquiv F G).symm u) := by
    rw [stalkMap, NatTrans.naturality_assoc, Adjunction.homEquiv_counit]
    exact congrArg (_ ≫ ·) (Φ.sheafFiber.map_comp _ _).symm
  have h₃ : IsIso ((Φ.sheafFiberComapIso g.etaleBaseChange hg (ModuleCat.{u} κ)).hom.app F ≫
      (stalk κ s).map (((pullPushAdj κ g).homEquiv F G).symm u)) := by
    rw [← h₂, ← h₁]
    exact IsIso.comp_isIso' ha ‹_›
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    ((Φ.sheafFiberComapIso g.etaleBaseChange hg (ModuleCat.{u} κ)).app F).isIso_hom h₃

/-- A morphism `F ⟶ g_* G` makes `G` the inverse image of `F` if it induces isomorphisms of the
stalks at geometric points. -/
theorem isIso_homEquiv_symm
    (h : ∀ y : Y, ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (s : Spec (.of Ω) ⟶ Y)
      (x : Spec (.of Ω) ⟶ X) (t : (stalk κ x).obj F ⟶ (stalk κ s).obj G), s default = y ∧
        s ≫ g = x ∧ IsIso t ∧ ∀ (V : X.Etale) (v : (pointSmallEtale x).fiber.obj V)
          (z : (pointSmallEtale s).fiber.obj (g.etaleBaseChange.obj V)),
            z.left ≫ pullback.fst V.hom g = v.left →
              (pointSmallEtale x).toPresheafFiber V v F.obj ≫ t =
                u.hom.app (op V) ≫ (pointSmallEtale s).toPresheafFiber _ z G.obj) :
    IsIso (((pullPushAdj κ g).homEquiv F G).symm u) := by
  choose Ω _ _ s x t hs hx ht h using h
  rw [((isConservative_pointSmallEtale s (Set.eq_univ_of_forall fun y ↦
    Set.mem_iUnion.2 ⟨y, default, hs y⟩)).jointlyReflectIsomorphisms (ModuleCat.{u} κ)).isIso_iff]
  rintro ⟨_, ⟨y⟩⟩
  exact isIso_stalk_map u (hx y) (t y) (h y)

end EtaleDuality.EtaleSheaf
