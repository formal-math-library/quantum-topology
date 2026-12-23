import Canon.Lemmas.EtaleDuality.Basic
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Restriction of étale sheaves along étale morphisms

The inverse image of an étale sheaf along an étale morphism `j : U ⟶ X` is its restriction: its
sections over an étale scheme over `U` are those of the sheaf over the same scheme, now over `X`.

## Main definitions

* `EtaleDuality.EtaleSheaf.restrict j`: the restriction of étale sheaves.
* `EtaleDuality.EtaleSheaf.restrictIso j`: it is the inverse image.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- Composition with an étale morphism preserves compatible families of sections. -/
theorem compatiblePreserving_etaleCompose :
    CompatiblePreserving X.smallEtaleTopology j.etaleCompose where
  compatible F Z T x hx V₁ V₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h := by
    have hl : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := congrArg (·.left) h
    let W' : U.Etale := MorphismProperty.Over.mk ⊤ (f₁.left ≫ V₁.hom)
      (MorphismProperty.comp_mem _ f₁.left V₁.hom (inferInstance : Etale f₁.left) V₁.prop)
    let e : W ⟶ j.etaleCompose.obj W' := MorphismProperty.Over.homMk (𝟙 W.left)
      ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (MorphismProperty.Over.w f₁)))
      trivial
    let a : W' ⟶ V₁ := MorphismProperty.Over.homMk f₁.left rfl trivial
    let b : W' ⟶ V₂ := MorphismProperty.Over.homMk f₂.left
      (((congrArg (f₂.left ≫ ·) (MorphismProperty.Over.w g₂)).symm.trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ Z.hom) hl).symm.trans
          ((Category.assoc _ _ _).trans (congrArg (f₁.left ≫ ·) (MorphismProperty.Over.w g₁)))))
      trivial
    have ha : f₁ = e ≫ j.etaleCompose.map a :=
      MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have hb : f₂ = e ≫ j.etaleCompose.map b :=
      MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    rw [ha, hb, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (F.obj.map e.op) (hx a b hg₁ hg₂ (MorphismProperty.Over.Hom.ext hl))

/-- Composition with an étale morphism is a continuous functor of the étale sites. -/
instance : j.etaleCompose.IsContinuous U.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_etaleCompose j)
    ⟨fun {V S} hS ↦ by
      rw [mem_smallEtaleTopology_iff] at hS ⊢
      intro x
      obtain ⟨W, g, hg, hx⟩ := hS x
      exact ⟨_, j.etaleCompose.map g, S.image_mem_functorPushforward _ hg, hx⟩⟩

namespace EtaleSheaf

/-- The restriction of étale sheaves along an étale morphism. -/
abbrev restrict : EtaleSheaf κ X ⥤ EtaleSheaf κ U :=
  j.etaleCompose.sheafPushforwardContinuous (ModuleCat.{u} κ) U.smallEtaleTopology
    X.smallEtaleTopology

/-- Restriction is left adjoint to the direct image. -/
def restrictPushAdj : restrict κ j ⊣ push κ j :=
  ((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance
    trivial).op.whiskerLeft (ModuleCat.{u} κ)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
      (Iso.refl _) (Iso.refl _)

/-- The inverse image along an étale morphism is the restriction. -/
def restrictIso : restrict κ j ≅ pull κ j :=
  (restrictPushAdj κ j).leftAdjointUniq (pullPushAdj κ j)

end EtaleSheaf

end EtaleDuality
