import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

/-!
# The coherence of the stack of line bundles

The structure isomorphisms of the stack of line bundles are the comparisons of two inverse images in
turn with the inverse image along the composite.

## Main results

* `AlgebraicGeometry.LineBundleStack.moduleHom_mapComp'_hom`: the structure isomorphisms.
* `AlgebraicGeometry.LineBundleStack.moduleHom_pullHom`: inverse images of morphisms between inverse
  images.
-/

universe w v u v' u' w₁ v₁ u₁

open CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso)
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The structure isomorphisms of the underlying groupoids. -/
theorem coreLocallyDiscrete_mapComp_app [Bicategory.IsLocallyDiscrete B] (Φ : B ⥤ᵖ Cat.{v', u'})
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : Φ.coreLocallyDiscrete.obj a) :
    ((Φ.coreLocallyDiscrete.mapComp f g).hom.toNatTrans.app x).iso.hom =
      (Φ.mapComp f g).hom.toNatTrans.app x.of :=
  rfl

/-- The structure isomorphisms of a full subpseudofunctor. -/
theorem fullsubcategory_mapComp_app {Φ : B ⥤ᵖ Cat.{v', u'}} (P : Φ.ObjectProperty)
    [P.IsClosedUnderMapObj] {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : P.fullsubcategory.obj a) :
    ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app x).hom =
      (Φ.mapComp f g).hom.toNatTrans.app x.obj :=
  rfl

/-- The structure isomorphisms of the composite of a functor and a pseudofunctor. -/
theorem comp_mapComp_app {D : Type w} [Category.{v} D] {E : Type u} [Category.{v₁} E] (H : D ⥤ E)
    (Ψ : LocallyDiscrete E ⥤ᵖ Cat.{v', u'}) {R S T : LocallyDiscrete D} (f : R ⟶ S) (g : S ⟶ T)
    (x : Ψ.obj (H.toPseudofunctor.obj R)) :
    ∃ h, ((H.toPseudofunctor.comp Ψ).mapComp f g).hom.toNatTrans.app x =
      eqToHom h ≫
        (Ψ.mapComp (H.toPseudofunctor.map f) (H.toPseudofunctor.map g)).hom.toNatTrans.app x :=
  ⟨_, congrArg (· ≫ _) (map₂_app_eq_eqToHom Ψ (H.toPseudofunctor.mapComp f g).hom x)⟩

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry.LineBundleStack

/-- The structure isomorphisms of inverse images of modules. -/
theorem moduleInverseImage_mapComp_app {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (p : a ⟶ b)
    (q : b ⟶ c) (M : a.as.unop.Modules) :
    (moduleInverseImage.mapComp p q).hom.toNatTrans.app M =
      (Scheme.Modules.pullbackComp q.as.unop p.as.unop).inv.app M := by
  simp [moduleInverseImage]
  rfl

/-- The identification of inverse images along equal morphisms. -/
theorem eqToHom_pullback {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g) (M : Y.Modules)
    (h : (Scheme.Modules.pullback f).obj M = (Scheme.Modules.pullback g).obj M) :
    eqToHom h = (Scheme.Modules.pullbackCongr e).hom.app M := by
  subst e
  rfl

/-- The inverse of the comparison along a composite. -/
theorem pullbackCongr_hom_comp_pullbackComp_inv {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {k : X ⟶ Z} (e : f ≫ g = k) (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr e.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp f g).inv.app M = (pullbackCompCongrIso e M).inv := by
  subst e
  simp [pullbackCompCongrIso, Scheme.Modules.pullbackCongr]

variable {C : Type w} [Category.{v} C] {F : C ⥤ Scheme.{u}}

/-- The structure isomorphisms of the stack of line bundles in terms of those of composites. -/
theorem mapComp_hom_eq {a b c : LocallyDiscrete Cᵒᵖ} (p : a ⟶ b) (q : b ⟶ c)
    (x : (lineBundleStack F).obj a)
    (e : F.map (p ≫ q).as.unop = F.map q.as.unop ≫ F.map p.as.unop) :
    (((lineBundleStack F).mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      (Scheme.Modules.pullbackCongr e).hom.app x.of.obj ≫
        (Scheme.Modules.pullbackComp (F.map q.as.unop) (F.map p.as.unop)).inv.app x.of.obj := by
  have h := (congrArg (fun φ => φ.hom) (Pseudofunctor.coreLocallyDiscrete_mapComp_app
    (invertibleProperty F).fullsubcategory p q x)).trans
      (Pseudofunctor.fullsubcategory_mapComp_app (invertibleProperty F) p q x.of)
  obtain ⟨h', e'⟩ := Pseudofunctor.comp_mapComp_app F.op moduleInverseImage p q x.of.obj
  refine (h.trans e').trans ?_
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · exact eqToHom_pullback e _ h'
  · exact moduleInverseImage_mapComp_app _ _ _

/-- The structure isomorphisms of the stack of line bundles, along an equal composite. -/
theorem mapComp'_eq {a b c : LocallyDiscrete Cᵒᵖ} (p : a ⟶ b) (q : b ⟶ c) (r : a ⟶ c)
    (hr : p ≫ q = r) (x : (lineBundleStack F).obj a)
    (e : F.map q.as.unop ≫ F.map p.as.unop = F.map r.as.unop) :
    (((lineBundleStack F).mapComp' p q r hr).hom.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso e x.of.obj).inv := by
  subst hr
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (mapComp_hom_eq p q x e.symm).trans (pullbackCongr_hom_comp_pullbackComp_inv e _)

section

variable {a b c : C} {x y z : (lineBundleStack F).obj ⟨op c⟩}

/-- The map of modules of a morphism of line bundles. -/
def moduleHom (φ : x ⟶ y) : Quiver.Hom (V := (F.obj c).Modules) x.of.obj y.of.obj :=
  φ.iso.hom.hom

theorem moduleHom_comp (φ : x ⟶ y) (ψ : y ⟶ z) :
    moduleHom (φ ≫ ψ) = moduleHom φ ≫ moduleHom ψ :=
  rfl

theorem moduleHom_id (x : (lineBundleStack F).obj ⟨op c⟩) : moduleHom (𝟙 x) = 𝟙 _ :=
  rfl

theorem hom_ext {φ ψ : x ⟶ y} (h : moduleHom φ = moduleHom ψ) : φ = ψ :=
  Core.hom_ext (ObjectProperty.hom_ext _ h)

/-- The inverse image of a morphism of line bundles. -/
theorem moduleHom_map (g : b ⟶ c) (φ : x ⟶ y) :
    moduleHom (((lineBundleStack F).map g.op.toLoc).toFunctor.map φ) =
      (Scheme.Modules.pullback (F.map g)).map (moduleHom φ :) :=
  rfl

variable {g : a ⟶ b} {h : b ⟶ c} {k : a ⟶ c} (hk : h.op.toLoc ≫ g.op.toLoc = k.op.toLoc)
  (e : F.map g ≫ F.map h = F.map k) (x₀ : (lineBundleStack F).obj ⟨op c⟩)

/-- The structure isomorphisms of the stack of line bundles. -/
theorem moduleHom_mapComp'_hom :
    moduleHom (((lineBundleStack F).mapComp' h.op.toLoc g.op.toLoc k.op.toLoc
      hk).hom.toNatTrans.app x₀) = (pullbackCompCongrIso e x₀.of.obj).inv :=
  mapComp'_eq h.op.toLoc g.op.toLoc k.op.toLoc hk x₀ e

/-- The inverses of the structure isomorphisms of the stack of line bundles. -/
theorem moduleHom_mapComp'_inv :
    moduleHom (((lineBundleStack F).mapComp' h.op.toLoc g.op.toLoc k.op.toLoc
      hk).inv.toNatTrans.app x₀) = (pullbackCompCongrIso e x₀.of.obj).hom := by
  refine (cancel_epi (pullbackCompCongrIso e x₀.of.obj).inv).1
    (Eq.trans ?_ (Iso.inv_hom_id _).symm)
  refine (congrArg (· ≫ _) (moduleHom_mapComp'_hom hk e x₀).symm).trans ?_
  refine (moduleHom_comp _ _).symm.trans ?_
  rw [Cat.Hom.hom_inv_id_toNatTrans_app]
  rfl

end

/-- The inverse image of a morphism between inverse images of line bundles. -/
theorem moduleHom_pullHom {X₁ X₂ Y Y' : C} {x₁ : (lineBundleStack F).obj ⟨op X₁⟩}
    {x₂ : (lineBundleStack F).obj ⟨op X₂⟩} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((lineBundleStack F).map f₁.op.toLoc).toFunctor.obj x₁ ⟶
      ((lineBundleStack F).map f₂.op.toLoc).toFunctor.obj x₂) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁)
    (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (e₁ : F.map g ≫ F.map f₁ = F.map gf₁) (e₂ : F.map g ≫ F.map f₂ = F.map gf₂) :
    moduleHom (pullHom φ g gf₁ gf₂ h₁ h₂) =
      (pullbackCompCongrIso e₁ x₁.of.obj).inv ≫
        (Scheme.Modules.pullback (F.map g)).map (moduleHom φ :) ≫
          (pullbackCompCongrIso e₂ x₂.of.obj).hom :=
  (moduleHom_comp _ _).trans (congrArg₂ (· ≫ ·) (moduleHom_mapComp'_hom _ e₁ x₁)
    ((moduleHom_comp _ _).trans
      (congrArg₂ (· ≫ ·) (moduleHom_map g φ) (moduleHom_mapComp'_inv _ e₂ x₂))))

end AlgebraicGeometry.LineBundleStack
