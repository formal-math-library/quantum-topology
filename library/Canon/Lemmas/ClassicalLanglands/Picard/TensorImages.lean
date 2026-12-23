import Canon.Lemmas.CategoryTheory.GrothendieckOfElements
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Tensor products of line bundles and inverse images

For a functor `F` to schemes the inverse image of a tensor product of line bundles is the tensor
product of the inverse images, compatibly with composites in the stack of line bundles along `F`.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.stackTensor`: the tensor product of two line bundles over
  one object, with `AlgebraicGeometry.LineBundleTensor.stackTensorHom` for morphisms over one map.
* `AlgebraicGeometry.LineBundleTensor.stackTensorImage`: the comparison.

## Main results

* `AlgebraicGeometry.LineBundleTensor.imageComp_stackTensor`: its law for composites.
-/

universe u

open CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules (tensorPullback tensorMap pullbackCompCongrIso)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {D : Type*} [Category* D] (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
  {a b d : LocallyDiscrete D}

/-- The image of an object under a composite. -/
def imageComp (s : a ⟶ b) (t : b ⟶ d) (r : a ⟶ d) (h : s ≫ t = r) (c : G.obj a) :
    (G.map t).toFunctor.obj ((G.map s).toFunctor.obj c) ⟶ (G.map r).toFunctor.obj c :=
  (G.mapComp' s t r h).inv.toNatTrans.app c

/-- The comparison of a classified functor is that of the images of the object. -/
theorem Grothendieck.ofElementsFiber_eq {C : Type*} [Category* C] (F : C ⥤ D) {d₀ : D}
    (c : G.obj ⟨d₀⟩) {P : C ⥤ Type u} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q) {p q : P.Elements} (φ : p ⟶ q)
    (h : (ξ p).toLoc ≫ (F.map φ.1).toLoc = (ξ q).toLoc) :
    ofElementsFiber F G c ξ hξ φ = G.imageComp (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc h c :=
  rfl

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}}

/-- The maps of modules of an isomorphism of functors to line bundles are inverse. -/
theorem inv_app_comp_hom_app {A : Cat.{u, u + 1}} {d : LocallyDiscrete Cᵒᵖ}
    {G₁ G₂ : A ⟶ (lineBundleStack F).obj d} (θ : G₁ ≅ G₂) (a : A) :
    (θ.inv.toNatTrans.app a).iso.hom.hom ≫ (θ.hom.toNatTrans.app a).iso.hom.hom = 𝟙 _ := by
  have h : θ.inv.toNatTrans.app a ≫ θ.hom.toNatTrans.app a = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  exact congrArg (fun t => t.iso.hom.hom) h

/-- A left inverse of the inverse of an isomorphism is the isomorphism. -/
theorem eq_hom_of_comp_eq_id {E : Type*} [Category* E] {M N : E} (e : M ≅ N) {a : M ⟶ N}
    {b : N ⟶ M} (h : a ≫ b = 𝟙 M) (hb : b = e.inv) : a = e.hom :=
  (Iso.comp_inv_eq_id e).1 (hb ▸ h)

/-- The map of modules under a morphism of line bundles. -/
abbrev lineMap {a : LocallyDiscrete Cᵒᵖ} {x y : (lineBundleStack F).obj a} (φ : x ⟶ y) :
    x.of.obj ⟶ y.of.obj :=
  φ.iso.hom.hom

/-- The map of modules of the coherence of inverse images. -/
theorem lineMap_imageComp {a b d : LocallyDiscrete Cᵒᵖ} (s : a ⟶ b) (t : b ⟶ d) (r : a ⟶ d)
    (h : s ≫ t = r) (e : F.map t.as.unop ≫ F.map s.as.unop = F.map r.as.unop)
    (c : (lineBundleStack F).obj a) :
    lineMap ((lineBundleStack F).imageComp s t r h c) =
      (pullbackCompCongrIso e c.of.obj).hom := by
  subst h
  refine eq_hom_of_comp_eq_id (pullbackCompCongrIso e c.of.obj)
    (inv_app_comp_hom_app ((lineBundleStack F).mapComp' s t _ rfl) c) ?_
  have h₀ := lineBundleStack_mapComp_eq F (rfl : s ≫ t = s ≫ t) e c
  rw [eqToHom_refl, Category.id_comp] at h₀
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact h₀

/-- The tensor product of two line bundles over one object. -/
def stackTensor {a : LocallyDiscrete Cᵒᵖ} (x y : (lineBundleStack F).obj a) :
    (lineBundleStack F).obj a :=
  ⟨⟨Scheme.Modules.tensorObj x.of.obj y.of.obj, x.of.property.tensorObj y.of.property⟩⟩

/-- The tensor product of two morphisms over one map. -/
def stackTensorHom {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b) {x y : (lineBundleStack F).obj a}
    {x' y' : (lineBundleStack F).obj b} (u : ((lineBundleStack F).map t).toFunctor.obj x ⟶ x')
    (v : ((lineBundleStack F).map t).toFunctor.obj y ⟶ y') :
    ((lineBundleStack F).map t).toFunctor.obj (stackTensor x y) ⟶ stackTensor x' y' :=
  have := (Scheme.Modules.IsInvertible.isVectorBundle x.of.property).isIso_tensorPullback
    (F.map t.as.unop) (Scheme.Modules.IsInvertible.isVectorBundle y.of.property)
  ⟨ObjectProperty.isoMk _ (asIso (tensorPullback (F.map t.as.unop) x.of.obj y.of.obj) ≪≫
    Scheme.Modules.tensorMapIso ((ObjectProperty.ι _).mapIso u.iso)
      ((ObjectProperty.ι _).mapIso v.iso))⟩

/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
def stackTensorImage {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b) (x y : (lineBundleStack F).obj a) :
    ((lineBundleStack F).map t).toFunctor.obj (stackTensor x y) ⟶
      stackTensor (((lineBundleStack F).map t).toFunctor.obj x)
        (((lineBundleStack F).map t).toFunctor.obj y) :=
  have := (Scheme.Modules.IsInvertible.isVectorBundle x.of.property).isIso_tensorPullback
    (F.map t.as.unop) (Scheme.Modules.IsInvertible.isVectorBundle y.of.property)
  ⟨ObjectProperty.isoMk _ (asIso (tensorPullback (F.map t.as.unop) x.of.obj y.of.obj))⟩

/-- The map of modules of a composite. -/
theorem lineMap_comp {a : LocallyDiscrete Cᵒᵖ} {x y z : (lineBundleStack F).obj a} (φ : x ⟶ y)
    (ψ : y ⟶ z) : lineMap (φ ≫ ψ) = lineMap φ ≫ lineMap ψ :=
  rfl

/-- The map of modules of an inverse image. -/
theorem lineMap_map {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b) {x y : (lineBundleStack F).obj a}
    (φ : x ⟶ y) : lineMap (((lineBundleStack F).map t).toFunctor.map φ) =
      (Scheme.Modules.pullback (F.map t.as.unop)).map (lineMap φ) :=
  rfl

/-- The map of modules of the comparison. -/
theorem lineMap_stackTensorImage {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b)
    (x y : (lineBundleStack F).obj a) :
    lineMap (stackTensorImage t x y) = tensorPullback (F.map t.as.unop) x.of.obj y.of.obj :=
  rfl

/-- The map of modules under a product of morphisms. -/
theorem lineMap_stackTensorHom {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b)
    {x y : (lineBundleStack F).obj a} {x' y' : (lineBundleStack F).obj b}
    (u : ((lineBundleStack F).map t).toFunctor.obj x ⟶ x')
    (v : ((lineBundleStack F).map t).toFunctor.obj y ⟶ y') : lineMap (stackTensorHom t u v) =
      tensorPullback (F.map t.as.unop) x.of.obj y.of.obj ≫ tensorMap (lineMap u) (lineMap v) :=
  congrArg (tensorPullback (F.map t.as.unop) x.of.obj y.of.obj ≫ ·)
    (Scheme.Modules.tensorMapIso_hom _ _)

/-- The comparison of tensor products is compatible with composites. -/
theorem imageComp_stackTensor {a b d : LocallyDiscrete Cᵒᵖ} (s : a ⟶ b) (t : b ⟶ d)
    (r : a ⟶ d) (h : s ≫ t = r) (x y : (lineBundleStack F).obj a) :
    (lineBundleStack F).imageComp s t r h (stackTensor x y) ≫
        stackTensorImage r x y =
      ((lineBundleStack F).map t).toFunctor.map (stackTensorImage s x y) ≫
        stackTensorHom t ((lineBundleStack F).imageComp s t r h x)
          ((lineBundleStack F).imageComp s t r h y) := by
  have e : F.map t.as.unop ≫ F.map s.as.unop = F.map r.as.unop := by
    subst h
    exact (F.map_comp _ _).symm
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  change lineMap _ = lineMap _
  rw [lineMap_comp, lineMap_comp, lineMap_map, lineMap_stackTensorHom, lineMap_stackTensorImage,
    lineMap_stackTensorImage, lineMap_imageComp s t r h e, lineMap_imageComp s t r h e,
    lineMap_imageComp s t r h e]
  exact (Scheme.Modules.tensorPullback_comp (F.map t.as.unop) (F.map s.as.unop) e x.of.obj
    y.of.obj).symm

section Points

variable {D : Type (u + 1)} [Category.{u} D] {H : D ⥤ Cᵒᵖ}

variable {P : D ⥤ Type u} {d₀ : Cᵒᵖ} (c c' : (lineBundleStack F).obj ⟨d₀⟩)
  (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q)

open CategoryTheory.Pseudofunctor.Grothendieck

/-- The comparison of tensor products is natural in the points of a classified functor. -/
theorem ofElementsFiber_stackTensor {p q : P.Elements} (φ : p ⟶ q) :
    ofElementsFiber H (lineBundleStack F) (stackTensor c c') ξ hξ φ ≫
        stackTensorImage (ξ q).toLoc c c' =
      ((lineBundleStack F).map (H.map φ.1).toLoc).toFunctor.map
          (stackTensorImage (ξ p).toLoc c c') ≫
        stackTensorHom (H.map φ.1).toLoc (ofElementsFiber H (lineBundleStack F) c ξ hξ φ)
          (ofElementsFiber H (lineBundleStack F) c' ξ hξ φ) := by
  have h : (ξ p).toLoc ≫ (H.map φ.1).toLoc = (ξ q).toLoc := by rw [← Quiver.Hom.comp_toLoc, hξ φ]
  rw [ofElementsFiber_eq _ _ _ _ _ _ h, ofElementsFiber_eq _ _ _ _ _ _ h,
    ofElementsFiber_eq _ _ _ _ _ _ h]
  exact imageComp_stackTensor (ξ p).toLoc (H.map φ.1).toLoc (ξ q).toLoc h c c'

end Points

end AlgebraicGeometry.LineBundleTensor

end
