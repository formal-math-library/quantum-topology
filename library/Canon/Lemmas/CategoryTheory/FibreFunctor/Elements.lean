import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Monoidal functors to modules, on elements

For a monoidal functor `F : C ⥤ ModuleCat k` the comparison `μ` is an isomorphism, so the elements
of `F (A ⊗ B)` are the sums of the images of pure tensors. We say how the images of associators,
unitors, braidings and whiskered morphisms act on these.

* `tensorImage`: the element of `F (A ⊗ B)` of a pair of elements.
* `hom_ext_tensorImage`, `hom_ext_tensorImage₃`: morphisms out of `A ⊗ B`, or out of
  `(A ⊗ B) ⊗ E`, agree if their images do on these elements and `F` is faithful.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The image in `F (A ⊗ B)` of the pure tensor of `a` and `b`. -/
noncomputable def tensorImage (A B : C) : F.obj A →ₗ[k] F.obj B →ₗ[k] F.obj (A ⊗ B) :=
  (TensorProduct.mk k (F.obj A) (F.obj B)).compr₂ (μ F A B).hom

theorem tensorImage_apply (A B : C) (a : F.obj A) (b : F.obj B) :
    tensorImage F A B a b = (μ F A B).hom (a ⊗ₜ b) := rfl

/-- The comparison `δ`, as a linear map into the tensor product of modules. -/
noncomputable def tensorSplit (A B : C) : F.obj (A ⊗ B) →ₗ[k] F.obj A ⊗[k] F.obj B :=
  (δ F A B).hom

/-- The linear map `tensorSplit` is injective. -/
theorem tensorSplit_injective (A B : C) : Function.Injective (tensorSplit F A B) :=
  Function.LeftInverse.injective (g := (μ F A B).hom) fun x =>
    congrArg (fun f => (ModuleCat.Hom.hom f) x) (Functor.Monoidal.δ_μ F A B)

/-- `tensorSplit` undoes `μ` on pure tensors. -/
theorem tensorSplit_tensorImage (A B : C) (a : F.obj A) (b : F.obj B) :
    tensorSplit F A B (tensorImage F A B a b) = a ⊗ₜ b :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (Functor.Monoidal.μ_δ F A B)

/-- Linear maps out of `F (A ⊗ B)` agree if they agree on images of pure tensors. -/
theorem linearMap_ext_tensorImage {A B : C} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : F.obj (A ⊗ B) →ₗ[k] M}
    (h : ∀ a b, f (tensorImage F A B a b) = g (tensorImage F A B a b)) : f = g := by
  have h' : f ∘ₗ (μ F A B).hom = g ∘ₗ (μ F A B).hom := TensorProduct.ext' h
  ext x
  have hx : (μ F A B).hom ((δ F A B).hom x) = x :=
    congrArg (fun f => (ModuleCat.Hom.hom f) x) (Functor.Monoidal.δ_μ F A B)
  rw [← hx]
  exact LinearMap.congr_fun h' _

/-- Linear maps out of `F ((A ⊗ B) ⊗ E)` agree if they agree on images of pure tensors. -/
theorem linearMap_ext_tensorImage₃ {A B E : C} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : F.obj ((A ⊗ B) ⊗ E) →ₗ[k] M}
    (h : ∀ a b e, f (tensorImage F _ E (tensorImage F A B a b) e) =
      g (tensorImage F _ E (tensorImage F A B a b) e)) : f = g := by
  refine linearMap_ext_tensorImage F fun x e => ?_
  have h' : f ∘ₗ (tensorImage F _ E).flip e = g ∘ₗ (tensorImage F _ E).flip e :=
    linearMap_ext_tensorImage F fun a b => h a b e
  exact LinearMap.congr_fun h' x

/-- Morphisms out of `A ⊗ B` agree if their images agree on images of pure tensors. -/
theorem hom_ext_tensorImage [F.Faithful] {A B Z : C} {f g : A ⊗ B ⟶ Z}
    (h : ∀ a b, (F.map f).hom (tensorImage F A B a b) = (F.map g).hom (tensorImage F A B a b)) :
    f = g :=
  F.map_injective (ModuleCat.hom_ext (linearMap_ext_tensorImage F h))

/-- Morphisms out of `(A ⊗ B) ⊗ E` agree if their images agree on images of pure tensors. -/
theorem hom_ext_tensorImage₃ [F.Faithful] {A B E Z : C} {f g : (A ⊗ B) ⊗ E ⟶ Z}
    (h : ∀ a b e, (F.map f).hom (tensorImage F _ E (tensorImage F A B a b) e) =
      (F.map g).hom (tensorImage F _ E (tensorImage F A B a b) e)) : f = g :=
  F.map_injective (ModuleCat.hom_ext (linearMap_ext_tensorImage₃ F h))

/-- The image of `f ▷ B` acts on the first factor. -/
theorem map_whiskerRight_tensorImage {A A' : C} (f : A ⟶ A') (B : C) (a : F.obj A)
    (b : F.obj B) :
    (F.map (f ▷ B)).hom (tensorImage F A B a b) = tensorImage F A' B ((F.map f).hom a) b :=
  (congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (μ_natural_left F f B)).symm

/-- The image of `A ◁ g` acts on the second factor. -/
theorem map_whiskerLeft_tensorImage (A : C) {B B' : C} (g : B ⟶ B') (a : F.obj A)
    (b : F.obj B) :
    (F.map (A ◁ g)).hom (tensorImage F A B a b) = tensorImage F A B' a ((F.map g).hom b) :=
  (congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b)) (μ_natural_right F A g)).symm

/-- The image of the associator moves the brackets. -/
theorem map_associator_tensorImage (A B E : C) (a : F.obj A) (b : F.obj B) (e : F.obj E) :
    (F.map (α_ A B E).hom).hom (tensorImage F _ E (tensorImage F A B a b) e) =
      tensorImage F A _ a (tensorImage F B E b e) :=
  congrArg (fun f => (ModuleCat.Hom.hom f) ((a ⊗ₜ[k] b) ⊗ₜ[k] e))
    (Functor.LaxMonoidal.associativity F A B E)

/-- The image of the inverse associator moves the brackets back. -/
theorem map_associator_inv_tensorImage (A B E : C) (a : F.obj A) (b : F.obj B) (e : F.obj E) :
    (F.map (α_ A B E).inv).hom (tensorImage F A _ a (tensorImage F B E b e)) =
      tensorImage F _ E (tensorImage F A B a b) e := by
  rw [← map_associator_tensorImage, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← F.map_comp, Iso.hom_inv_id, F.map_id]
  rfl

/-- The vector of `F 𝟙` that is the unit. -/
noncomputable def unitVector : F.obj (𝟙_ C) := (ε F).hom (1 : k)

/-- Every vector of `F 𝟙` is a multiple of the unit vector. -/
theorem eq_smul_unitVector (x : F.obj (𝟙_ C)) : x = (η F).hom x • unitVector F := by
  have hx : (ε F).hom ((η F).hom x) = x :=
    congrArg (fun f => (ModuleCat.Hom.hom f) x) (Functor.Monoidal.η_ε F)
  have h1 : ((η F).hom x : k) = ((η F).hom x : k) • (1 : k) := (mul_one _).symm
  exact hx.symm.trans ((congrArg (ε F).hom h1).trans (map_smul _ _ _))

/-- The coordinate of the unit vector is one. -/
theorem η_unitVector : (η F).hom (unitVector F) = (1 : k) :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k)) (Functor.Monoidal.ε_η F)

/-- The image of the left unitor forgets the unit vector. -/
theorem map_leftUnitor_tensorImage (A : C) (a : F.obj A) :
    (F.map (λ_ A).hom).hom (tensorImage F _ A (unitVector F) a) = a :=
  ((congrArg (fun f => (ModuleCat.Hom.hom f) ((1 : k) ⊗ₜ[k] a))
    (Functor.LaxMonoidal.left_unitality F A)).symm.trans (one_smul k a))

/-- The image of the right unitor forgets the unit vector. -/
theorem map_rightUnitor_tensorImage (A : C) (a : F.obj A) :
    (F.map (ρ_ A).hom).hom (tensorImage F A _ a (unitVector F)) = a :=
  ((congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] (1 : k)))
    (Functor.LaxMonoidal.right_unitality F A)).symm.trans (one_smul k a))

/-- The image of the inverse left unitor inserts the unit vector. -/
theorem map_leftUnitor_inv (A : C) (a : F.obj A) :
    (F.map (λ_ A).inv).hom a = tensorImage F _ A (unitVector F) a := by
  conv_lhs => rw [← map_leftUnitor_tensorImage F A a]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  rfl

/-- The image of the inverse right unitor inserts the unit vector. -/
theorem map_rightUnitor_inv (A : C) (a : F.obj A) :
    (F.map (ρ_ A).inv).hom a = tensorImage F A _ a (unitVector F) := by
  conv_lhs => rw [← map_rightUnitor_tensorImage F A a]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  rfl

end CategoryTheory.FibreFunctor

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided]

/-- The image of the braiding exchanges the factors. -/
theorem map_braiding_tensorImage (A B : C) (a : F.obj A) (b : F.obj B) :
    (F.map (β_ A B).hom).hom (tensorImage F A B a b) = tensorImage F B A b a :=
  congrArg (fun f => (ModuleCat.Hom.hom f) (a ⊗ₜ[k] b))
    (Functor.LaxBraided.braided (F := F) A B)

end CategoryTheory.FibreFunctor
