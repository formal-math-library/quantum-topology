import Canon.Lemmas.CategoryTheory.FibreFunctor.Bialgebra
import Canon.Lemmas.CategoryTheory.FibreFunctor.Recognition

/-!
# The comparison with comodules is monoidal

For a monoidal functor `F` to finite-dimensional vector spaces the comparison functor
`toComodule F` is monoidal, by the tensor comparison of `F`; a braiding that `F` respects becomes
the flip of the factors. With `toComodule_isEquivalence` this makes a category with a fibre
functor the tensor category of comodules over its Hopf algebra of coefficients.

* `CategoryTheory.FibreFunctor.toComoduleCoreMonoidal`, the `Monoidal` instance.
* `CategoryTheory.FibreFunctor.toComodule_map_braiding`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [∀ X, Module.Finite k (F.obj X)]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- The image of the left unitor on a multiple of the unit vector. -/
theorem map_leftUnitor_smul_tensorImage (X : C) (c : k) (a : F.obj X) :
    (F.map (λ_ X).hom).hom (tensorImage F (𝟙_ C) X (c • unitVector F) a) = c • a := by
  rw [map_smul, LinearMap.smul_apply, map_smul, map_leftUnitor_tensorImage]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- The image of the right unitor on a multiple of the unit vector. -/
theorem map_rightUnitor_smul_tensorImage (X : C) (c : k) (a : F.obj X) :
    (F.map (ρ_ X).hom).hom (tensorImage F X (𝟙_ C) a (c • unitVector F)) = c • a := by
  rw [map_smul, map_smul, map_rightUnitor_tensorImage]

/-- The tensor comparison of `F` as an isomorphism of vector spaces. -/
def tensorImageEquiv (X Y : C) : F.obj X ⊗[k] F.obj Y ≃ₗ[k] F.obj (X ⊗ Y) :=
  LinearEquiv.ofLinearMap (TensorProduct.lift (tensorImage F X Y)) (tensorSplit F X Y)
    (linearMap_ext_tensorImage F fun a b => by
      rw [LinearMap.comp_apply, tensorSplit_tensorImage, TensorProduct.lift.tmul,
        LinearMap.id_apply])
    (TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul, tensorSplit_tensorImage,
        LinearMap.id_apply])

/-- The unit comparison of `F` as an isomorphism of vector spaces. -/
def unitImageEquiv : k ≃ₗ[k] F.obj (𝟙_ C) :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton k _ (unitVector F)) (unitDual F)
    (LinearMap.ext fun x => (eq_unitDual_smul F x).symm)
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, unitDual_unitVector,
        LinearMap.id_apply]))

/-- The tensor comparison of the functor to comodules. -/
def toComoduleTensorIso (X Y : C) :
    (toComodule F).obj X ⊗ (toComodule F).obj Y ≅ (toComodule F).obj (X ⊗ Y) :=
  FDComod.isoOfLinearEquiv (M := FDComod.tensorObj (comoduleObj F X) (comoduleObj F Y))
    (N := comoduleObj F (X ⊗ Y)) (tensorImageEquiv F X Y)
    (TensorProduct.ext' fun a b => coendCoact_tensorImage F X Y a b)

/-- The unit comparison of the functor to comodules. -/
def toComoduleUnitIso :
    𝟙_ (FDComod k (CoendCoalgebra F)) ≅ (toComodule F).obj (𝟙_ C) :=
  FDComod.isoOfLinearEquiv (M := FDComod.unitObj k (CoendCoalgebra F))
    (N := comoduleObj F (𝟙_ C)) (unitImageEquiv F)
    (LinearMap.ext_ring (by
      change coendCoact F (𝟙_ C) ((1 : k) • unitVector F) = ((1 : k) • unitVector F) ⊗ₜ 1
      rw [one_smul, coendCoact_unitVector]))

/-- The comparison functor is monoidal. -/
def toComoduleCoreMonoidal : (toComodule F).CoreMonoidal where
  εIso := toComoduleUnitIso F
  μIso := toComoduleTensorIso F
  μIso_hom_natural_left f Z := FDComod.hom_ext (TensorProduct.ext' fun a b =>
    (map_whiskerRight_tensorImage F f Z a b).symm)
  μIso_hom_natural_right Z f := FDComod.hom_ext (TensorProduct.ext' fun a b =>
    (map_whiskerLeft_tensorImage F Z f a b).symm)
  associativity X Y Z := FDComod.hom_ext (TensorProduct.ext_threefold fun a b c =>
    map_associator_tensorImage F X Y Z a b c)
  left_unitality X := FDComod.hom_ext (TensorProduct.ext' fun c a =>
    (map_leftUnitor_smul_tensorImage F X c a).symm)
  right_unitality X := FDComod.hom_ext (TensorProduct.ext' fun a c =>
    (map_rightUnitor_smul_tensorImage F X c a).symm)

/-- The monoidal structure of the comparison functor. -/
instance : (toComodule F).Monoidal := (toComoduleCoreMonoidal F).toMonoidal

end

end CategoryTheory.FibreFunctor

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Braided] [∀ X, Module.Finite k (F.obj X)]

/-- The comparison turns the braiding into the flip of the factors. -/
theorem toComodule_map_braiding (X Y : C) (a : F.obj X) (b : F.obj Y) :
    FDComod.Hom.toLinearMap ((toComodule F).map (β_ X Y).hom)
        (tensorImageEquiv F X Y (a ⊗ₜ b)) = tensorImageEquiv F Y X (b ⊗ₜ a) :=
  map_braiding_tensorImage F X Y a b

end CategoryTheory.FibreFunctor
