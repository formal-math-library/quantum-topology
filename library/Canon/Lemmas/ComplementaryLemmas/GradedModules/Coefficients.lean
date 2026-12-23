import Canon.Lemmas.ComplementaryLemmas.GradedModules.Spheres
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Rings of coefficients in graded modules

An algebra `A` over `R`, placed in degree zero, is a ring in the category of graded modules. There
are no maps but zero to it from the spheres of other dimensions, as for the spectrum of ordinary
homology with coefficients in `A`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules.GradedMod

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- The algebra `A` in degree zero. -/
def coefficients : GradedMod R := single 0 (ModuleCat.of R A)

/-- The multiplication of the algebra `A` in degree zero. -/
def coeffMul : coefficients R A ⊗ coefficients R A ⟶ coefficients R A :=
  (singleTensor (add_zero 0) _ _).hom ≫ singleMap 0 (ModuleCat.ofHom (LinearMap.mul' R A))

/-- The unit of the algebra `A` in degree zero. -/
def coeffUnit : 𝟙_ (GradedMod R) ⟶ coefficients R A :=
  singleMap 0 (ModuleCat.ofHom (Algebra.linearMap R A))

/-- The multiplication is associative. -/
theorem coeffMul_assoc : (coeffMul R A ▷ coefficients R A) ≫ coeffMul R A =
    (α_ _ _ _).hom ≫ (coefficients R A ◁ coeffMul R A) ≫ coeffMul R A :=
  hom_ext (ModuleCat.hom_ext (TensorProduct.ext_threefold fun (a b c : A) => mul_assoc a b c))

/-- The unit is a left unit of the multiplication. -/
theorem coeffUnit_coeffMul :
    (coeffUnit R A ▷ coefficients R A) ≫ coeffMul R A = (λ_ (coefficients R A)).hom :=
  hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (r : R) (a : A) =>
    (Algebra.smul_def r a).symm))

/-- The unit is a right unit of the multiplication. -/
theorem coeffMul_coeffUnit :
    (coefficients R A ◁ coeffUnit R A) ≫ coeffMul R A = (ρ_ (coefficients R A)).hom :=
  hom_ext (ModuleCat.hom_ext (TensorProduct.ext' fun (a : A) (r : R) =>
    (Algebra.commutes r a).symm.trans (Algebra.smul_def r a).symm))

/-- The maps from the sphere of dimension zero to the coefficients are the elements of the ring. -/
def coeffEquiv : (sphere R 0 ⟶ coefficients R A) ≃+ A where
  toFun f := f.toHom (1 : R)
  invFun a := singleMap 0 (ModuleCat.ofHom (LinearMap.toSpanSingleton R A a))
  left_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R (f.toHom (1 : R) : A))))
  right_inv a := one_smul R a
  map_add' _ _ := rfl

variable {R A}

/-- There are no maps but zero from a sphere of another dimension to the coefficients. -/
theorem eq_zero_of_ne_zero {k : ℤ} (h : k ≠ 0) (f : sphere R k ⟶ coefficients R A) : f = 0 :=
  single_hom_eq_zero h f

/-- The unit corresponds to one. -/
theorem coeffEquiv_coeffUnit : coeffEquiv R A (coeffUnit R A) = 1 := map_one (algebraMap R A)

/-- The product of two maps from the sphere of dimension zero corresponds to the product in `A`. -/
theorem coeffEquiv_mul (x y : sphere R 0 ⟶ coefficients R A) :
    coeffEquiv R A (eqToHom (congrArg (sphere R) (add_zero (0 : ℤ)).symm) ≫ (sphereAdd 0 0).inv ≫
      (x ⊗ₘ y) ≫ coeffMul R A) = coeffEquiv R A x * coeffEquiv R A y := by
  change (eqToHom (congrArg (sphere R) (add_zero (0 : ℤ)).symm) ≫ (sphereAdd 0 0).inv ≫
      (x ⊗ₘ y) ≫ coeffMul R A).toHom (1 : R) = _
  rw [comp_toHom, eqToHom_sphere_toHom (add_zero (0 : ℤ)).symm]
  rfl

end ComplementaryLemmas.GradedModules.GradedMod

end
