/-
The braid group action on tensor powers of modules.
-/
import Canon.Lemmas.BraidRep.SymmetricAction
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The braid group action on tensor powers of modules

In the category of modules over a commutative ring `R`, with the exchange of the tensor factors
as braiding:

* `BraidRep.gen_pi_two_ne_one`: on the tensor square of `R²` the generator of the braid group
  action is not the identity, when `R` is not the zero ring;
* `BraidRep.gen_hom_comp_coordForm_zero_zero`, `BraidRep.coordForm_zero_zero_ne_zero`: the
  symmetric form `x ⊗ y ↦ x₀ y₀` on `R²`, as a morphism from the tensor square, is not changed
  by the generator, and is not zero;
* `BraidRep.not_isZero_unit`: the unit object `R` is not zero, when `R` is not the zero ring.

The same statements hold in the category of finitely generated `R`-modules, whose braiding and
tensor product are those of the category of all modules: `BraidRep.gen_fg_pi_two_ne_one`,
`BraidRep.gen_hom_comp_fgCoordForm_zero_zero`, `BraidRep.fgCoordForm_zero_zero_ne_zero`, and
the tensor powers of its unit object are not zero (`BraidRep.not_isZero_tensorPow_fg_unit`).
-/

namespace BraidRep

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

variable (R) in
/-- The linear form `x ⊗ (y ⊗ r) ↦ x i * (y j * r)` on `R² ⊗ (R² ⊗ R)`, as a morphism from the
tensor square of `R²` to the unit object. -/
noncomputable def coordForm (i j : Fin 2) :
    tensorPow (ModuleCat.of R (Fin 2 → R)) 2 ⟶ 𝟙_ (ModuleCat.{u} R) :=
  ModuleCat.ofHom (LinearMap.mul' R R ∘ₗ TensorProduct.map (LinearMap.proj i)
    (LinearMap.mul' R R ∘ₗ TensorProduct.map (LinearMap.proj j) LinearMap.id))

/-- On the tensor square of `R²` the generator of the braid group action is not the identity,
when `R` is not the zero ring: it exchanges `e₀ ⊗ e₁` and `e₁ ⊗ e₀`. -/
theorem gen_pi_two_ne_one [Nontrivial R] : gen (ModuleCat.of R (Fin 2 → R)) 1 0 ≠ 1 := by
  intro h
  have h1 : (braidFirst (ModuleCat.of R (Fin 2 → R)) (𝟙_ (ModuleCat.{u} R))).hom = 𝟙 _ :=
    congrArg Iso.hom h
  have h2 : (coordForm R 0 1).hom
      ((braidFirst (ModuleCat.of R (Fin 2 → R)) (𝟙_ (ModuleCat.{u} R))).hom
        ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (1 : R)))) = 0 := by
    change (Pi.single 1 1 : Fin 2 → R) 0 * ((Pi.single 0 1 : Fin 2 → R) 1 * 1) = 0
    simp
  rw [h1] at h2
  have h3 : (coordForm R 0 1).hom
      ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (1 : R))) = 1 := by
    change (Pi.single 0 1 : Fin 2 → R) 0 * ((Pi.single 1 1 : Fin 2 → R) 1 * 1) = 1
    simp
  exact zero_ne_one (h2.symm.trans h3)

/-- The symmetric form `x ⊗ y ↦ x₀ y₀` on the tensor square of `R²` is not changed by the
generator of the braid group action. -/
theorem gen_hom_comp_coordForm_zero_zero :
    (gen (ModuleCat.of R (Fin 2 → R)) 1 0).hom ≫ coordForm R 0 0 = coordForm R 0 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold'
  intro (x : Fin 2 → R) (y : Fin 2 → R) (r : R)
  change y 0 * (x 0 * r) = x 0 * (y 0 * r)
  ring

/-- The form `x ⊗ y ↦ x₀ y₀` on the tensor square of `R²` is not zero, when `R` is not the zero
ring. -/
theorem coordForm_zero_zero_ne_zero [Nontrivial R] : coordForm R 0 0 ≠ 0 := by
  intro h
  have h1 : (coordForm R 0 0).hom
      ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] ((Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (1 : R))) = 1 := by
    change (Pi.single 0 1 : Fin 2 → R) 0 * ((Pi.single 0 1 : Fin 2 → R) 0 * 1) = 1
    simp
  rw [h] at h1
  exact zero_ne_one h1

/-- The unit object of the category of `R`-modules is not zero, when `R` is not the zero
ring. -/
theorem not_isZero_unit [Nontrivial R] : ¬ IsZero (𝟙_ (ModuleCat.{u} R)) := fun h =>
  not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1 h)

/-- On the tensor square of `R²`, in the category of finitely generated `R`-modules, the
generator of the braid group action is not the identity, when `R` is not the zero ring. -/
theorem gen_fg_pi_two_ne_one [Nontrivial R] : gen (FGModuleCat.of R (Fin 2 → R)) 1 0 ≠ 1 := by
  intro h
  have h1 := mapAutTensorPow_rep (ModuleCat.isFG R).ι (FGModuleCat.of R (Fin 2 → R)) 2
    (Braid.BraidGroup.σ (n := 2) 0)
  rw [rep_σ (FGModuleCat.of R (Fin 2 → R)) 1 0, h, map_one] at h1
  exact gen_pi_two_ne_one ((rep_σ (ModuleCat.of R (Fin 2 → R)) 1 0).symm.trans h1.symm)

variable (R) in
/-- The linear form `x ⊗ (y ⊗ r) ↦ x i * (y j * r)`, as a morphism of the category of finitely
generated `R`-modules from the tensor square of `R²` to the unit object. -/
noncomputable def fgCoordForm (i j : Fin 2) :
    tensorPow (FGModuleCat.of R (Fin 2 → R)) 2 ⟶ 𝟙_ (FGModuleCat.{u} R) :=
  ObjectProperty.homMk (coordForm R i j)

/-- The symmetric form `x ⊗ y ↦ x₀ y₀` on the tensor square of `R²`, in the category of
finitely generated `R`-modules, is not changed by the generator of the braid group action. -/
theorem gen_hom_comp_fgCoordForm_zero_zero :
    (gen (FGModuleCat.of R (Fin 2 → R)) 1 0).hom ≫ fgCoordForm R 0 0 = fgCoordForm R 0 0 := by
  apply ObjectProperty.hom_ext
  exact gen_hom_comp_coordForm_zero_zero

/-- The form `x ⊗ y ↦ x₀ y₀`, in the category of finitely generated `R`-modules, is not zero,
when `R` is not the zero ring. -/
theorem fgCoordForm_zero_zero_ne_zero [Nontrivial R] : fgCoordForm R 0 0 ≠ 0 := fun h =>
  coordForm_zero_zero_ne_zero (R := R) (congrArg (fun f => f.hom) h)

/-- The tensor powers of the unit object of the category of finitely generated `R`-modules are
not zero, when `R` is not the zero ring. -/
theorem not_isZero_tensorPow_fg_unit [Nontrivial R] (n : ℕ) :
    ¬ IsZero (tensorPow (𝟙_ (FGModuleCat.{u} R)) n) := fun h =>
  not_isZero_unit (R := R)
    ((ModuleCat.isFG R).ι.map_isZero (h.of_iso (tensorPowUnitIso n).symm))

end BraidRep
