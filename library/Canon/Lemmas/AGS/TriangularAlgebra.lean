/-
The algebra of upper triangular rational matrices as a monoid object.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Upper triangular matrices of size two

The algebra of rational upper triangular matrices of size two is a monoid object of
finite-dimensional vector spaces. The left annihilator of its idempotent `E₂₂` is a two-sided
ideal with quotient `ℚ`, although `E₂₂` is not central.

## Main definitions

* `AGS.Triangular.upper`: the subalgebra of upper triangular matrices.
* `AGS.Triangular.upperMon`: its monoid object.
* `AGS.Triangular.element`: the morphism out of the unit of an element.
* `AGS.Triangular.cornerEntry`: the entry `(2, 2)` of a morphism out of the unit.
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace AGS.Triangular

/-- The rational upper triangular matrices of size two. -/
def upper : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb, zero_mul, mul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at *
    rw [ha, hb, add_zero]
  algebraMap_mem' r := by simp [Matrix.algebraMap_eq_diagonal]

/-- The upper triangular matrices as an object. -/
abbrev upperObj : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ upper

/-- Their multiplication and unit. -/
@[instance_reducible]
def upperMon : MonObj upperObj where
  one := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ upper 1)
  mul := FGModuleCat.ofHom (LinearMap.mul' ℚ upper)
  one_mul := FGModuleCat.hom_ext (TensorProduct.ext' fun (r : ℚ) (a : upper) => by
    change (r • (1 : upper)) * a = r • a
    rw [smul_mul_assoc, _root_.one_mul])
  mul_one := FGModuleCat.hom_ext (TensorProduct.ext' fun (a : upper) (r : ℚ) => by
    change a * (r • (1 : upper)) = r • a
    rw [mul_smul_comm, _root_.mul_one])
  mul_assoc := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c =>
    _root_.mul_assoc (a : upper) b c)

/-- The idempotent `E₂₂`. -/
def corner : upper := ⟨!![0, 0; 0, 1], rfl⟩

/-- The nilpotent matrix `E₁₂`. -/
def nilpotent : upper := ⟨!![0, 1; 0, 0], rfl⟩

theorem corner_mul_nilpotent : corner * nilpotent = 0 := by
  apply Subtype.ext
  show !![(0 : ℚ), 0; 0, 1] * !![(0 : ℚ), 1; 0, 0] = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem nilpotent_mul_corner : nilpotent * corner = nilpotent := by
  apply Subtype.ext
  show !![(0 : ℚ), 1; 0, 0] * !![(0 : ℚ), 0; 0, 1] = !![0, 1; 0, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem nilpotent_ne_zero : nilpotent ≠ 0 := fun h => by
  have := congrArg (fun x : upper => (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  simp [nilpotent] at this

/-- The morphism out of the unit with value `x` at `1`. -/
def element (x : upper) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ upperObj :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ upper x)

/-- Morphisms out of the unit are determined by their values at `1`. -/
theorem element_injective : Function.Injective element := fun x y h => by
  have := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ upperObj => f.hom.hom (1 : ℚ)) h
  change ((1 : ℚ) • x : upper) = (1 : ℚ) • y at this
  simpa using this

theorem element_surjective : Function.Surjective element := fun f =>
  ⟨f.hom.hom (1 : ℚ), FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℚ _))⟩

/-- The entry `(2, 2)` of the value at `1`. -/
def cornerEntry : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ upperObj) →ₗ[ℚ] ℚ where
  toFun f := ((show upper from f.hom.hom (1 : ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cornerEntry_element (x : upper) :
    cornerEntry (element x) = (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
  show (((1 : ℚ) • x : upper) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = _
  rw [one_smul]

/-- The entry `(2, 2)` is multiplicative. -/
theorem entry_mul (x y : upper) :
    ((x * y : upper) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 =
      (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 * (y : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
  have hx : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := x.2
  simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

/-- The left annihilator of `E₂₂` is the kernel of the entry `(2, 2)`. -/
theorem corner_mul_eq_zero_iff (x : upper) :
    corner * x = 0 ↔ (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := by
  have hx : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := x.2
  constructor
  · intro h
    have := congrArg (fun z : upper => (z : Matrix (Fin 2) (Fin 2) ℚ) 1 1) h
    simpa [corner, Matrix.mul_apply, Fin.sum_univ_two] using this
  · intro h
    apply Subtype.ext
    show !![(0 : ℚ), 0; 0, 1] * (x : Matrix (Fin 2) (Fin 2) ℚ) = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, h]

attribute [local instance] upperMon in
/-- The product of two elements as morphisms out of the unit. -/
theorem element_mul (x y : upper) :
    (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (element x ⊗ₘ element y) ≫ μ[upperObj] =
      element (x * y) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change ((1 : ℚ) • x) * ((1 : ℚ) • y) = (1 : ℚ) • (x * y)
  simp only [one_smul]

end AGS.Triangular
