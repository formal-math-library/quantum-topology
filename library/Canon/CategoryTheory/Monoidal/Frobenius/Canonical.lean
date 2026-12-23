import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.CategoryTheory.Monoidal.Cartesian.Grp
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.CategoryTheory.Dagger.Monoidal
import Canon.CategoryTheory.Bicategory.Monad.Separable
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Coalgebra.Basic


open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj TensorProduct

noncomputable section

universe w v u

namespace LinearMap

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

def IsAlgebraTrace (τ : A →ₗ[K] K) : Prop :=
  ∀ a b : A, τ (a * b) = τ (b * a)

def IsNondegenerateTrace (τ : A →ₗ[K] K) : Prop :=
  τ.IsAlgebraTrace ∧ ∀ a : A, a ≠ 0 → ∃ b : A, τ (a * b) ≠ 0

end LinearMap

namespace Module.Dual

variable (K A : Type*) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

@[instance_reducible]
def mulCoalgebraStruct : CoalgebraStruct K (Module.Dual K A) where
  comul := (TensorProduct.dualDistribEquiv K A A).symm.toLinearMap ∘ₗ (LinearMap.mul' K A).dualMap
  counit := Module.Dual.eval K A 1

@[instance_reducible]
def opMulCoalgebraStruct : CoalgebraStruct K (Module.Dual K A) where
  comul := (TensorProduct.dualDistribEquiv K A A).symm.toLinearMap ∘ₗ
    (LinearMap.mul' K A ∘ₗ (TensorProduct.comm K A A).toLinearMap).dualMap
  counit := Module.Dual.eval K A 1

variable {K A}

def toDualLeft (φ : Module.Dual K A) : A →ₗ[K] Module.Dual K A :=
  (LinearMap.mul K A).compr₂ φ

def toDualRight (φ : Module.Dual K A) : A →ₗ[K] Module.Dual K A :=
  (LinearMap.mul K A).flip.compr₂ φ

end Module.Dual

@[instance_reducible]
def CoalgebraStruct.transport {K A B : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] (Φ : A ≃ₗ[K] B) (c : CoalgebraStruct K B) :
    CoalgebraStruct K A where
  comul := TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap ∘ₗ c.comul ∘ₗ Φ.toLinearMap
  counit := c.counit ∘ₗ Φ.toLinearMap

namespace CategoryTheory

class IsEndUnitLinear (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  tensorHom_eq (l : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (s : X ⟶ Y) :
    (λ_ X).inv ≫ (l ⊗ₘ s) ≫ (λ_ Y).hom = (ρ_ X).inv ≫ (s ⊗ₘ l) ≫ (ρ_ Y).hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

class FrobeniusObj.IsCanonical [IsEndUnitLinear C] (Q : C) [FrobeniusObj Q] : Prop where
  exists_comul_mul : ∃ l : 𝟙_ C ⟶ 𝟙_ C, IsIso l ∧ Δ[Q] ≫ μ[Q] = (λ_ Q).inv ≫ l ▷ Q ≫ (λ_ Q).hom
  isIso_unit_counit : IsIso (η[Q] ≫ ε[Q])

class FrobeniusObj.IsNormalized [IsEndUnitLinear C] (Q : C)
    [FrobeniusObj Q] : Prop extends IsCanonical Q where
  comul_mul_eq : Δ[Q] ≫ μ[Q] = (λ_ Q).inv ≫ (η[Q] ≫ ε[Q]) ▷ Q ≫ (λ_ Q).hom

section Dagger

variable [DaggerCategory C]

class FrobeniusObj.IsQSystem [Preadditive C] [Linear ℂ C] [IsDaggerMonoidal C]
    [IsEndUnitLinear C] (Q : C) [FrobeniusObj Q] : Prop
    extends IsCanonical Q where
  counit_eq_dagger : ε[Q] = η[Q]†
  mul_eq_dagger : μ[Q] = Δ[Q]†
  exists_comul_mul_smul : ∃ c : ℂ, c ≠ 0 ∧ Δ[Q] ≫ μ[Q] = c • 𝟙 Q
  exists_unit_counit_smul : ∃ c : ℂ, c ≠ 0 ∧ η[Q] ≫ ε[Q] = c • 𝟙 (𝟙_ C)

class FrobeniusObj.IsNormalizedQSystem [Preadditive C] [Linear ℂ C] [IsDaggerMonoidal C]
    [IsEndUnitLinear C] (Q : C) [FrobeniusObj Q] : Prop
    extends IsQSystem Q, IsNormalized Q

def IsRealObj (X : C) : Prop :=
  ∃ r : 𝟙_ C ⟶ X ⊗ X, (ρ_ X).inv ≫ X ◁ r ≫ (α_ X X X).inv ≫ r† ▷ X ≫ (λ_ X).hom = 𝟙 X

def IsPseudoRealObj [Preadditive C] (X : C) : Prop :=
  ∃ r : 𝟙_ C ⟶ X ⊗ X,
    (ρ_ X).inv ≫ X ◁ r ≫ (α_ X X X).inv ≫ (-r)† ▷ X ≫ (λ_ X).hom = 𝟙 X ∧
      (ρ_ X).inv ≫ X ◁ (-r) ≫ (α_ X X X).inv ≫ r† ▷ X ≫ (λ_ X).hom = 𝟙 X

end Dagger

class FrobeniusObj.IsIrreducible (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [IsEndUnitLinear C] (Q : C) [FrobeniusObj Q] : Prop extends IsCanonical Q where
  finrank_hom_unit : Module.finrank k (Q ⟶ 𝟙_ C) = 1
  finrank_unit_hom : Module.finrank k (𝟙_ C ⟶ Q) = 1

end CategoryTheory
