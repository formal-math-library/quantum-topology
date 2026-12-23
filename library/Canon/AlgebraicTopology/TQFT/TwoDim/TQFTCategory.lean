import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.AlgebraicTopology.TQFT.TwoDim.FrobeniusMonoidal
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RingTheory.TensorProduct.Basic

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct
noncomputable section
universe u v

abbrev TwoDimTQFT (K : Type v) [Field K] {C : OrientedBordismCategory.{u} 1}
    (S : DisjointUnionMonoidal C) : Type _ := TQFT K S
namespace TQFT
variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {K : Type v} [Field K]
  {S : DisjointUnionMonoidal C}
@[ext]
structure Hom (Z Z' : TQFT K S) where
  hom : Z.toFunctor ⟶ Z'.toFunctor
  [isMonoidal : NatTrans.IsMonoidal hom]
attribute [instance] Hom.isMonoidal

abbrev Hom.app {Z Z' : TQFT K S} (φ : Hom Z Z') (Y : S.Cob) := φ.hom.app Y

instance category : Category (TQFT K S) where
  Hom := Hom
  id Z := { hom := 𝟙 Z.toFunctor }
  comp φ ψ := { hom := φ.hom ≫ ψ.hom }
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

def tensor (Z Z' : TQFT K S) : TQFT K S where
  toFunctor := Z.toFunctor.prod' Z'.toFunctor ⋙ MonoidalCategory.tensor (ModuleCat.{v} K)
  map_twist Y Y' W hW x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add _ _ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul a a' => induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul b b' =>
        simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, comp_μ,
          prodMonoidal_tensorObj, tensor_μ, tensor_map, Functor.prod'_μ_fst,
          Functor.prod'_μ_snd, Functor.comp_map, Functor.prod'_map, Category.assoc,
          tensorHom_comp_tensorHom, ModuleCat.hom_comp, LinearMap.coe_comp,
          Function.comp_apply, ModuleCat.MonoidalCategory.tensorμ_apply]
        exact congrArg₂ (· ⊗ₜ[K] ·) (Z.map_twist Y Y' W hW a b)
          (Z'.map_twist Y Y' W hW a' b')

def IsFrobeniusEquiv (Z : TQFT K S) {A : Type*} [CommRing A] [Algebra K A] (τ : A →ₗ[K] K)
    {Y : S.Cob} (m : Cobordism (Y ⊗ Y : S.Cob) Y) (e : Cobordism (𝟙_ S.Cob) Y)
    (c : Cobordism Y (𝟙_ S.Cob)) (f : Z.toFunctor.obj Y ≃ₗ[K] A) : Prop :=
  (∀ x y, f ((μ Z.toFunctor Y Y ≫ Z.toFunctor.map m.toClass).hom (x ⊗ₜ[K] y)) =
      f x * f y) ∧
    f ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass).hom (1 : K)) = 1 ∧
    ∀ x, τ (f x) = (Z.toFunctor.map c.toClass ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom x

end TQFT
structure TQFT.OfFrobenius (K : Type v) [Field K] {C : OrientedBordismCategory.{u} 1}
    (S : DisjointUnionMonoidal C) where
  functor : CommFrobeniusAlgebra.{v, v} K ⥤ TQFT K S
  map_app : ∀ (Y : S.Cob) (m : Cobordism (Y ⊗ Y : S.Cob) Y) (e : Cobordism (𝟙_ S.Cob) Y)
    (c : Cobordism Y (𝟙_ S.Cob)),
    m.IsElementary 2 1 → e.IsElementary 0 1 → c.IsElementary 1 0 →
      ∃ f : ∀ A : CommFrobeniusAlgebra.{v, v} K, (functor.obj A).toFunctor.obj Y ≃ₗ[K] A,
        (∀ A, (functor.obj A).IsFrobeniusEquiv A.form m e c (f A)) ∧
        ∀ {A B : CommFrobeniusAlgebra.{v, v} K} (φ : A ⟶ B) x,
          f B (((functor.map φ).app Y).hom x) = φ.toAlgEquiv (f A x)
