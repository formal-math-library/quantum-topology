/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.ClassicalLanglands.DModule.Linear
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The sheaf of rings `D_X ⊗_k D_X`

A sheaf with two commuting left actions of the differential operators on a scheme over `k` is a
sheaf of modules over the sheaf of rings associated with `U ↦ D_X(U) ⊗_k D_X(U)`.

## Main definitions

* `ClassicalLanglands.biOperatorSheaf`: the sheaf of rings.
* `ClassicalLanglands.biModuleSheafify`: the sheaf of modules of a presheaf of modules over
  `U ↦ D_X(U) ⊗_k D_X(U)`.
* `ClassicalLanglands.firstFactor`, `ClassicalLanglands.secondFactor`: the two maps from `D_X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The `k`-algebra `D_X(U) ⊗_k D_X(U)`. -/
abbrev BiOperators (U : X.left.Opens) : Type u :=
  differentialOperatorsOn X U ⊗[k] differentialOperatorsOn X U

/-- The ring structure of `D_X(U) ⊗_k D_X(U)`. -/
instance biOperatorsRing (U : X.left.Opens) : Ring (BiOperators X U) :=
  Algebra.TensorProduct.instRing (R := k) (A := differentialOperatorsOn X U)
    (B := differentialOperatorsOn X U)

/-- Restriction on `D_X(U) ⊗_k D_X(U)`. -/
def restrictBiOperators {U U' : X.left.Opens} (h : U' ≤ U) :
    BiOperators X U →ₐ[k] BiOperators X U' :=
  Algebra.TensorProduct.map (restrictOperators X h) (restrictOperators X h)

/-- The presheaf of rings `U ↦ D_X(U) ⊗_k D_X(U)`. -/
def biOperatorPresheaf : (Opens X.left)ᵒᵖ ⥤ RingCat.{u} where
  obj U := RingCat.of (BiOperators X U.unop)
  map i := RingCat.ofHom (restrictBiOperators X i.unop.le).toRingHom
  map_id U := by
    have h : restrictBiOperators X (le_refl U.unop) = AlgHom.id k _ :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
    exact congrArg (fun f => RingCat.ofHom (AlgHom.toRingHom f)) h
  map_comp {U V W} i j := by
    have h : restrictBiOperators X (j.unop.le.trans i.unop.le) =
        (restrictBiOperators X j.unop.le).comp (restrictBiOperators X i.unop.le) :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
    exact congrArg (fun f => RingCat.ofHom (AlgHom.toRingHom f)) h

/-- The sheaf of rings associated with `U ↦ D_X(U) ⊗_k D_X(U)`. -/
def biOperatorSheaf : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X.left) RingCat.{u}).obj (biOperatorPresheaf X)

/-- The map from `D_X(U) ⊗_k D_X(U)` to the sections of the associated sheaf. -/
def toBiOperatorSheaf : biOperatorPresheaf X ⟶ (biOperatorSheaf X).obj :=
  toSheafify (Opens.grothendieckTopology X.left) (biOperatorPresheaf X)

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X.left) (toBiOperatorSheaf X) :=
  inferInstanceAs (Presheaf.IsLocallyInjective _
    (toSheafify (Opens.grothendieckTopology X.left) (biOperatorPresheaf X)))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.left) (toBiOperatorSheaf X) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (toSheafify (Opens.grothendieckTopology X.left) (biOperatorPresheaf X)))

/-- The sheaf of modules associated with a presheaf of modules over `U ↦ D_X(U) ⊗_k D_X(U)`. -/
def biModuleSheafify : PresheafOfModules.{u} (biOperatorPresheaf X) ⥤
    SheafOfModules.{u} (biOperatorSheaf X) :=
  PresheafOfModules.sheafification (toBiOperatorSheaf X)

theorem restrictBiOperators_tmul {U U' : X.left.Opens} (h : U' ≤ U)
    (P Q : differentialOperatorsOn X U) :
    restrictBiOperators X h (P ⊗ₜ[k] Q) =
      restrictOperators X h P ⊗ₜ[k] restrictOperators X h Q :=
  Algebra.TensorProduct.map_tmul _ _ P Q

theorem tmul_one_mul_one_tmul {U : X.left.Opens} (P Q : differentialOperatorsOn X U) :
    (P ⊗ₜ[k] 1 : BiOperators X U) * (1 ⊗ₜ[k] Q) = (1 ⊗ₜ[k] Q) * (P ⊗ₜ[k] 1) := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `P ↦ P ⊗ 1` on presheaves. -/
def firstFactorPresheaf : differentialOperatorPresheaf X ⟶ biOperatorPresheaf X where
  app U := RingCat.ofHom (Algebra.TensorProduct.includeLeft (R := k) (S := k)
    (A := differentialOperatorsOn X U.unop) (B := differentialOperatorsOn X U.unop)).toRingHom
  naturality U V i := by
    ext P
    exact Eq.symm ((restrictBiOperators_tmul X i.unop.le
      (show differentialOperatorsOn X U.unop from P) 1).trans
        (congrArg (restrictOperators X i.unop.le P ⊗ₜ[k] ·) (map_one _)))

/-- `P ↦ 1 ⊗ P` on presheaves. -/
def secondFactorPresheaf : differentialOperatorPresheaf X ⟶ biOperatorPresheaf X where
  app U := RingCat.ofHom (Algebra.TensorProduct.includeRight (R := k)
    (A := differentialOperatorsOn X U.unop) (B := differentialOperatorsOn X U.unop)).toRingHom
  naturality U V i := by
    ext P
    exact Eq.symm ((restrictBiOperators_tmul X i.unop.le 1
      (show differentialOperatorsOn X U.unop from P)).trans
        (congrArg (· ⊗ₜ[k] restrictOperators X i.unop.le P) (map_one _)))

/-- The map `P ↦ P ⊗ 1` of sheaves of rings `D_X → D_X ⊗_k D_X`. -/
def firstFactor : differentialOperatorSheaf X ⟶ biOperatorSheaf X :=
  ⟨firstFactorPresheaf X ≫ toBiOperatorSheaf X⟩

/-- The map `P ↦ 1 ⊗ P` of sheaves of rings `D_X → D_X ⊗_k D_X`. -/
def secondFactor : differentialOperatorSheaf X ⟶ biOperatorSheaf X :=
  ⟨secondFactorPresheaf X ≫ toBiOperatorSheaf X⟩

/-- The two factors commute. -/
theorem firstFactor_mul_secondFactor (U : X.left.Opens)
    (P Q : (differentialOperatorSheaf X).obj.obj (op U)) :
    (firstFactor X).hom.app (op U) P * (secondFactor X).hom.app (op U) Q =
      (secondFactor X).hom.app (op U) Q * (firstFactor X).hom.app (op U) P := by
  have h : (firstFactorPresheaf X).app (op U) P * (secondFactorPresheaf X).app (op U) Q =
      (secondFactorPresheaf X).app (op U) Q * (firstFactorPresheaf X).app (op U) P := by
    exact tmul_one_mul_one_tmul X (show differentialOperatorsOn X U from P)
      (show differentialOperatorsOn X U from Q)
  exact ((map_mul ((toBiOperatorSheaf X).app (op U)).hom _ _).symm.trans
    (congrArg _ h)).trans (map_mul ((toBiOperatorSheaf X).app (op U)).hom _ _)

end ClassicalLanglands

end
