/-
Finite-dimensional representations and finite-dimensional modules: the two parts of the library.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Rigid
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Simple

/-!
# Finite-dimensional representations of a bialgebra in the two parts of the library

An object of `Hopf.FDRep k A` is a space with a homomorphism from `A` to its endomorphisms; an
object of `Canon.FinDimModule k A` is a bundled space with such a homomorphism. Repackaging is a
`k`-linear equivalence of monoidal categories, which is the identity on spaces and linear maps.

## Main definitions

* `Hopf.FDRep.toModule k A`: the equivalence.
* `Hopf.FDRep.toModuleCoreMonoidal k A`: its monoidal structure, with identity comparison maps.
-/

universe u v

noncomputable section

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory Canon
open scoped TensorProduct

variable (k : Type u) (A : Type v) [Field k] [Ring A]

section Bialgebra

variable [Bialgebra k A]

/-- A representation as a module of the other part of the library. -/
def toModule : FDRep k A ⥤ FinDimModule k A where
  obj X := ⟨FGModuleCat.of k X.V, X.ρ⟩
  map f := ⟨FGModuleCat.ofHom f.1, fun h => f.2 h⟩

variable {k A}

/-- The linear map under the image of a morphism is that of the morphism. -/
theorem toModule_map_hom {X Y : FDRep k A} (f : X ⟶ Y) :
    ((toModule k A).map f).hom.hom.hom = f.1 := rfl

instance : (toModule k A).Faithful where
  map_injective {_ _ _ _} h := hom_ext (congrArg (fun m => m.hom.hom.hom) h)

instance : (toModule k A).Full where
  map_surjective f := ⟨⟨f.hom.hom.hom, mem_intertwiners f.comm⟩,
    FinDimModule.hom_ext (FGModuleCat.hom_ext rfl)⟩

instance : (toModule k A).EssSurj where
  mem_essImage M := ⟨{ V := M.toFGModuleCat, ρ := M.action },
    ⟨FinDimModule.isoMk (LinearEquiv.toFGModuleCatIso (LinearEquiv.refl k M.toFGModuleCat))
      fun _ => LinearMap.ext fun _ => rfl⟩⟩

instance : (toModule k A).IsEquivalence where

instance : (toModule k A).Additive where
  map_add {_ _ _ _} := FinDimModule.hom_ext (FGModuleCat.hom_ext rfl)

instance : (toModule k A).Linear k where
  map_smul _ _ := FinDimModule.hom_ext (FGModuleCat.hom_ext rfl)

variable (k A) in
/-- Repackaging is monoidal, with identity comparison maps. -/
@[instance_reducible]
def toModuleCoreMonoidal : (toModule k A).CoreMonoidal where
  εIso := FinDimModule.isoMk (Iso.refl _) fun _ => LinearMap.ext fun _ => rfl
  μIso _ _ := FinDimModule.isoMk (Iso.refl _) fun _ => LinearMap.ext fun _ => rfl
  μIso_hom_natural_left _ _ :=
    FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  μIso_hom_natural_right _ _ :=
    FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  associativity _ _ _ :=
    FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
  left_unitality _ :=
    FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  right_unitality _ :=
    FinDimModule.hom_ext (FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

instance : (toModule k A).Monoidal := (toModuleCoreMonoidal k A).toMonoidal

end Bialgebra

end Hopf.FDRep

end
