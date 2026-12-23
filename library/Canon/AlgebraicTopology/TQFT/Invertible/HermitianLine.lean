import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.CategoryTheory.Core

/-!
# Finite-dimensional Hilbert spaces and their unitary maps

The file defines the groupoid of finite-dimensional complex inner product spaces and unitary
isomorphisms, with the topology of the operator norm on the sets of morphisms, and the functor that
forgets the inner products.
-/

open CategoryTheory

universe u

noncomputable section

/-- A finite-dimensional complex inner product space. -/
structure HermitianSpace where
  /-- The underlying type. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]

attribute [instance] HermitianSpace.normedAddCommGroup HermitianSpace.innerProductSpace
  HermitianSpace.finiteDimensional

namespace HermitianSpace

instance : CoeSort HermitianSpace.{u} (Type u) := ⟨carrier⟩

/-- The object given by a finite-dimensional complex inner product space `V`. -/
abbrev of (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    HermitianSpace.{u} :=
  ⟨V⟩

/-- The morphisms: unitary isomorphisms. -/
@[ext]
structure Hom (X Y : HermitianSpace.{u}) where
  /-- The linear isometric equivalence. -/
  unitary : X ≃ₗᵢ[ℂ] Y

instance groupoid : Groupoid.{u} HermitianSpace.{u} where
  Hom := Hom
  id X := ⟨.refl ℂ X⟩
  comp f g := ⟨f.unitary.trans g.unitary⟩
  id_comp _ := Hom.ext (DFunLike.ext _ _ fun _ => rfl)
  comp_id _ := Hom.ext (DFunLike.ext _ _ fun _ => rfl)
  assoc _ _ _ := Hom.ext (DFunLike.ext _ _ fun _ => rfl)
  inv f := ⟨f.unitary.symm⟩
  inv_comp f := Hom.ext (DFunLike.ext _ _ f.unitary.apply_symm_apply)
  comp_inv f := Hom.ext (DFunLike.ext _ _ f.unitary.symm_apply_apply)

instance instTopologicalSpaceHom (X Y : HermitianSpace.{u}) : TopologicalSpace (X ⟶ Y) :=
  TopologicalSpace.induced (fun f : X ⟶ Y => (f.unitary : X →L[ℂ] Y)) inferInstance

/-- The functor to finite-dimensional complex vector spaces and their isomorphisms that forgets the
inner products. -/
def toVect : HermitianSpace.{u} ⥤ Core (FGModuleCat.{u} ℂ) :=
  Core.functorToCore
    { obj X := FGModuleCat.of ℂ X
      map {X Y} f := FGModuleCat.ofHom (f.unitary : X →ₗ[ℂ] Y)
      map_id _ := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      map_comp _ _ := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

end HermitianSpace
