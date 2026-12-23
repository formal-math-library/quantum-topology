import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic

universe v u

open CategoryTheory Opposite

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{v} R)

/-- A module is an Artinian object of the category of modules exactly when it is an Artinian
module: subobjects and submodules form isomorphic lattices. -/
theorem isArtinianObject_iff_isArtinian : IsArtinianObject M ↔ IsArtinian R M := by
  rw [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]
  exact ⟨fun _ => (subobjectModule M).symm.toOrderEmbedding.wellFoundedLT,
    fun _ => (subobjectModule M).toOrderEmbedding.wellFoundedLT⟩

/-- A module is a Noetherian object of the category of modules exactly when it is a Noetherian
module. -/
theorem isNoetherianObject_iff_isNoetherian : IsNoetherianObject M ↔ IsNoetherian R M := by
  rw [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject, isNoetherian_iff']
  exact ⟨fun _ => (subobjectModule M).symm.toOrderEmbedding.wellFoundedGT,
    fun _ => (subobjectModule M).toOrderEmbedding.wellFoundedGT⟩

/-- The integers are a Noetherian object of the category of abelian groups. -/
theorem isNoetherianObject_int : IsNoetherianObject (ModuleCat.of ℤ ℤ) :=
  (isNoetherianObject_iff_isNoetherian _).2 (inferInstanceAs (IsNoetherian ℤ ℤ))

/-- The integers are not an Artinian object of the category of abelian groups: an Artinian
domain is a field. -/
theorem not_isArtinianObject_int : ¬ IsArtinianObject (ModuleCat.of ℤ ℤ) := fun h =>
  have : IsArtinianRing ℤ := (isArtinianObject_iff_isArtinian _).1 h
  Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

end ModuleCat

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] (X : C)

/-- In an abelian category, the opposite of an object is Artinian in the opposite category
exactly when the object is Noetherian: passing to the opposite category reverses the lattice
of subobjects. -/
theorem isArtinianObject_op_iff : IsArtinianObject (op X) ↔ IsNoetherianObject X := by
  rw [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject,
    IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  exact ⟨fun _ => ⟨((Abelian.subobjectIsoSubobjectOp X).toOrderEmbedding.wellFoundedGT).wf⟩,
    fun _ => ⟨((Abelian.subobjectIsoSubobjectOp X).symm.toOrderEmbedding.wellFoundedGT).wf⟩⟩

/-- In an abelian category, the opposite of an object is Noetherian in the opposite category
exactly when the object is Artinian. -/
theorem isNoetherianObject_op_iff : IsNoetherianObject (op X) ↔ IsArtinianObject X := by
  rw [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject,
    IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]
  exact ⟨fun _ => ⟨((Abelian.subobjectIsoSubobjectOp X).toOrderEmbedding.wellFoundedLT).wf⟩,
    fun _ => ⟨((Abelian.subobjectIsoSubobjectOp X).symm.toOrderEmbedding.wellFoundedLT).wf⟩⟩

end CategoryTheory
