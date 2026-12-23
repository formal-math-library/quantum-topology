import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.FieldTheory.Separable

universe v u u'

namespace CategoryTheory

open Limits

structure IsFiniteLengthObject {C : Type u} [Category.{v} C] (X : C) : Prop where
  isArtinianObject : IsArtinianObject X
  isNoetherianObject : IsNoetherianObject X

class IsFiniteAbelian (k : Type u') [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop where
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)
  isFiniteLengthObject (X : C) : IsFiniteLengthObject X
  enoughProjectives : EnoughProjectives C
  exists_finset_simple : ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y)

class IsAbsolutelySimple (k : Type u') [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (X : C) : Prop extends Simple X where
  surjective_algebraMap : Function.Surjective (algebraMap k (End X))

class IsAbsolutelySemisimple (k : Type u') [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop extends IsFiniteAbelian k C, IsSemisimpleCategory C where
  isSeparable_center (S : C) [Simple S] : Algebra.IsSeparable k (Subalgebra.center k (End S))

class IsCauchyComplete (C : Type u) [Category.{v} C] [Preadditive C] : Prop
    extends HasFiniteBiproducts C, IsIdempotentComplete C

end CategoryTheory
