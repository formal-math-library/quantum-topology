import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Tensor schemes

A tensor scheme, or monoidal signature, is the raw material of the graphical language of monoidal
categories: variables for objects, variables for morphisms, and for each morphism variable a
domain and a codomain that are formal tensor words in the object variables.
-/

namespace CategoryTheory

universe u

/-- A *tensor scheme* (monoidal signature): a type `Obj` of object variables, a type `Hom` of
morphism variables, and maps `dom` and `cod` giving each morphism variable its domain and its
codomain. Domains and codomains are formal object terms, the elements of Mathlib's
`FreeMonoidalCategory Obj`: the terms built from the object variables (`of`) and one constant
(`unit`) by a binary operation (`tensor`). No associativity or unit law is imposed on the terms,
so two bracketings of the same word are different terms. No law relates the four pieces of data.

See more: standard textbooks -/
structure TensorScheme : Type (u + 1) where
  /-- The object variables. -/
  Obj : Type u
  /-- The morphism variables. -/
  Hom : Type u
  /-- The domain term of a morphism variable. -/
  dom : Hom → FreeMonoidalCategory Obj
  /-- The codomain term of a morphism variable. -/
  cod : Hom → FreeMonoidalCategory Obj

end CategoryTheory
