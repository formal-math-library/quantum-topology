/-
The invariant sections of a hermitian line bundle over a groupoid.
-/
import Canon.FiniteGauge.HermitianSpace
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Invariant sections of a hermitian line bundle over a groupoid

Freed and Quinn build vector spaces out of constructions that depend on choices.  The choices
and their isomorphisms form a groupoid `C`; a functor `F` from `C` to the metrized complex
lines and their unitary isomorphisms is a hermitian line bundle over `C`; and an invariant
section of `F` is a family of vectors `s c` of the lines `F c`, one for every object `c`, which
the unitary isomorphisms `F ψ` of the morphisms `ψ` carry to each other.  The invariant sections
are the vectors of a complex vector space `V_F`, a subspace of the product of the lines.  Over a
connected groupoid it has dimension zero or one, and dimension one exactly when `F` has no
holonomy.

A groupoid is a category in which every morphism is an isomorphism (`CategoryTheory.IsGroupoid`),
and a functor to the metrized lines is a functor to `FiniteGauge.HermitianSpace` all of whose
values have dimension one.

## Main definitions

* `FiniteGauge.IsInvariantSection F s`: the family `s` is an invariant section of the hermitian
  line bundle `F` over a groupoid.
-/

universe u v w

namespace FiniteGauge

open CategoryTheory

/-- The family `s` of vectors `s c` of the lines `F c`, one for every object `c` of the groupoid
`C`, is an **invariant section** of the functor `F` from `C` to the metrized complex lines and
their unitary isomorphisms: for every morphism `ψ : c ⟶ c'` of `C` the unitary isomorphism `F ψ`
sends `s c` to `s c'`.  Here `C` is a category all of whose morphisms are isomorphisms, and `F`
is a functor to the hermitian vector spaces whose values all have dimension one.  The invariant
sections are the vectors of a subspace `V_F` of the product of the lines `F c`.

See more: freed-quinn-finite-gauge-group p.5 -/
abbrev IsInvariantSection {C : Type u} [Category.{v} C] [IsGroupoid C]
    (F : C ⥤ HermitianSpace.{w}) [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)]
    (s : ∀ c : C, F.obj c) : Prop :=
  s ∈ ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))

end FiniteGauge
