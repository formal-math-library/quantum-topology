import Canon.Algebra.Module.GradedModule.TensorHom
import Mathlib.Algebra.Module.Projective
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finiteness and boundedness conditions on graded modules

A graded module is a family `A : ι → Type*` of modules over a semiring `R`, one in each degree.

## Main definitions

* `GradedModule.FiniteType`: every component is a finitely generated module.
* `GradedModule.IsBounded`: only finitely many components are non-zero.
* `GradedModule.IsBoundedBelow`, `GradedModule.IsBoundedAbove`: for a `ℤ`-graded module, the
  components vanish in all sufficiently low, respectively high, degrees.
* `GradedModule.Projective`: every component is a projective module.
-/

namespace GradedModule

variable (R : Type*) [Semiring R] {ι : Type*} (A : ι → Type*) [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)]

/-- A graded module is of finite type when each component `A i` is a finitely generated
`R`-module. -/
def FiniteType : Prop :=
  ∀ i, Module.Finite R (A i)

/-- A graded module is bounded when the set of degrees `i` whose component `A i` is not zero is
finite. The index type is arbitrary, and only the underlying types of the components are used.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.446.
See more: May, Hopf algebra notes, Ch. 1, §1 -/
def IsBounded : Prop :=
  {i | Nontrivial (A i)}.Finite

/-- A `ℤ`-graded module is bounded below when there is an integer `N` such that the component
`A i` is zero for every `i < N`. This is stated with the filter `Filter.atBot`, and `A i = 0` is
`Subsingleton (A i)`; only the underlying types of the components are used.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.446.
See more: May, Hopf algebra notes, Ch. 1, §1 -/
def IsBoundedBelow (A : ℤ → Type*) : Prop :=
  ∀ᶠ i in Filter.atBot, Subsingleton (A i)

/-- A `ℤ`-graded module is bounded above when there is an integer `N` such that the component
`A i` is zero for every `i > N`. This is stated with the filter `Filter.atTop`, and `A i = 0` is
`Subsingleton (A i)`; only the underlying types of the components are used.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.446.
See more: May, Hopf algebra notes, Ch. 1, §1 -/
def IsBoundedAbove (A : ℤ → Type*) : Prop :=
  ∀ᶠ i in Filter.atTop, Subsingleton (A i)

def Projective : Prop :=
  ∀ i, Module.Projective R (A i)

end GradedModule
