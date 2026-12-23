/-
The ∞-operad of an associative algebra with a unital module at each side.
-/
import Canon.InfinityCat.FinPointed
import Mathlib.Data.Sign.Defs

/-!
# The ∞-operad `AssocRL`

The coloured operad `AssocRL` has three colours: `M` for an associative algebra, `L` for a unital
module that stands first in a product and `R` for a unital module that stands last.  Its
multimorphisms are linear orders of the inputs, and they compose by concatenation.

## Main definition

* `ComparisonTheorems.IntervalAlgebra.assocRL`: the ∞-operad `AssocRL`, the nerve of its category of
  operators with the map to the nerve of pointed finite sets.

Its ingredients carry the name `AssocRL`:

* `ComparisonTheorems.IntervalAlgebra.AssocRL.IsMultimorphism`: the linear orders that are multimorphisms.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators`: the category of operators.
-/

universe w

open CategoryTheory Simplicial InfinityCat

namespace ComparisonTheorems.IntervalAlgebra

namespace AssocRL

/-- The set `{M, L, R}` of colours.  The colours are recorded as signs, `L` and `R` by the signs of
the end points of `[-1, 1]` to which they belong, and `M` by `0`. -/
abbrev Colour : Type :=
  SignType

/-- The colour of the algebra. -/
abbrev Colour.M : Colour :=
  0

/-- The colour of the module that stands first. -/
abbrev Colour.L : Colour :=
  -1

/-- The colour of the module that stands last. -/
abbrev Colour.R : Colour :=
  1

/-- Let `σ` colour the elements of a finite set, and let the list `l` give a linear order of that
set, its elements being listed in increasing order.  This linear order is a *multimorphism* from `σ`
to the colour `c` if every element is coloured `M` or `c`, an element coloured `L` is the minimum
and an element coloured `R` is the maximum. -/
def IsMultimorphism {I : Type*} (σ : I → Colour) (l : List I) (c : Colour) : Prop :=
  ∀ i ∈ l, (σ i = .M ∨ σ i = c) ∧ (σ i = .L → l.head? = some i) ∧ (σ i = .R → l.getLast? = some i)

namespace IsMultimorphism

variable {I J : Type*} {σ : I → Colour} {τ : J → Colour}

/-- The order of a set with one element is a multimorphism to the colour of this element. -/
theorem singleton (σ : I → Colour) (i : I) : IsMultimorphism σ [i] (σ i) := fun j hj => by
  obtain rfl := List.mem_singleton.1 hj
  exact ⟨.inr rfl, fun _ => rfl, fun _ => rfl⟩

/-- Multimorphisms compose by concatenation of linear orders. -/
theorem flatMap {l : List J} {φ : J → List I} {c : Colour} (hl : IsMultimorphism τ l c)
    (hφ : ∀ j, IsMultimorphism σ (φ j) (τ j)) : IsMultimorphism σ (l.flatMap φ) c := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
  obtain ⟨h₁, h₂, h₃⟩ := hφ j i hij
  obtain ⟨h₄, h₅, h₆⟩ := hl j hj
  refine ⟨h₁.elim .inl fun h => h ▸ h₄, fun h => ?_, fun h => ?_⟩
  · have hτ : τ j = .L := h₁.elim (fun h' => by simp [h'] at h) fun h' => h' ▸ h
    obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 (h₅ hτ)
    obtain ⟨m, hm⟩ := List.head?_eq_some_iff.1 (h₂ h)
    rw [List.flatMap_cons, hm, List.cons_append, List.head?_cons]
  · have hτ : τ j = .R := h₁.elim (fun h' => by simp [h'] at h) fun h' => h' ▸ h
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 (h₆ hτ)
    obtain ⟨m, hm⟩ := List.getLast?_eq_some_iff.1 (h₃ h)
    rw [List.flatMap_append, List.flatMap_singleton, hm, ← List.append_assoc, List.getLast?_concat]

end IsMultimorphism

/-- An object of the category of operators: a pointed finite set `{*, 1, …, n}`, recorded by the
number `n`, with a colouring of its points other than the base point. -/
def Operators : Type w :=
  ULift.{w} (Σ n : ℕ, Fin n → Colour)

namespace Operators

/-- The object with a given colouring. -/
abbrev of {n : ℕ} (σ : Fin n → Colour) : Operators.{w} :=
  ULift.up ⟨n, σ⟩

/-- The number of points other than the base point. -/
abbrev card (X : Operators.{w}) : ℕ :=
  X.down.1

/-- The colour of a point. -/
abbrev colour (X : Operators.{w}) : Fin X.card → Colour :=
  X.down.2

/-- A map `α` of pointed finite sets, whose value `none` stands for the base point, and a list for
every point `j` other than the base point form a morphism from `X` to `Y` if the list of `j` gives a
linear order of the fibre of `α` over `j`, and this is a multimorphism to the colour of `j`. -/
def IsHom (X Y : Operators.{w})
    (f : (Fin X.card → Option (Fin Y.card)) × (Fin Y.card → List (Fin X.card))) : Prop :=
  ∀ j, (f.2 j).Nodup ∧ (∀ i, i ∈ f.2 j ↔ f.1 i = some j) ∧
    IsMultimorphism X.colour (f.2 j) (Y.colour j)

/-- A morphism of the category of operators: a map of pointed finite sets, with a multimorphism
from the fibre over every point other than the base point to the colour of this point. -/
def Hom (X Y : Operators.{w}) : Type :=
  {f : (Fin X.card → Option (Fin Y.card)) × (Fin Y.card → List (Fin X.card)) // IsHom X Y f}

namespace Hom

variable {X Y Z : Operators.{w}}

/-- The map of pointed finite sets of a morphism. -/
def map (f : Hom X Y) : Fin X.card → Option (Fin Y.card) :=
  f.1.1

/-- The fibre of a morphism over a point, listed in increasing order. -/
def fibre (f : Hom X Y) : Fin Y.card → List (Fin X.card) :=
  f.1.2

/-- No point occurs twice in a fibre. -/
theorem nodup_fibre (f : Hom X Y) (j : Fin Y.card) : (f.fibre j).Nodup :=
  (f.2 j).1

/-- The fibre over `j` consists of the points that are sent to `j`. -/
theorem mem_fibre (f : Hom X Y) {i : Fin X.card} {j : Fin Y.card} :
    i ∈ f.fibre j ↔ f.map i = some j :=
  (f.2 j).2.1 i

/-- The linear order of a fibre is a multimorphism. -/
theorem isMultimorphism (f : Hom X Y) (j : Fin Y.card) :
    IsMultimorphism X.colour (f.fibre j) (Y.colour j) :=
  (f.2 j).2.2

/-- Two morphisms with the same map and the same linear orders are equal. -/
theorem ext {f g : Hom X Y} (h₁ : f.map = g.map) (h₂ : f.fibre = g.fibre) : f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

end Hom

/-- The category of operators.  Maps of pointed finite sets compose as usual and linear orders by
concatenation. -/
instance category : Category.{0} Operators.{w} where
  Hom := Hom
  id X := ⟨(some, fun j => [j]), fun j => ⟨List.nodup_singleton _,
    fun i => by rw [List.mem_singleton, Option.some_inj], .singleton X.colour j⟩⟩
  comp f g := ⟨(fun i => (f.map i).bind g.map, fun k => (g.fibre k).flatMap f.fibre), fun k =>
    ⟨List.nodup_flatMap.2 ⟨fun j _ => f.nodup_fibre j, (g.nodup_fibre k).imp fun hab i h₁ h₂ =>
        hab (Option.some_inj.1 ((f.mem_fibre.1 h₁).symm.trans (f.mem_fibre.1 h₂)))⟩,
      fun i => by simp only [List.mem_flatMap, Option.bind_eq_some_iff, Hom.mem_fibre, and_comm],
      (g.isMultimorphism k).flatMap f.isMultimorphism⟩⟩
  id_comp f := Hom.ext rfl (funext fun _ => List.flatMap_singleton' _)
  comp_id f := Hom.ext (funext fun i => Option.bind_fun_some (f.map i))
    (funext fun _ => List.flatMap_singleton _ _)
  assoc f g h := Hom.ext (funext fun i => Option.bind_assoc (f.map i) _ _)
    (funext fun _ => List.flatMap_assoc.symm)

/-- The functor to pointed finite sets that forgets the colours and the linear orders. -/
def forget : Operators.{w} ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.card
  map f := Hom.map f

end Operators

end AssocRL

/-- The ∞-operad `AssocRL` of an associative algebra with a unital module at each side, in the form
of its category of operators: a simplicial set with a map to the nerve of pointed finite sets.

It has three colours, `M`, `L` and `R`.  For a finite set `I` and a colouring `σ` of its elements,

* the multimorphisms from `σ` to `M` are the linear orders of `I` if every element is coloured `M`,
  and there are none otherwise;
* the multimorphisms from `σ` to `L` are the linear orders of `I` in which the element coloured
  `L`, if there is one, is the minimum; there are none if an element is coloured `R` or if two
  elements are coloured `L`;
* the multimorphisms from `σ` to `R` are the linear orders of `I` in which the element coloured
  `R`, if there is one, is the maximum; there are none if an element is coloured `L` or if two
  elements are coloured `R`.

Multimorphisms compose by concatenation of linear orders.

The simplicial set is the nerve of the category of operators.  An object of this category is a
pointed finite set `{*, 1, …, n}` with a colouring of its points other than the base point.  A
morphism is a map of pointed finite sets, with a multimorphism from the fibre over every point `j`
other than the base point to the colour of `j`.

See more: ayala-francis-primer p.19
Convention: `L` stands first in a linear order and `R` last, a linear order is the list of its elements in increasing order, and the operad, whose sets of multimorphisms are discrete, is presented by the nerve of its category of operators over pointed finite sets. -/
def assocRL : Σ X : SSet.{w}, (X ⟶ NFin.{w}) :=
  ⟨nerve AssocRL.Operators.{w}, nerveMap AssocRL.Operators.forget⟩

end ComparisonTheorems.IntervalAlgebra
