import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Mathlib.CategoryTheory.FintypeCat

/-!
# Finite sets as stacks

Each of the finite sets, as schemes over a field, is the spectrum of an algebra, a finite power
of the field.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.toStacksMap`: the passage to the finite sets of one universe
  lower.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

/-- A finite set, in the universe of the stacks. -/
structure FiniteStack : Type (u + 1) where
  /-- The number of elements. -/
  card : ℕ

instance : Category.{u} FiniteStack.{u} where
  Hom X Y := ULift.{u} (Fin X.card) → ULift.{u} (Fin Y.card)
  id _ := id
  comp f g := g ∘ f

/-- The elements of a finite set. -/
def elements : FiniteStack.{u} ⥤ Type u where
  obj X := ULift.{u} (Fin X.card)
  map f := ↾f

/-- The spectrum of an algebra. The algebras are the finite powers of the field. -/
abbrev spectrum : FiniteStack.{u}ᵒᵖᵒᵖ ⥤ FiniteStack.{u} := unopUnop FiniteStack.{u}

instance : spectrum.{u}.Full := inferInstanceAs (opOpEquivalence FiniteStack.{u}).functor.Full

instance : spectrum.{u}.Faithful :=
  inferInstanceAs (opOpEquivalence FiniteStack.{u}).functor.Faithful

variable (Q : ObjectProperty FiniteStack) [Q.IsClosedUnderIsomorphisms]

/-- The conditions on a finite set that make it a variety: all finite sets are finite over the
field, flat and reduced, and `Q` stands for the last condition. -/
def conditions (i : Fin 5) : ObjectProperty FiniteStack.{u} := if i = 4 then Q else ⊤

instance (i : Fin 5) : (conditions Q i).IsClosedUnderIsomorphisms := by
  rw [conditions]
  split_ifs
  · infer_instance
  · exact ⟨fun _ _ => trivial⟩

/-- A finite set in the universe of the stacks, as a finite set in the universe of the sheaves. -/
def toSkeleton : FiniteStack.{u} ⥤ FintypeCat.Skeleton.{u} where
  obj X := FintypeCat.Skeleton.mk X.card
  map f := f

/-- A finite set in the universe of the sheaves, as one in the universe of the stacks. -/
def ofSkeleton : FintypeCat.Skeleton.{u} ⥤ FiniteStack.{u} where
  obj X := ⟨X.len⟩
  map f := f

/-- The finite sets in the two universes. -/
def toStacksMap : nerve FiniteStack.{u} ⟶ uliftFunctor.{u + 1}.obj (nerve FintypeCat.Skeleton.{u})
    where
  app _ := ↾fun σ => ULift.up ((toSkeleton.mapComposableArrows _).obj σ)

instance : IsIso toStacksMap.{u} :=
  ⟨{ app := fun _ => ↾fun σ => (ofSkeleton.mapComposableArrows _).obj σ.down }, rfl, rfl⟩

end ComplementaryLemmas.Spectral.FiniteSets
