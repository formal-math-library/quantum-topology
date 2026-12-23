import Canon.CobordismLurie.OneMorphism
import Canon.Lemmas.CobordismLurie.AdjointCells.MonoidExample
import Canon.Lemmas.CobordismLurie.OneMorphism.SourceTarget
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Tests of the 1-morphisms of an n-uple simplicial space

For two directions they are the points of the level `(1, 0)`, for the double nerve of a preordered
monoid its elements, all from the one object to itself, on a constant space its points, and along
`0 < 1` the pairs `x ≤ y`, with source `x` and target `y`.
-/

namespace CobordismLurie.OneMorphism

namespace Tests

universe u

open CategoryTheory Simplicial Opposite HigherCat

/-- For two directions they are the points of the level `(1, 0)`. -/
theorem eq_level (X : NUpleSimplicialSpace.{u} 2) :
    OneMorphism X = (X.obj (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌ := by
  refine congrArg (fun k => (X.obj (op k)) _⦋0⦌) ?_
  funext i
  fin_cases i <;> rfl

/-- For three directions they are the points of the level `(1, 0, 0)`. -/
theorem eq_level_three (X : NUpleSimplicialSpace.{u} 3) :
    OneMorphism X = (X.obj (op ![⦋1⦌, ⦋0⦌, ⦋0⦌])) _⦋0⦌ := by
  refine congrArg (fun k => (X.obj (op k)) _⦋0⦌) ?_
  funext i
  fin_cases i <;> rfl

/-- For the double nerve of a preordered monoid they are its elements. -/
theorem nonempty_equiv_monoid (M : Type u) [Monoid M] [Preorder M] :
    Nonempty (OneMorphism (MonoidExample.space M) ≃ M) :=
  ⟨MonoidExample.valEquiv⟩

/-- The 2-category of natural numbers under addition has more than one 1-morphism, although
it has one object. -/
theorem nontrivial_nat :
    Nontrivial (OneMorphism (MonoidExample.space (Multiplicative ℕ))) :=
  MonoidExample.valEquiv.nontrivial

/-- On a constant space they are the points, in every positive number of directions. -/
theorem nonempty_equiv_const (N : ℕ) (K : SSet.{u}) :
    Nonempty (OneMorphism (NUpleSimplicialSpace.const (N + 1) K) ≃ K _⦋0⦌) :=
  ⟨Equiv.refl _⟩

/-- Along the order `0 < 1` they are the pairs `x ≤ y`, with source `x` and target `y`, the source
being the face `1` and the target the face `0` of the first direction. -/
theorem orderTwo_pairs :
    (∀ f : OneMorphism orderTwo,
      orderTwoVertex ((((orderTwo.cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) ≤
        orderTwoVertex ((((orderTwo.cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f)) ∧
      ∀ x y : Fin 2, x ≤ y → ∃! f : OneMorphism orderTwo,
        orderTwoVertex ((((orderTwo.cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = x ∧
          orderTwoVertex ((((orderTwo.cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f) = y :=
  ⟨orderTwo_source_le_target, fun _ _ h => existsUnique_orderTwo_oneMorphism h⟩

/-- In the double nerve of a preordered monoid every one runs from the one object to itself. -/
theorem monoid_ends (M : Type u) [Monoid M] [Preorder M]
    (f : OneMorphism (MonoidExample.space M)) :
    Subsingleton ((((MonoidExample.space M).cells 1 _⦋0⦌) _⦋0⦌) _⦋0⦌) ∧
      ((((MonoidExample.space M).cells 1).δ (1 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
        ((((MonoidExample.space M).cells 1).δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌) f :=
  ⟨MonoidExample.subsingleton_object M, MonoidExample.source_eq_target M f⟩

end Tests

end CobordismLurie.OneMorphism
