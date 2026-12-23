/-
Existence of the Khovanov functor to the Burnside category and of its spatial refinements.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Burnside.ChainLength
import Canon.Burnside.SpatialRefinement
import Canon.Diagram.Basic

/-!
# Existence of the Khovanov functor and of its spatial refinements

The statement of Example 4.21 and Proposition 5.22 (1) of Lawson, Lipshitz and Sarkar.  An
oriented link diagram has a Khovanov functor on its cube of resolutions with values in the
Burnside category, in every quantum grading and without restriction of the grading.  A lax
functor with values in the Burnside category that is strictly unitary and whose domain is a small
category with bounded chains of morphisms other than identities has spatial refinements of every
large enough dimension; the Khovanov functors are of this kind.
-/

universe u

open CategoryTheory

namespace KhovanovB

/-- Let `(D, o)` be an oriented link diagram with `n` crossings.  For every integer `j` the
diagram has a Khovanov functor in quantum grading `j`, defined on the cube `2^n` with values in
the Burnside category, and it has one for all Khovanov generators.  Let `C` be a small category
in which no sequence of composable morphisms other than identities is longer than `m`; then every
lax functor on `C` with values in the Burnside category that is strictly unitary has a spatial
refinement of dimension `k`, whenever `k ≥ m`.  So the Khovanov functors of `(D, o)` have spatial
refinements of every dimension `k ≥ n`.

Catalogue: qt-prop-existence-of-the-khovanov-functor-and-refinement
First proved or stated (we believe): Hu, Kriz, Kriz (2012), Field theories, stable homotopy theory and Khovanov homology [functor to the Burnside category]; Lawson, Lipshitz, Sarkar (2015), Khovanov homotopy type, Burnside category, and products [spatial refinements]. -/
theorem exists_burnsideFunctor_and_spatialRefinement (D : Diagram.PD) (o : D.Orientation) :
    (∀ j : ℤ, ∃ F, IsBurnsideFunctor D o {j} F) ∧
      (∃ F, IsBurnsideFunctor D o Set.univ F) ∧
      (∀ (C : Type u) [SmallCategory C] (m : ℕ), Burnside.ChainLengthLE C m →
        ∀ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) Burnside.FiniteSet.{u}) (k : ℕ),
          m ≤ k → Nonempty (Burnside.SpatialRefinement F k)) ∧
      (∀ (j : ℤ) (F : StrictlyUnitaryLaxFunctor
          (LocallyDiscrete (Burnside.Cube D.numCrossings)) Burnside.FiniteSet.{0}),
        IsBurnsideFunctor D o {j} F → ∀ k : ℕ, D.numCrossings ≤ k →
          Nonempty (Burnside.SpatialRefinement F k)) ∧
      ∀ F : StrictlyUnitaryLaxFunctor
          (LocallyDiscrete (Burnside.Cube D.numCrossings)) Burnside.FiniteSet.{0},
        IsBurnsideFunctor D o Set.univ F → ∀ k : ℕ, D.numCrossings ≤ k →
          Nonempty (Burnside.SpatialRefinement F k) :=
  sorry

end KhovanovB
