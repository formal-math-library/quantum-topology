/-
Disjoint open tubular neighbourhoods of links in space: statement.
-/
import Canon.Knot.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Open tubular neighbourhoods of links in space

A link in `ℝ³` or in `S³` has pairwise disjoint open solid tori around its components, each with
its component as the core circle.
-/

open Set Metric Function
open scoped Manifold

namespace Knot

/-- Every link in `ℝ³`, and every link in `S³`, admits a family of pairwise disjoint open sets,
one for each component, such that the set of a component contains it and is homeomorphic to the
open solid torus `S¹ × D` (`D` the open unit disc of `ℂ`), the component corresponding exactly to
the core circle `S¹ × {0}`.

Catalogue: qt-thm-w-alias-exists-isopentubefamily -/
theorem exists_disjoint_open_tubularNeighbourhoods :
    (∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin 3)),
        (∀ i, IsOpen (U i)) ∧ (∀ i, range (L i) ⊆ U i) ∧ Pairwise (Disjoint on U) ∧
          ∀ i, ∃ h : U i ≃ₜ Circle × ball (0 : ℂ) 1,
            ∀ x : U i, (x : EuclideanSpace ℝ (Fin 3)) ∈ range (L i) ↔ ((h x).2 : ℂ) = 0) ∧
    (∀ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ U : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i, IsOpen (U i)) ∧ (∀ i, range (L i) ⊆ U i) ∧ Pairwise (Disjoint on U) ∧
          ∀ i, ∃ h : U i ≃ₜ Circle × ball (0 : ℂ) 1,
            ∀ x : U i, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (L i) ↔
              ((h x).2 : ℂ) = 0) :=
  sorry

end Knot
