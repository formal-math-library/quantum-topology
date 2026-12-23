/-
The points `X` of a grid diagram filter the hat complex of its pointed diagram.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible

/-!
# Periodic domains and the second basepoints of a grid diagram

A periodic domain of the torus grid is the sum of a function of the column and a function of the
row, so its sums over the squares with an `O` and over those with an `X` are equal: each row and
each column has one square of either kind.  So the centres of the squares with an `X` filter the
hat complex.

## Main results

* `FloerAnalysis.Grid.sum_X_eq_sum_O_of_isPeriodicDomain`: the two sums are equal.
* `FloerAnalysis.Grid.vanishesOnPeriodic_torusDiagram`: the filtration condition.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer

variable {n : ℕ}

/-- A periodic domain has equal sums at the centres of the squares with an `X` and of those with
an `O`. -/
theorem sum_X_eq_sum_O_of_isPeriodicDomain (G : _root_.Grid.Diagram n) (hn : n ≠ 0)
    {φ : AngleTorus → ℤ} {b : Set AngleTorus}
    (h : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (horizontal n))
      (Manifold3.circleSet (vertical n)) b φ) :
    ∑ i, φ (squareCentre n i (G.X i)) = ∑ i, φ (squareCentre n i (G.O i)) := by
  obtain ⟨f, g, hfg⟩ := exists_add_of_isPeriodicDomain hn h
  simp only [hfg, Finset.sum_add_distrib, Equiv.sum_comp]

/-- The centres of the squares with an `X` filter the hat complex of the diagram. -/
theorem vanishesOnPeriodic_torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    (torusDiagram G hn).VanishesOnPeriodic
      (Finset.univ.map ⟨fun i : Fin n => squareCentre n i (G.X i),
        fun _ _ h => (squareCentre_inj h).1⟩) := by
  intro P hP
  refine (Finset.sum_map _ _ _).trans ((sum_X_eq_sum_O_of_isPeriodicDomain G hn hP).trans ?_)
  exact Finset.sum_eq_zero fun i _ => hP.2.1 _ ⟨i, rfl⟩

end FloerAnalysis.Grid
