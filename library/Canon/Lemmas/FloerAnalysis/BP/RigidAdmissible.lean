/-
Admissibility from rigidity at the two kinds of basepoints of a knot.
-/
import Canon.FloerAnalysis.Diagram

/-!
# Diagrams of a knot are admissible for algebraic reasons

In a diagram of a knot with several pairs of basepoints no periodic domain other than zero
vanishes at all of them, and the sum of the multiplicities at the points `z` vanishes on periodic
domains that vanish at the points `w`.  These two properties alone imply admissibility, and,
unlike being a diagram of the knot, they are easy to follow along moves.

## Main results

* `FloerAnalysis.BP.isAdmissibleDiagram_of_rigid`: the criterion on a surface.
* `FloerAnalysis.BP.isAdmissible_of_rigid`: the criterion for a pointed diagram.
-/

open Set

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {α β : Fin n → Circle → X}

/-- If no periodic domain but zero vanishes on `b` and on the points `z`, and the sum over `z`
vanishes on the periodic domains that vanish on `b`, the diagram is admissible for `b`: a domain
without negative coefficient vanishes at every point of `z`. -/
theorem isAdmissibleDiagram_of_rigid {S : Set X} {b : Set X} {k : ℕ} {z : Fin k → X}
    (hz : ∀ i, z i ∈ S \ (Manifold3.circleSet α ∪ Manifold3.circleSet β))
    (hrigid : ∀ φ : X → ℤ,
      Manifold3.IsPeriodicDomain S (Manifold3.circleSet α) (Manifold3.circleSet β) b φ →
      (∀ i, φ (z i) = 0) → ∀ y ∈ S \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y = 0)
    (hsum : ∀ φ : X → ℤ,
      Manifold3.IsPeriodicDomain S (Manifold3.circleSet α) (Manifold3.circleSet β) b φ →
      ∑ i, φ (z i) = 0) :
    Manifold3.IsAdmissibleDiagram S α β b := by
  intro φ hφ hpos
  refine hrigid φ hφ fun i => ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpos _ (hz j)).1 (hsum φ hφ) i
    (Finset.mem_univ i)

/-- The criterion for a pointed diagram with further points `z` off its circles. -/
theorem isAdmissible_of_rigid (D : PointedDiagram) {k : ℕ} {z : Fin k → D.Surface}
    (hz : ∀ i, z i ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
    (hrigid : ∀ φ : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) φ →
      (∀ i, φ (z i) = 0) →
      ∀ y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, φ y = 0)
    (hsum : ∀ φ : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) φ →
      ∑ i, φ (z i) = 0) :
    D.IsAdmissible :=
  isAdmissibleDiagram_of_rigid (fun i => ⟨trivial, hz i⟩)
    (fun φ hφ h0 y hy => hrigid φ hφ h0 y hy.2) hsum

end FloerAnalysis.BP
