/-
Periodic domains from the components of the complement of the lower circles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The components of the lower side as periodic domains

A component of the surface without the lower circles, taken once, has whole lower circles as its
boundary, and it holds exactly one basepoint.  So the basepoints can be given any multiplicities
by periodic domains.

## Main results

* `FloerAnalysis.PointedDiagram.exists_isPeriodicDomain_apply_w`: prescribed values at the
  basepoints.
-/

open Set Manifold3

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram)

/-- A basepoint lies in the component of another one without the lower circles only if the two
are the same. -/
theorem w_mem_lowerComponent_iff (m j : Fin D.k) :
    D.w j ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w m) ↔ j = m := by
  have hm : D.w m ∉ ⋃ i, range (D.lower i) := fun h => D.w_notMem m (Or.inl h)
  refine ⟨fun hj => (D.lower_component _ hm).unique hj (mem_connectedComponentIn hm), ?_⟩
  rintro rfl
  exact mem_connectedComponentIn hm

/-- There are periodic domains with any prescribed values at the basepoints. -/
theorem exists_isPeriodicDomain_apply_w (c : Fin D.k → ℤ) :
    ∃ g : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ g ∧
      ∀ m, g (D.w m) = c m := by
  classical
  refine ⟨fun p => ∑ m, c m *
    (connectedComponentIn (circleSet D.lower)ᶜ (D.w m)).indicator (fun _ => 1) p,
    isPeriodicDomain_of_forall_lower_component (fun x _ y hy => ?_)
      (fun y hy => absurd hy (notMem_empty y)), fun j => ?_⟩
  · exact Finset.sum_congr rfl fun m _ =>
      congrArg (c m * ·) (indicator_connectedComponentIn_eq (by rwa [compl_eq_univ_sdiff]))
  · simp [indicator_apply, D.w_mem_lowerComponent_iff]

end FloerAnalysis.PointedDiagram
