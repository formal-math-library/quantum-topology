/-
The depths of the surfaces of a solution.
-/
import Canon.Lemmas.Checks.TorusPlumbing.Lagrangian
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian

/-!
# The depths of the surfaces of a solution

The depths of a surface of the Lagrangian and of its dual add up to the level, counted in halves.
The Lagrangian of a `(0.5)`-solution really has to lie deeper than that of a `(0)`-solution: the
plumbing of two trivial disc bundles over the torus is a `(0)`-solution for its boundary, and not
a `(0.5)`-solution, as it has no `(1)`-Lagrangian.

## Main results

* `Checks.SurfaceDepth.surfaceDepth_inl_add_inr`: the sum of the depths.
* `Checks.SurfaceDepth.isSolution_torusPlumbing_iff`: the plumbing is a solution of level `0` only.
-/

open Set TopManifold

namespace Checks.SurfaceDepth

/-- The depths of a surface of the Lagrangian and of its dual add up to the level, counted in
halves, and differ by at most one. -/
theorem surfaceDepth_inl_add_inr (m : ℕ) {ι : Type*} (i : ι) :
    surfaceDepth m (.inl i) + surfaceDepth m (.inr i) = m ∧
      surfaceDepth m (.inr i) ≤ surfaceDepth m (.inl i) ∧
        surfaceDepth m (.inl i) ≤ surfaceDepth m (.inr i) + 1 := by
  simp only [surfaceDepth, Sum.elim_inl, Sum.elim_inr]
  omega

/-- The plumbing of two trivial disc bundles over the torus is a `(0)`-solution for its boundary. -/
theorem isSolution_torusPlumbing : IsSolution 0 TorusPlumbing.boundaryMap := by
  obtain ⟨b, hl, hr⟩ := TorusPlumbing.exists_basis
  refine .of_surfaces (S := Sum.elim (fun _ => range TorusPlumbing.firstSlice)
    fun _ => range TorusPlumbing.secondSlice) TorusPlumbing.isH1Bordism b ?_ ?_
    ⟨fun _ => TorusPlumbing.meetOnceTransversely_slices, ?_⟩
  · rintro (s | s)
    exacts [TorusPlumbing.isFramedDerivedSurface_firstSlice,
      TorusPlumbing.isFramedDerivedSurface_secondSlice]
  · rintro (s | s) <;> rw [Subsingleton.elim s 0]
    exacts [hl, hr]
  · rintro (s | s) (t | t) h h' <;> simp [Subsingleton.elim s t] at h h'

/-- **A `(0)`-solution that is no `(0.5)`-solution.**  The plumbing of two trivial disc bundles over
the torus is a solution of level `0` for its boundary, and of no higher level. -/
theorem isSolution_torusPlumbing_iff {m : ℕ} :
    IsSolution m TorusPlumbing.boundaryMap ↔ m = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ isSolution_torusPlumbing⟩
  by_contra hm
  exact TorusPlumbing.not_hasLagrangianWithDuals (by omega) h.2

end Checks.SurfaceDepth
