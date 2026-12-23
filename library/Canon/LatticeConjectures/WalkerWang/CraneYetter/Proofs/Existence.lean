/-
Oriented triangulations with oriented prisms exist on closed oriented manifolds.
-/
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.Orientation

/-!
# Oriented prisms over closed oriented manifolds

A closed oriented manifold of class `C¹` has a triangulation of class `C¹`, the triangulation an
orientation, and the prism over it is an oriented cylinder.

## Main results

* `LatticeConjectures.exists_oriented_triangulation_prism`
-/

open scoped Manifold

namespace LatticeConjectures

universe u

/-- A closed oriented manifold of class `C¹` has a triangulation of class `C¹` with an
orientation, over which the prism has an orientation. -/
theorem exists_oriented_triangulation_prism {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
    [IsManifold (𝓡 (n + 1)) 1 Y] (o : Manifold.Orientation (𝓡 (n + 1)) Y) :
    ∃ (τ : TriangulationB Y) (oτ : τ.Orientation (n + 1)),
      τ.IsOfClass (𝓡 (n + 1)) 1 ∧ Nonempty (τ.prism.Orientation oτ) := by
  obtain ⟨τ, hτ⟩ := exists_isOfClass_one (I := 𝓡 (n + 1)) (M := Y)
  obtain ⟨oτ⟩ := nonempty_orientation_of_isOfClass hτ o
  exact ⟨τ, oτ, hτ, nonempty_prism_orientation_of_isOfClass hτ oτ⟩

end LatticeConjectures
