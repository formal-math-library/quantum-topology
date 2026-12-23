/-
An outward collar of the boundary sphere of a ball: statement.
-/
import Canon.Manifold3.TwoSided
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Outward collars

A bicollared sphere that is the boundary of an embedded ball has a bicollar with positive half
outside the ball.
-/

open Set Metric Topology

namespace Export

/-- Let `N` be a Hausdorff space no point of which is a boundary point in dimension 3, let `Z` be a
two-sided (bicollared) subspace homeomorphic to the 2-sphere, and let `f` be an embedding of the
closed unit 3-ball in `N` that carries the unit sphere onto `Z`. Then some open embedding
`d : Z × (-1, 1) → N` is the inclusion on `Z × {0}` and takes no point with positive second
coordinate into the ball.

Catalogue: qt-thm-w-export-istwosided-exists-outer-collar
Convention: two-sided is `Manifold3.IsTwoSided`, a bicollar over `[-1, 1]` whose image is a neighbourhood; for a compact `Z` in a Hausdorff space without boundary points this is the same as an open bicollar over `(-1, 1)`. -/
theorem exists_outer_collar {N : Type*} [TopologicalSpace N] [T2Space N]
    (hN : TopManifold.boundary 3 N = ∅) {Z : Set N}
    (hZ : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hZ₂ : Manifold3.IsTwoSided Z) {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
    (hf : IsEmbedding f) (hfZ : f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = Z) :
    ∃ d : Z × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding d ∧
      (∀ z : Z, d (z, ⟨0, by simp⟩) = z) ∧
      ∀ q : Z × Ioo (-1 : ℝ) 1, 0 < (q.2 : ℝ) → d q ∉ range f :=
  sorry

end Export
