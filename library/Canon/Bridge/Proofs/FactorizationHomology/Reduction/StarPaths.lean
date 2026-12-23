/-
Paths in star-shaped sets.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Paths in star-shaped sets

* `FactorizationHomology.Bridge.homotopic_image_of_starConvex`: images of paths in a star-shaped
  set with the same ends are homotopic.
-/

open scoped unitInterval

namespace FactorizationHomology.Bridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E} {x₀ : E}

/-- Images of paths in a star-shaped set with the same ends are homotopic. -/
theorem homotopic_image_of_starConvex {Z : Type*} [TopologicalSpace Z] (hs : StarConvex ℝ x₀ s)
    {f : s → Z} (hf : Continuous f) {a b : s} (p q : Path a b) {x y : Z} {P Q : Path x y}
    (hP : ∀ t, P t = f (p t)) (hQ : ∀ t, Q t = f (q t)) : P.Homotopic Q := by
  have := hs.contractibleSpace ⟨a, a.2⟩
  obtain rfl : x = f a := by rw [← P.source, hP, p.source]
  obtain rfl : y = f b := by rw [← P.target, hP, p.target]
  rw [show P = p.map hf from Path.ext (funext hP), show Q = q.map hf from Path.ext (funext hQ)]
  exact (SimplyConnectedSpace.paths_homotopic p q).map ⟨f, hf⟩

end FactorizationHomology.Bridge
