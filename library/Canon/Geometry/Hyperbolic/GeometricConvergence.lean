import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Geometry.Hyperbolic.RegularSimplex

noncomputable section

open scoped MatrixGroups ENNReal

namespace UpperHalfSpace

/-- The `ε`-thick part `(H³/Γ)_[ε,∞)`: the points `[p]` at which every `g ∈ Γ` other than `±1`
moves every lift `p` a distance `≥ ε`. Rendered only for `H³/Γ`, `Γ ≤ SL(2, ℂ)` (orientable,
dimension 3); the source's `M` is any complete hyperbolic manifold. For `Γ` free and
discontinuous modulo `±1` this says every non-trivial loop at `[p]` has length `≥ ε`; not proved
here.
See more: thurston-gt3m-notes, p. 118, prose.
Catalogue: qt-def-geometric-convergence-of-hyperbolic-manifolds. -/
def quotientThickPart (Γ : Subgroup SL(2, ℂ)) (ε : ℝ) : Set (Quot (OrbitRel Γ)) :=
  {x | ∀ p : UpperHalfSpace, Quot.mk (OrbitRel Γ) p = x → ∀ g ∈ Γ, g ≠ 1 → g ≠ -1 →
    ε ≤ hyperbolicDist p (g • p)}

end UpperHalfSpace
