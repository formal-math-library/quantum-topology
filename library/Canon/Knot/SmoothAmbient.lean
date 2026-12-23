/-
Smooth ambient isotopy of maps into a manifold.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth ambient isotopy

`Knot.SmoothAmbientIsotopic I f g` says that the map `g : X → M` is obtained from `f : X → M` by
moving the whole manifold `M`: `M` is a Hausdorff smooth manifold and there is a family of
diffeomorphisms `ψ t` of `M`, depending smoothly on the real parameter `t`, which starts at the
identity and satisfies `ψ 1 ∘ f = g`.

For parametrized knots `X` is the circle and `M` is Euclidean `3`-space with its standard model;
the definition is stated for maps from any type into any Hausdorff smooth manifold.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {X : Type*}

/-- Two maps `f g : X → M` into a Hausdorff smooth manifold `M` (in the source: two parametrized
knots, maps from the circle to `ℝ³`) are *smoothly ambient isotopic* if there are diffeomorphisms
`ψ t : M → M`, one for each real `t`, such that `(t, x) ↦ ψ t x` is smooth, `ψ 0` is the identity
and `ψ 1 ∘ f = g`.

See more: cdm-vassiliev-book p.20
Convention: the parameter of the family runs over the whole real line, not only over the segment from 0 to 1; `f` and `g` are any maps into any Hausdorff smooth manifold, the source's case being knots in `ℝ³`; in a charted space that is not such a manifold no two maps are related. -/
def SmoothAmbientIsotopic (f g : X → M) : Prop :=
  IsManifold I ∞ M ∧ T2Space M ∧
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 ∘ f = g

end Knot
