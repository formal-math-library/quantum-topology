/-
Smooth concordance of ordered links.
-/
import Canon.Knot.Basic

/-!
# Concordance of ordered links

Two links with the same number of components are concordant when they cobound disjoint smoothly
embedded annuli in `M × [0, 1]`, the `i`-th annulus joining the `i`-th components.  The
description by periodic maps is the one used for knots.

## Main definition

* `Knot.Link.Concordant L L'`: smooth concordance of ordered oriented links.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Two links `L`, `L'` with `n` components in a manifold `M` are (smoothly) *concordant* as
ordered oriented links: for every `i` there is a smoothly embedded annulus in `M × [0, 1]` from
the `i`-th component of `L` at height `0` to the `i`-th component of `L'` at height `1`, with
their parametrizations, its interior at heights strictly between, and these annuli are pairwise
disjoint.  The `i`-th annulus is a map `F i` of the plane, of period `2π` in the first variable,
continued below height `0` and above height `1` by the products over the two components.

See more: meilhan-linking-number-milnor p.7
Convention: the annuli are smooth and run in the direction of both components, so that their boundaries are `L'_i` above and `-L_i` below; they are products near both ends, the collared form of a proper embedding; the ambient manifold is arbitrary, the source's being the 3-sphere. -/
def Concordant (L L' : Link I M n) : Prop :=
  ∃ F : Fin n → ℝ × ℝ → M × ℝ,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (F i)) ∧
    (∀ i t u, F i (t + 2 * Real.pi, u) = F i (t, u)) ∧
    (∀ i, ∃ ε > 0, ∀ t u, u < ε → F i (t, u) = (L i t, u)) ∧
    (∀ i, ∃ ε > 0, ∀ t u, 1 - ε < u → F i (t, u) = (L' i t, u)) ∧
    (∀ i t u, 0 < u → u < 1 → 0 < (F i (t, u)).2 ∧ (F i (t, u)).2 < 1) ∧
    (∀ i j s t u v, F i (s, u) = F j (t, v) →
      i = j ∧ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
    ∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (F i) p)

end Knot.Link
