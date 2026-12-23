/-
The sides of the boundary of a curve at a puncture at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin
import Canon.Lemmas.Supplements.BorderedFloer.EndRay

/-!
# The profile next to a puncture at east infinity

The boundary of a simple curve next to a puncture with the chord `c` lies on two rays at the
puncture: on that of the beginning of `c` below the height of the puncture, on that of the end
above it.  An end profile there has the sides of these two ends.

## Main results

* `BorderedFloer.Strips.IsCurveData.eventually_endSign`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sides next to a puncture.**  Below its height the boundary is on the side of the beginning
of the chord, above it on that of the end. -/
theorem IsCurveData.eventually_endSign (h : IsCurveData H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) {τ : ℝ}
    (hτ : v q = 1 + τ * Complex.I) {f : ℂ → ℝ} (hf : IsEndProfile H f)
    (hfull : ∀ᶠ w in 𝓝[closedStrip] v q, {p | p ∉ Pm ∪ Pp ∧ v p = w}.ncard = H.genus) :
    ∀ᶠ p in 𝓝 q, p ∈ (𝓡∂ 2).boundary X → p ≠ q → (v p).im ≠ τ ∧
      f (H.endChart (u p)) = endSign Z (if τ < (v p).im then c.2 else c.1) :=
  (Supplements.EndRay.eventually_ray h hV hJ hq hc hτ hfull).mono fun p hp hb hne =>
    let ⟨h1, _, r, hr, h2⟩ := hp hb hne
    ⟨h1, by rw [h2, hf.ray _ _ hr]⟩

end BorderedFloer.Strips
