/-
Lines in holomorphic curves over the plane.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lines in curves over the plane

If a holomorphic curve over the plane contains the points `(ζ, p)` at least `l` times for all
parameters `ζ` in an open set, then it does so for all parameters.

## Main results

* `FloerAnalysis.eventually_le_analyticOrderAt_or`: the orders of a function along a line.
* `FloerAnalysis.le_of_eventually_le`: the multiplicity of a line.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace FloerAnalysis

/-- The derivatives of a holomorphic function along the second variable are holomorphic. -/
theorem analyticAt_iteratedDeriv_snd {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => iteratedDeriv n (fun z => f (x.1, z)) x.2) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
      ih.fderiv).congr ?_
    filter_upwards [ih.eventually_analyticAt] with y hy
    have h1 : HasDerivAt (fun z => (y.1, z)) (0, 1) y.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    rw [iteratedDeriv_succ]
    exact (hy.differentiableAt.hasFDerivAt.comp_hasDerivAt y.2 h1).deriv.symm

/-- At the points of a line near a given one a function has orders at least `l` in the second
variable, or it has smaller orders at almost all of them. -/
theorem eventually_le_analyticOrderAt_or {f : ℂ × ℂ → ℂ} {σ w : ℂ} (hf : AnalyticAt ℂ f (σ, w))
    (l : ℕ) : (∀ᶠ s in 𝓝 σ, l ≤ analyticOrderAt (fun z => f (s, z)) w) ∨
      ∀ᶠ s in 𝓝[≠] σ, analyticOrderAt (fun z => f (s, z)) w < l := by
  have h1 : ∀ᶠ s in 𝓝 σ, (l ≤ analyticOrderAt (fun z => f (s, z)) w ↔
      ∀ i < l, iteratedDeriv i (fun z => f (s, z)) w = 0) := by
    filter_upwards [((Continuous.prodMk_left w).tendsto σ).eventually hf.eventually_analyticAt]
      with s hs using natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hs.along_snd
  by_cases h2 : ∀ i < l, ∀ᶠ s in 𝓝 σ, iteratedDeriv i (fun z => f (s, z)) w = 0
  · refine .inl ?_
    filter_upwards [h1, (eventually_all_finite (finite_lt_nat l)).2 h2] with s h3 h4 using h3.2 h4
  · simp only [not_forall] at h2
    obtain ⟨i, hi, h2⟩ := h2
    refine .inr ?_
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, ((analyticAt_iteratedDeriv_snd hf
      i).along_fst.eventually_eq_zero_or_eventually_ne_zero).resolve_left h2] with s h3 h4
    exact not_le.1 fun h5 => h4 (h3.1 h5 i hi)

/-- **The multiplicity of a line** in a curve over the plane is at least `l` at all parameters, if
it is near one of them. -/
theorem le_of_eventually_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {N : ℂ → S → ℕ∞}
    {p : S} (h : ∀ ζ, IsSheetCurveAt N (ζ, p)) {l : ℕ} {ζ₀ : ℂ}
    (h0 : ∀ᶠ ζ in 𝓝 ζ₀, l ≤ N ζ p) (ζ : ℂ) : l ≤ N ζ p := by
  have h1 (x : ℂ) : (∀ᶠ ζ in 𝓝 x, l ≤ N ζ p) ∨ ∀ᶠ ζ in 𝓝[≠] x, N ζ p < l := by
    obtain ⟨κ, -, hp, f, hf, -, hN⟩ := h x
    have h2 := ((Continuous.prodMk_left (κ p)).tendsto x).eventually hN
    simp only [κ.left_inv hp] at h2
    refine (eventually_le_analyticOrderAt_or hf l).imp (fun h3 => ?_) fun h3 => ?_
    · filter_upwards [h2, h3] with s h4 h5 using h4 ▸ h5
    · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, h3] with s h4 h5 using h4 ▸ h5
  refine Eventually.self_of_nhds (p := fun s => l ≤ N s p) (PreconnectedSpace.induction₂'
    (fun x y => (∀ᶠ s in 𝓝 x, l ≤ N s p) → ∀ᶠ s in 𝓝 y, l ≤ N s p) (fun x => ?_)
      ⟨fun _ _ _ h1 h2 h3 => h2 (h1 h3)⟩ ζ₀ ζ h0)
  obtain h2 | h2 := h1 x
  · exact h2.eventually_nhds.mono fun y hy => ⟨fun _ => hy, fun _ => h2⟩
  · have hx : ¬ ∀ᶠ s in 𝓝 x, l ≤ N s p := fun h3 =>
      (h2.and (h3.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ hs => hs.1.not_ge hs.2
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with y hy
    refine ⟨fun h3 => (hx h3).elim, fun h3 => ?_⟩
    obtain rfl | hyx := eq_or_ne y x
    exacts [h3, ((hy hyx).not_ge h3.self_of_nhds).elim]

end FloerAnalysis
