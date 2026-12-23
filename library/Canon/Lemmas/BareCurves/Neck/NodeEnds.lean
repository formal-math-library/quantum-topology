/-
The ends of a curve at a node.
-/
import Canon.Lemmas.BareCurves.Neck.FlatTransport

/-!
# The ends of a curve at a node

Near a node a curve consists of one or two discs or half discs, and the nearby curves are hyperbolas
in coordinates.  On each of these ends there is a transport of tangent vectors with a simple
formula.

## Main definition

* `BareCurves.IsNodeEnd`: an end of a curve at a node.

## Main results

* `BareCurves.IsNodeEnd.mem_range_curveDeriv_iff`: the tangent planes.
* `BareCurves.IsNodeEnd.exists_transport`: the transport.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {y : ℝ → S → X} {ρ : ℝ} {D : Set ℂ} {α : ℂ → S} {l : (Fin 3 → ℂ) →L[ℂ] ℂ} {b b' : Fin 3 → ℂ}

/-- **An end at a node.**  The points `α a` with `a` in `D` are an open part of the surface, and
there the curves `y r` have the coordinates `a • b + (r / a) • b'`. -/
structure IsNodeEnd (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)) (y : ℝ → S → X) (ρ : ℝ) (D : Set ℂ)
    (α : ℂ → S) (l : (Fin 3 → ℂ) →L[ℂ] ℂ) (b b' : Fin 3 → ℂ) : Prop where
  isOpen_image : IsOpen (α '' D)
  apply_fst : l b = 1
  apply_snd : l b' = 0
  chart_eq : ∀ r ∈ ball (0 : ℝ) (ρ ^ 2), ∀ a ∈ D, |r| ≤ ρ * ‖a‖ →
    (r, y r (α a)) ∈ U ∧ φ r (y r (α a)) = a • b + (r / a : ℂ) • b'

variable (hE : IsNodeEnd φ U y ρ D α l b b') (hρ : 0 < ρ)
include hE hρ

omit [TopologicalSpace X] [ChartedSpace E X] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The coordinates of the curve with the node. -/
theorem IsNodeEnd.chart_zero {a : ℂ} (ha : a ∈ D) : (0, y 0 (α a)) ∈ U ∧ φ 0 (y 0 (α a)) = a • b ∧
    l (φ 0 (y 0 (α a))) = a := by
  obtain ⟨h1, h2⟩ := hE.chart_eq 0 (mem_ball_self (pow_pos hρ 2)) a ha (by
    rw [abs_zero]
    exact mul_nonneg hρ.le (norm_nonneg a))
  rw [Complex.ofReal_zero, zero_div, zero_smul, add_zero] at h2
  exact ⟨h1, h2, by rw [h2, map_smul, hE.apply_fst, smul_eq_mul, mul_one]⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (h : IsFlatChart J₀ i φ U) (hu : IsBorderedCurve (J₀ 0) i (y 0))
include h hu

/-- The tangent planes of the curve at the node. -/
theorem IsNodeEnd.mem_range_curveDeriv_iff {a : ℂ} (ha : a ∈ D) {v : E} :
    v ∈ range (curveDeriv (E := E) (y 0) (α a)) ↔
      ∃ c : ℂ, chartVector (φ 0) (y 0 (α a)) v = c • b := by
  refine h.mem_range_curveDeriv_iff hu (hE.chart_zero hρ ha).1 (l := l) (Γ := fun a => a • b)
    (by simpa using (hasDerivAt_id (l (φ 0 (y 0 (α a))))).smul_const b) ?_
  filter_upwards [hE.isOpen_image.mem_nhds ⟨a, ha, rfl⟩]
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨-, h1, h2⟩ := hE.chart_zero hρ hc
  rw [h2, h1]

/-- **Transport along an end.** -/
theorem IsNodeEnd.exists_transport (hs : ∀ a ∈ D, a ≠ 0 → ∀ᶠ q in 𝓝 (0, α a),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => y q.1 q.2) q)
    {m m' : (Fin 3 → ℂ) →L[ℂ] ℂ} (hm : m b = -1) (hm' : m' b = 0)
    (hr : ∀ a ∈ D, α a ∈ (𝓡∂ 2).boundary S → a.im = 0 ∧ (∀ k, (b k).im = 0 ∧ (b' k).im = 0) ∧
      ∀ z, (∀ k, (z k).im = 0) → (m z).im = 0 ∧ (m' z).im = 0) :
    ∃ Θ Θ' : ℝ → S → E →L[ℝ] E, IsTransport (fun e => J₀ (e ^ 2)) i 0 (fun e => y (e ^ 2))
        (α '' (D \ {0})) Θ Θ' ∧
      ∀ e ∈ ball 0 ρ, ∀ a ∈ D, a ≠ 0 → e ^ 2 ≤ ρ * ‖a‖ → ∀ v,
        let z := chartVector (φ 0) (y 0 (α a)) v
        chartVector (φ (e ^ 2)) (y (e ^ 2) (α a)) (Θ e (α a) v) =
          z + ((e / a) ^ 2 * m z + e / a * m' z) • b' := by
  let A (s : ℂ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    .id ℂ (Fin 3 → ℂ) + (s ^ 2 • m.smulRight b' + s • m'.smulRight b')
  have hA (s : ℂ) (z : Fin 3 → ℂ) : A s z = z + (s ^ 2 * m z + s * m' z) • b' := by
    rw [add_smul, mul_smul, mul_smul]
    rfl
  have hΘ (e : ℝ) (q : S) : ∃ T : E →L[ℝ] E, (e ^ 2, y (e ^ 2) q) ∈ U → ∀ v,
      chartVector (φ (e ^ 2)) (y (e ^ 2) q) (T v) =
        A (e / l (φ 0 (y 0 q))) (chartVector (φ 0) (y 0 q) v) :=
    ⟨(chartVector (φ (e ^ 2)) (y (e ^ 2) q)).inverse.comp
      (((A (e / l (φ 0 (y 0 q)))).restrictScalars ℝ).comp (chartVector (φ 0) (y 0 q))), fun hq v =>
        (h.isInvertible_chartVector hu.finrank_eq hq).self_apply_inverse _⟩
  choose Θ hΘ using hΘ
  have h0 : (0 : ℝ) ^ 2 = 0 := zero_pow two_ne_zero
  have hσ (p : S) : Tendsto (fun q : ℝ × S => (q.1 ^ 2, q.2)) (𝓝 (0, p)) (𝓝 (0, p)) := by
    have h1 := ((continuous_pow 2).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := S))
    simpa only [Function.comp_apply, h0] using h1.tendsto (0, p)
  have hκ {a : ℂ} (ha : a ∈ D) : ContinuousAt (fun q => l (φ 0 (y 0 q))) (α a) :=
    l.continuous.continuousAt.comp ((h.contMDiffAt (hE.chart_zero hρ ha).1).continuousAt.comp
      (hu.contMDiff _).continuousAt)
  have hD : ∀ p ∈ α '' (D \ {0}), ∀ᶠ q in 𝓝 p, ∃ a ∈ D, a ≠ 0 ∧ α a = q := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 := (hκ ha.1).eventually_ne (y := 0) (by
      rw [(hE.chart_zero hρ ha.1).2.2]
      exact ha.2)
    filter_upwards [hE.isOpen_image.mem_nhds ⟨a, ha.1, rfl⟩, h1]
    rintro _ ⟨c, hc, rfl⟩ hc0
    rw [(hE.chart_zero hρ hc).2.2] at hc0
    exact ⟨c, hc, hc0, rfl⟩
  refine ⟨Θ, fun e p => (Θ e p).inverse, (h.comp_time (σ := fun e => e ^ 2)
    (contDiff_id.pow 2)).isTransport_of_end (y := fun e => y (e ^ 2)) (l := l) (b := b) (b' := b')
      (A := A) ?_ ?_ ?_ hE.apply_fst hE.apply_snd ?_ ?_ ?_ ?_ ?_ ?_, fun e he a ha ha0 hea v => ?_⟩
  · simpa only [h0] using hu
  · rintro _ ⟨a, ha, rfl⟩
    simpa only [mem_ofPred_eq, h0] using (hE.chart_zero hρ ha.1).1
  · rintro _ ⟨a, ha, rfl⟩
    filter_upwards [(hσ _).eventually (hs a ha.1 ha.2)] with q hq
    exact ContMDiffAt.comp (g := fun q : ℝ × S => y q.1 q.2)
      (f := fun q : ℝ × S => (q.1 ^ 2, q.2)) q hq
        (((contDiff_id.pow 2).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  · simp only [h0]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨by rw [(hE.chart_zero hρ ha.1).2.2]; exact ha.2, ?_⟩
    have h1 : ∀ᶠ r : ℝ × S in 𝓝 (0, α a), r.1 ^ 2 < ρ * ‖l (φ 0 (y 0 r.2))‖ := by
      have h2 : ContinuousAt (fun r : ℝ × S => ‖l (φ 0 (y 0 r.2))‖) (0, α a) :=
        (hκ ha.1).norm.comp_of_eq continuousAt_snd rfl
      refine (continuousAt_fst.pow 2).eventually_lt (continuousAt_const.mul h2) ?_
      change (0 : ℝ) ^ 2 < ρ * ‖l (φ 0 (y 0 (α a)))‖
      rw [h0, (hE.chart_zero hρ ha.1).2.2]
      exact mul_pos hρ (norm_pos_iff.2 ha.2)
    have h2 : ∀ᶠ r : ℝ × S in 𝓝 (0, α a), r.1 ^ 2 ∈ ball (0 : ℝ) (ρ ^ 2) := by
      refine (continuousAt_fst.pow 2).eventually (isOpen_ball.mem_nhds ?_)
      change (0 : ℝ) ^ 2 ∈ ball 0 (ρ ^ 2)
      rw [h0]
      exact mem_ball_self (pow_pos hρ 2)
    filter_upwards [h1, h2, continuousAt_snd.eventually (hD _ ⟨a, ha, rfl⟩)]
    rintro ⟨e, _⟩ h3 h4 ⟨c, hc, hc0, rfl⟩
    rw [(hE.chart_zero hρ hc).2.2] at h3 ⊢
    simpa using (hE.chart_eq (e ^ 2) h4 c hc (by rw [abs_of_nonneg (sq_nonneg e)]; exact h3.le)).2
  · refine ContDiff.restrict_scalars ℝ (𝕜' := ℂ) ?_
    fun_prop
  · ext z
    simp [hA]
  · intro s
    rw [hA, hm, hm']
    module
  · simp only [h0]
    rintro p hp
    filter_upwards [hD p hp]
    rintro _ ⟨a, ha, ha0, rfl⟩ hq
    obtain ⟨h1, h2, h3⟩ := hr a ha hq
    rw [(hE.chart_zero hρ ha).2.2]
    refine ⟨h1, h2, fun s hs z hz k => ?_⟩
    rw [hA, Pi.add_apply, Complex.add_im, hz, zero_add, Pi.smul_apply, smul_eq_mul]
    simp [Complex.mul_im, sq, hs, h3 z hz, h2 k]
  · simp only [h0]
    exact fun p hp => .of_forall fun q v hq => hΘ q.1 q.2 hq v
  · have h1 := hΘ e (α a) (hE.chart_eq (e ^ 2) ?_ a ha ?_).1 v
    · rw [(hE.chart_zero hρ ha).2.2, hA] at h1
      exact h1
    · rw [mem_ball_zero_iff] at he ⊢
      rw [norm_pow]
      exact pow_lt_pow_left₀ he (norm_nonneg e) two_ne_zero
    · rwa [abs_of_nonneg (sq_nonneg e)]

end BareCurves

end
