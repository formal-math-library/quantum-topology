/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcSquare
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcRim

/-!
# The disc spanned next to the knot of an arc

A disc of two halves: the part of a given disc `D` above a path round three sides of a rectangle,
and a homotopy `K` of this path to a path next to the core of a tube, constant at the two ends.
Cut off just inside, its rim lies in the tube, and it has tube coordinates which are positive
real over the middle of the lower side and stay away from a given interval of angles elsewhere.

## Main definition and statements

* `Skein.rimPath`: the path round three sides of the rectangle.
* `Skein.exists_rim_of_homotopy`: the disc and the tube coordinates of its rim.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function Canon.Smoothing

noncomputable section

namespace Skein

/-- The path in the square from `(1 - δ, 1)` down to height `d`, along it to `t = δ`, and up to
`(δ, 1)`, constant outside `[0, 1]`. -/
def rimPath (δ d s : ℝ) : ℝ × ℝ :=
  (max δ (min (1 - δ) (1 / 2 - (s - 1 / 2) * ((3 / 2) * (1 - 2 * δ)))),
    min 1 (max d (1 - 6 * (1 - d) * min s (1 - s))))

/-- The path is continuous. -/
theorem continuous_rimPath (δ d : ℝ) : Continuous (rimPath δ d) := by
  unfold rimPath
  fun_prop

/-- The three sides. -/
theorem rimPath_spec {δ d : ℝ} (hδ : δ < 1 / 2) (hd : d < 1) (s : ℝ) :
    (rimPath δ d s).1 ∈ Icc δ (1 - δ) ∧ (rimPath δ d s).2 ∈ Icc d 1 ∧
      (s ≤ 1 / 6 → (rimPath δ d s).1 = 1 - δ) ∧ (5 / 6 ≤ s → (rimPath δ d s).1 = δ) ∧
      (s ∈ Icc (1 / 6 : ℝ) (5 / 6) → (rimPath δ d s).2 = d) ∧
      (s ≤ 0 ∨ 1 ≤ s → (rimPath δ d s).2 = 1) ∧
      (s ∈ Ioo (0 : ℝ) 1 → (rimPath δ d s).2 < 1) ∧
      ∀ σ ∈ Icc (0 : ℝ) (1 / 6),
        (s = σ ∨ s = 1 - σ → (rimPath δ d s).2 = 1 - 6 * (1 - d) * σ) ∧
          (s ∈ Icc σ (1 - σ) → (rimPath δ d s).2 ≤ 1 - 6 * (1 - d) * σ) := by
  simp only [rimPath]
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    ⟨le_min hd.le (le_max_left _ _), min_le_left _ _⟩, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun σ hσ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [min_eq_left (by nlinarith), max_eq_right (by linarith)]
  · exact max_eq_left (min_le_of_right_le (by nlinarith))
  · have : 1 / 6 ≤ min s (1 - s) := le_min h.1 (by linarith [h.2])
    rw [max_eq_left (by nlinarith), min_eq_right hd.le]
  · have : min s (1 - s) ≤ 0 := by
      rcases h with h | h
      · exact min_le_of_left_le h
      · exact min_le_of_right_le (by linarith)
    exact min_eq_left (le_max_of_le_right (by nlinarith))
  · have : 0 < min s (1 - s) := lt_min h.1 (by linarith [h.2])
    exact min_lt_of_right_lt (max_lt hd (by nlinarith))
  · have : min s (1 - s) = σ := by
      rcases h with rfl | rfl
      · exact min_eq_left (by linarith [hσ.2])
      · rw [min_eq_right (by linarith [hσ.2])]
        ring
    rw [this, max_eq_right (by nlinarith [hσ.2]), min_eq_right (by nlinarith [hσ.1])]
  · have : σ ≤ min s (1 - s) := le_min h.1 (by linarith [h.2])
    exact min_le_of_right_le (max_le (by nlinarith [hσ.2]) (by nlinarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {Ψ : ℝ × ℂ → M}

/-- Tube coordinates of a rim, from tube coordinates at each of its points. -/
private theorem exists_rim_lift (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ p)
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {α β p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) {F : ℂ → M}
    (hFc : ContinuousOn F (closedBall 0 1)) {T₀ : ℝ → ℝ} (hT₀ : Continuous T₀)
    (hT₀1 : ∀ θ, T₀ (θ + 1) = T₀ θ + 1)
    (hwit : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ (t : ℝ) (w : ℂ), |t - T₀ θ| < 1 / 4 ∧ ‖w‖ ≤ 1 / 2 ∧
      Ψ (t, w) = F (turnPoint θ) ∧
      (θ ∈ Icc p q → w.im = 0 ∧ 0 < w.re ∧ t ∈ Ioo (β - 1) (α + 1)) ∧
      (θ ∉ Ioo p q → ∀ k : ℤ, t + k ∉ Ioo α β)) :
    ∃ (T : ℝ → ℝ) (w : ℝ → ℂ), Continuous T ∧ Continuous w ∧
      (∀ θ, T (θ + 1) = T θ + 1) ∧ Periodic w 1 ∧ (∀ θ, ‖w θ‖ < 1) ∧
      (∀ θ, F (turnPoint θ) = Ψ (T θ, w θ)) ∧
      (∀ θ ∈ Icc p q, (w θ).im = 0 ∧ 0 < (w θ).re) ∧
      (∀ θ ∈ Icc p q, T θ ∈ Ioo (β - 1) (α + 1)) ∧
      ∀ θ ∈ Icc q (p + 1), ∀ k : ℤ, T θ + k ∉ Ioo α β := by
  have hT₀k : ∀ (θ : ℝ) (k : ℤ), T₀ (θ + k) = T₀ θ + k := by
    intro θ k
    have h : Periodic (fun θ => T₀ θ - θ) 1 := fun θ => by simp only [hT₀1]; ring
    have := (h.int_mul k) θ
    simp only [mul_one] at this
    linarith
  have hΨk : ∀ (t : ℝ) (w : ℂ) (k : ℤ), Ψ (t + k, w) = Ψ (t, w) := fun t w k => by
    simpa using ((show Periodic (fun t => Ψ (t, w)) 1 from fun t => hper t w).int_mul k) t
  have hturn : ∀ (θ : ℝ) (k : ℤ), turnPoint (θ + k) = turnPoint θ := fun θ k =>
    turnPoint_eq_iff.2 ⟨k, rfl⟩
  have hγc : Continuous fun θ => F (turnPoint θ) :=
    hFc.comp_continuous contDiff_turnPoint.continuous fun θ =>
      mem_closedBall_zero_iff.2 (norm_turnPoint θ).le
  have hΨc : ContinuousOn Ψ {p | ‖p.2‖ < 1} := fun p hp =>
    (hΨd p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨T, w, hT, hw, hT1, hwper, hTw⟩ := exists_tubeLift hper hΨc hΨi hγc
    (fun θ => by simpa using congrArg F (hturn θ 1)) hT₀ hT₀1
    (show (1 / 2 : ℝ) < 1 by norm_num) fun θ => by
      obtain ⟨t, w, h1, h2, h3, -⟩ := hwit (Int.fract θ) ⟨Int.fract_nonneg θ,
          (Int.fract_lt_one θ).le⟩
      refine ⟨t + ⌊θ⌋, w, ?_, h2, ?_⟩
      · rw [show T₀ θ = T₀ (Int.fract θ) + ⌊θ⌋ by rw [← hT₀k, Int.fract_add_floor]]
        simpa using h1
      · rw [hΨk, h3, ← hturn (Int.fract θ) ⌊θ⌋, Int.fract_add_floor]
  have huniq : ∀ (θ t : ℝ) (w' : ℂ), |t - T₀ θ| < 1 / 4 → ‖w'‖ ≤ 1 / 2 →
      Ψ (t, w') = F (turnPoint θ) → T θ = t ∧ w θ = w' := by
    intro θ t w' ht hw' he
    obtain ⟨h1, h2, h3⟩ := hTw θ
    obtain ⟨hweq, k, hk⟩ := hΨi (T θ) t (w θ) w' (by linarith) (by linarith) (h3.trans he.symm)
    rw [abs_lt] at ht h1
    have hk0 : k = 0 := by
      have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have h5 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 h4
      have := Int.cast_lt.1 h5
      omega
    exact ⟨by simpa [hk0] using hk, hweq⟩
  refine ⟨T, w, hT, hw, hT1, hwper, fun θ => (hTw θ).2.1.trans_lt (by norm_num),
    fun θ => (hTw θ).2.2.symm, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · obtain ⟨t, w', h1, h2, h3, h4, -⟩ :=
      hwit θ ⟨by linarith [hθ.1, hp], by linarith [hθ.2, hq]⟩
    rw [(huniq θ t w' h1 h2 h3).2]
    exact ⟨(h4 hθ).1, (h4 hθ).2.1⟩
  · obtain ⟨t, w', h1, h2, h3, h4, -⟩ :=
      hwit θ ⟨by linarith [hθ.1, hp], by linarith [hθ.2, hq]⟩
    rw [(huniq θ t w' h1 h2 h3).1]
    exact (h4 hθ).2.2
  · rcases le_or_gt θ 1 with h | h
    · obtain ⟨t, w', h1, h2, h3, -, h5⟩ :=
        hwit θ ⟨by linarith [hθ.1, hp], h⟩
      rw [(huniq θ t w' h1 h2 h3).1]
      exact h5 fun h' => by linarith [h'.2, hθ.1]
    · obtain ⟨t, w', h1, h2, h3, -, h5⟩ :=
        hwit (θ - 1) ⟨by linarith, by linarith [hθ.2, hq]⟩
      intro k
      have hTe : T θ = T (θ - 1) + 1 := by
        have := hT1 (θ - 1)
        rwa [sub_add_cancel] at this
      rw [hTe, (huniq (θ - 1) t w' h1 h2 h3).1]
      have := h5 (fun h' => by linarith [h'.1, hθ.2]) (k + 1)
      rwa [Int.cast_add, Int.cast_one, show t + ((k : ℝ) + 1) = t + 1 + k by ring] at this

/-- **The disc and the tube coordinates of its rim.** -/
theorem exists_rim_of_homotopy (hper : ∀ t w, Ψ (t + 1, w) = Ψ (t, w))
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ p)
    (hΨi : ∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
      w = w' ∧ ∃ k : ℤ, t = t' + k)
    {δ d α β : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hd : d < 1) (hd0 : 0 ≤ d)
    (hβδ : β - 1 < δ) (hαδ : 1 - δ < α)
    {D : ℝ × ℝ → M} (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ t ∈ Icc δ (1 - δ), D (t, 1) = Ψ (t, 0))
    {K : ℝ × ℝ → M} (hKc : ContinuousOn K (Icc 0 1 ×ˢ univ))
    (hK0 : ∀ s, K (0, s) = D (rimPath δ d s))
    (hends : ∀ ν ∈ Icc (0 : ℝ) 1, K (ν, 0) = Ψ (1 - δ, 0) ∧ K (ν, 1) = Ψ (δ, 0))
    (houter : ∀ s, s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∃ (t : ℝ) (w : ℂ), |t - 1| < 1 / 8 ∧
      (∀ k : ℤ, t + k ∉ Ioo α β) ∧ ‖w‖ ≤ 1 / 2 ∧ Ψ (t, w) = K (1, s))
    (hinner : ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), ∃ τ x : ℝ, |τ - 1| < 1 / 8 ∧
      τ ∈ Ioo (β - 1) (α + 1) ∧ 0 < x ∧ x ≤ 1 / 2 ∧ Ψ (τ, (x : ℂ)) = K (1, s) ∧
      (s ∉ Ioo (1 / 3 : ℝ) (2 / 3) → ∀ k : ℤ, τ + k ∉ Ioo α β))
    {Z : Set M} (hDZ : ∀ q ∈ Icc δ (1 - δ) ×ˢ Ico d 1, D q ∉ Z)
    (hKZ : ∀ ν ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, K (ν, s) ∉ Z) :
    ∃ (F : ℂ → M) (T : ℝ → ℝ) (w : ℝ → ℂ) (p q : ℝ), ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F z ∉ Z) ∧ Continuous T ∧ Continuous w ∧
      (∀ θ, T (θ + 1) = T θ + 1) ∧ Periodic w 1 ∧ (∀ θ, ‖w θ‖ < 1) ∧
      (∀ θ, F (turnPoint θ) = Ψ (T θ, w θ)) ∧ p ≤ q ∧ q ≤ p + 1 ∧
      (∀ θ ∈ Icc p q, (w θ).im = 0 ∧ 0 < (w θ).re) ∧
      (∀ θ ∈ Icc p q, T θ ∈ Ioo (β - 1) (α + 1)) ∧
      ∀ θ ∈ Icc q (p + 1), ∀ k : ℤ, T θ + k ∉ Ioo α β := by
  classical
  have hsq : Icc δ (1 - δ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hδ.le (by linarith)
  -- how near the points have to be
  obtain ⟨γ, hγ, hγ1, hγβ, hγα⟩ : ∃ γ > 0, γ ≤ 1 / 64 ∧ γ ≤ δ - (β - 1) ∧ γ ≤ α - (1 - δ) :=
    ⟨min (1 / 64) (min (δ - (β - 1)) (α - (1 - δ))),
      lt_min (by norm_num) (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hfree : ∀ t u, u ∈ Icc δ (1 - δ) → |t - u| < γ → ∀ k : ℤ, t + k ∉ Ioo α β := by
    intro t u hu htu k hk
    rw [abs_lt] at htu
    have h1 : ((0 : ℤ) : ℝ) < k := by
      push_cast
      linarith [hk.1, hu.2]
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 h1)
    linarith [hk.2, hu.1]
  -- near the top
  have hnearD : ∀ᶠ ζ in 𝓝 (0 : ℝ), ∀ t ∈ Icc δ (1 - δ),
      (ζ, t) ∈ {p : ℝ × ℝ | (p.2, 1 - p.1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1} →
        ∃ (t' : ℝ) (w : ℂ), (t, t') ∈ {p : ℝ × ℝ | |p.2 - p.1| < γ} ∧ ‖w‖ < 1 / 2 ∧
          Ψ (t', w) = D (t, 1 - ζ) := by
    refine eventually_exists_mem_tube (f := fun p : ℝ × ℝ => D (p.2, 1 - p.1)) hΨd isCompact_Icc
      (isOpen_lt (by fun_prop) continuous_const) (fun t ht => ?_) fun t ht => ?_
    · exact (hDc _ (show (t, 1 - (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hsq ht, by norm_num⟩)).comp (x := ((0, t) : ℝ × ℝ)) (f := fun p : ℝ × ℝ => (p.2, 1 - p.1))
          (Continuous.continuousWithinAt (by fun_prop)) fun p hp => hp
    · exact ⟨t, by simpa using hγ, by simpa using htop t ht⟩
  -- near the two ends of the homotopy
  have hnearK : ∀ (u : ℝ) (g : ℝ → ℝ), Continuous g →
      (∀ ν ∈ Icc (0 : ℝ) 1, K (ν, g 0) = Ψ (u, 0)) →
      ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ ν ∈ Icc (0 : ℝ) 1,
        (σ, ν) ∈ {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1} →
          ∃ (t : ℝ) (w : ℂ), (ν, t) ∈ {p : ℝ × ℝ | |p.2 - u| < γ} ∧ ‖w‖ < 1 / 2 ∧
            Ψ (t, w) = K (ν, g σ) := by
    intro u g hg he
    refine eventually_exists_mem_tube (f := fun p : ℝ × ℝ => K (p.2, g p.1)) hΨd isCompact_Icc
      (isOpen_lt (by fun_prop) continuous_const) (fun ν hν => ?_) fun ν hν => ?_
    · exact (hKc (ν, g 0) ⟨hν, mem_univ _⟩).comp (x := ((0, ν) : ℝ × ℝ))
        (f := fun p : ℝ × ℝ => (p.2, g p.1)) (Continuous.continuousWithinAt (by fun_prop))
        fun p hp => ⟨hp, mem_univ _⟩
    · exact ⟨u, by simpa using hγ, he ν hν⟩
  have hKl := hnearK (1 - δ) id continuous_id fun ν hν => (hends ν hν).1
  have hKr := hnearK δ (fun σ => 1 - σ) (by fun_prop) fun ν hν => by
    simpa using (hends ν hν).2
  have hζ : Tendsto (fun σ : ℝ => 6 * (1 - d) * σ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun σ : ℝ => 6 * (1 - d) * σ := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 ((hζ.eventually hnearD).and (hKl.and hKr))
  obtain ⟨σ, hσ, hσ6, hσε⟩ : ∃ σ > 0, σ < 1 / 6 ∧ σ < ε :=
    ⟨min ε (1 / 6) / 2, by positivity, by linarith [min_le_right ε (1 / 6)],
      by linarith [min_le_left ε (1 / 6)]⟩
  obtain ⟨hD', hl', hr'⟩ := hball (show dist σ 0 < ε by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hσ])
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, 6 * (1 - d) * σ = ζ := ⟨_, rfl⟩
  rw [hζdef] at hD'
  have hζ0 : 0 < ζ := hζdef ▸ by positivity
  have hζd : ζ ≤ 1 - d := by rw [← hζdef]; nlinarith
  -- the two halves
  let par : ℂ → ℝ := fun z => 1 / 2 + (rimSquare z).1 * (1 / 2 - σ)
  let top : ℂ → ℝ × ℝ := fun z => (1 / 2 - (rimSquare z).1 * (1 / 2 - δ), 1 - ζ)
  let up : ℂ → ℝ × ℝ := fun z =>
    ((1 - (rimSquare z).2) * (rimPath δ d (par z)).1 + (rimSquare z).2 * (top z).1,
      (1 - (rimSquare z).2) * (rimPath δ d (par z)).2 + (rimSquare z).2 * (top z).2)
  let F : ℂ → M := fun z =>
    if 0 ≤ (rimSquare z).2 then D (up z) else K (-(rimSquare z).2, par z)
  have hpar : ∀ z : ℂ, ‖z‖ ≤ 1 → par z ∈ Icc σ (1 - σ) := fun z hz => by
    obtain ⟨⟨h1, h2⟩, -⟩ := rimSquare_mem hz
    constructor <;> simp only [par] <;> nlinarith
  have hpar' : ∀ z : ℂ, ‖z‖ ≤ 1 → par z ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨hσ.trans_le (hpar z hz).1, by linarith [(hpar z hz).2]⟩
  have hbase : ∀ z : ℂ, ‖z‖ ≤ 1 → (rimPath δ d (par z)).1 ∈ Icc δ (1 - δ) ∧
      (rimPath δ d (par z)).2 ∈ Icc d (1 - ζ) := fun z hz => by
    obtain ⟨h1, h2, -, -, -, -, -, h8⟩ := rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd (par z)
    exact ⟨h1, h2.1, hζdef ▸ (h8 σ ⟨hσ.le, hσ6.le⟩).2 (hpar z hz)⟩
  have hup : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (rimSquare z).2 →
      (up z).1 ∈ Icc δ (1 - δ) ∧ (up z).2 ∈ Icc d (1 - ζ) := fun z hz hv => by
    obtain ⟨⟨hx1, hx2⟩, -, hv2⟩ := rimSquare_mem hz
    obtain ⟨hb1, hb2⟩ := hbase z hz
    have ht1 : (top z).1 ∈ Icc δ (1 - δ) := by
      constructor <;> simp only [top] <;> nlinarith
    have ht2 : (top z).2 ∈ Icc d (1 - ζ) := ⟨by simp only [top]; linarith, le_rfl⟩
    refine ⟨?_, ?_⟩
    · exact (convex_Icc δ (1 - δ)) hb1 ht1 (by linarith) hv (by ring)
    · exact (convex_Icc d (1 - ζ)) hb2 ht2 (by linarith) hv (by ring)
  have hxc : Continuous fun z => (rimSquare z).1 := continuous_rimSquare.fst
  have hvc : Continuous fun z => (rimSquare z).2 := continuous_rimSquare.snd
  have hpc : Continuous par := continuous_const.add (hxc.mul continuous_const)
  have hupc : Continuous up := by
    have hp := (continuous_rimPath δ d).comp hpc
    exact (((continuous_const.sub hvc).mul hp.fst).add
      (hvc.mul (continuous_const.sub (hxc.mul continuous_const)))).prodMk
      (((continuous_const.sub hvc).mul hp.snd).add (hvc.mul continuous_const))
  have hFc : ContinuousOn F (closedBall 0 1) := by
    have hv : Continuous fun z => (rimSquare z).2 := continuous_rimSquare.snd
    have hA : ContinuousOn F (closedBall 0 1 ∩ {z | 0 ≤ (rimSquare z).2}) := by
      refine ContinuousOn.congr (hDc.comp hupc.continuousOn fun z hz => ?_) fun z hz => if_pos hz.2
      obtain ⟨h1, h2⟩ := hup z (mem_closedBall_zero_iff.1 hz.1) hz.2
      exact ⟨hsq h1, hd0.trans h2.1, h2.2.trans (by linarith)⟩
    have hB : ContinuousOn F (closedBall 0 1 ∩ {z | (rimSquare z).2 ≤ 0}) := by
      refine ContinuousOn.congr
        (hKc.comp (hv.neg.prodMk hpc).continuousOn fun z hz => ⟨⟨?_, ?_⟩,
            mem_univ _⟩) fun z hz => ?_
      · exact neg_nonneg.2 hz.2
      · show -(rimSquare z).2 ≤ 1
        linarith [(rimSquare_mem (mem_closedBall_zero_iff.1 hz.1)).2.1]
      · show (if _ then _ else _) = K (-(rimSquare z).2, par z)
        split_ifs with h
        · have h0 : (rimSquare z).2 = 0 := le_antisymm hz.2 h
          rw [h0, neg_zero, hK0]
          simp [up, h0]
        · rfl
    exact (hA.union_of_isClosed hB (isClosed_closedBall.inter (isClosed_le continuous_const hv))
      (isClosed_closedBall.inter (isClosed_le hv continuous_const))).mono fun z hz => by
        rcases le_total 0 (rimSquare z).2 with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
  have hFZ : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∉ Z := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    simp only [F]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := hup z hz h
      exact hDZ (up z) ⟨h1, h2.1, by linarith [h2.2]⟩
    · exact hKZ _ ⟨by linarith, by linarith [(rimSquare_mem hz).2.1]⟩ _ (hpar' z hz)
  -- the middle of the lower side
  have hr0 : (0 : ℝ) < 1 / (3 - 6 * σ) := div_pos one_pos (by linarith)
  have hr1 : 1 / (3 - 6 * σ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨θ₀, hθ₀, hθ₀1, hmidin, hmidout⟩ := rimSquare_turnPoint_middle hr0 hr1
  set p := 3 / 4 - θ₀
  set q := 3 / 4 + θ₀
  have hr6 : 1 / (3 - 6 * σ) * (1 / 2 - σ) = 1 / 6 := by
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith : (3 - 6 * σ) ≠ 0)]
    ring
  obtain ⟨T₀, hT₀, hT₀1, hT₀v⟩ := exists_rimAngle hδ
  -- a point of the rim
  have hwit : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ (t : ℝ) (w : ℂ), |t - T₀ θ| < 1 / 4 ∧ ‖w‖ ≤ 1 / 2 ∧
      Ψ (t, w) = F (turnPoint θ) ∧
      (θ ∈ Icc p q → w.im = 0 ∧ 0 < w.re ∧ t ∈ Ioo (β - 1) (α + 1)) ∧
      (θ ∉ Ioo p q → ∀ k : ℤ, t + k ∉ Ioo α β) := by
    intro θ hθ
    set z := turnPoint θ
    have hz : ‖z‖ ≤ 1 := (norm_turnPoint θ).le
    obtain ⟨hv0, hv1, hedge⟩ := rimSquare_turnPoint hθ
    have hmem := (rimSquare_mem hz).1
    by_cases hx : |(rimSquare z).1| < 1
    · rcases hedge hx with ⟨hθ', hv⟩ | ⟨hθ', hv⟩
      · -- the upper side
        have htt : (top z).1 ∈ Icc δ (1 - δ) := by
          constructor <;> simp only [top] <;> nlinarith [hmem.1, hmem.2]
        obtain ⟨t, w, ht, hw, he⟩ := hD' _ htt ⟨hsq htt, by linarith, by linarith⟩
        have ht' : |t - (top z).1| < γ := ht
        refine ⟨t, w, ?_, hw.le, ?_, fun h => absurd h.1 (by simp only [p]; linarith),
          fun _ => hfree t _ htt ht'⟩
        · rw [(hT₀v θ hθ).1 hθ'.le]
          exact ht'.trans (by linarith)
        · rw [he]
          simp [F, up, hv, top, z]
      · -- the lower side
        have hF : F z = K (1, par z) :=
          (if_neg (by rw [hv]; norm_num)).trans (by rw [hv, neg_neg])
        have habs : ∀ t, |t - 1| < 1 / 8 → |t - T₀ θ| < 1 / 4 := fun t ht => by
          have := abs_le.1 ((hT₀v θ hθ).2 hθ'.le)
          rw [abs_lt] at ht ⊢
          constructor <;> linarith
        have hs : θ ∈ Icc p q → par z ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun h => by
          have h1 := (hmidin θ h).1
          rw [abs_le] at h1
          constructor <;> simp only [par] <;> nlinarith
        have hs' : θ ∉ Ioo p q → par z ∉ Ioo (1 / 3 : ℝ) (2 / 3) := fun h h' => by
          have h1 := hmidout θ ⟨hθ'.le, hθ.2⟩ h
          simp only [par, mem_Ioo] at h'
          rcases le_abs.1 h1 with h2 | h2 <;> nlinarith
        by_cases hin : θ ∈ Icc p q
        · obtain ⟨τ, x, hτ, hτ', hx0, hx1, he, hout⟩ := hinner _ (hs hin)
          refine ⟨τ, x, habs τ hτ, ?_, by rw [he, hF], fun _ => ⟨by simp, by simpa using hx0, hτ'⟩,
            fun h => hout (hs' h)⟩
          rwa [Complex.norm_real, Real.norm_of_nonneg hx0.le]
        · obtain ⟨t, w, ht, hfr, hw, he⟩ :=
            houter _ (hs' fun h => hin (Ioo_subset_Icc_self h))
          exact ⟨t, w, habs t ht, hw, by rw [he, hF], fun h => absurd h hin, fun _ => hfr⟩
    · -- the two short sides
      obtain ⟨u, hu, hu', hrp, hKside⟩ : ∃ u, u ∈ Icc δ (1 - δ) ∧ (top z).1 = u ∧
          rimPath δ d (par z) = (u, 1 - ζ) ∧ ∀ ν ∈ Icc (0 : ℝ) 1,
            ∃ t w, |t - u| < γ ∧ ‖w‖ < 1 / 2 ∧ Ψ (t, w) = K (ν, par z) := by
        rcases le_abs.1 (not_lt.1 hx) with h | h
        · have h1 : (rimSquare z).1 = 1 := le_antisymm hmem.2 h
          have hp : par z = 1 - σ := by simp only [par, h1]; ring
          obtain ⟨-, -, -, h4, -, -, -, h8⟩ :=
            rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd (1 - σ)
          refine ⟨δ, ⟨le_rfl, by linarith⟩, by simp only [top, h1]; ring, ?_, fun ν hν => ?_⟩
          · rw [hp]
            exact Prod.ext (h4 (by linarith))
              (hζdef ▸ (h8 σ ⟨hσ.le, hσ6.le⟩).1 (Or.inr rfl))
          · obtain ⟨t, w, h1, h2, h3⟩ := hr' ν hν hν
            exact ⟨t, w, h1, h2, by rw [hp]; exact h3⟩
        · have h1 : (rimSquare z).1 = -1 := le_antisymm (by linarith) hmem.1
          have hp : par z = σ := by simp only [par, h1]; ring
          obtain ⟨-, -, h3, -, -, -, -, h8⟩ :=
            rimPath_spec (d := d) (by linarith : δ < 1 / 2) hd σ
          refine ⟨1 - δ, ⟨by linarith, le_rfl⟩, by simp only [top, h1]; ring, ?_, fun ν hν => ?_⟩
          · rw [hp]
            exact Prod.ext (h3 hσ6.le) (hζdef ▸ (h8 σ ⟨hσ.le, hσ6.le⟩).1 (Or.inl rfl))
          · obtain ⟨t, w, h1, h2, h3⟩ := hl' ν hν hν
            exact ⟨t, w, h1, h2, by rw [hp]; exact h3⟩
      obtain ⟨t, w, ht, hw, he⟩ : ∃ t w, |t - u| < γ ∧ ‖w‖ < 1 / 2 ∧ Ψ (t, w) = F z := by
        by_cases hv : 0 ≤ (rimSquare z).2
        · obtain ⟨t, w, ht, hw, he⟩ := hD' u hu ⟨hsq hu, by linarith, by linarith⟩
          refine ⟨t, w, ht, hw, he.trans ?_⟩
          rw [show F z = D (up z) from if_pos hv]
          refine congrArg D (Prod.ext ?_ ?_)
          · simp only [up, hrp, hu']
            ring
          · simp only [up, hrp, top]
            ring
        · rw [show F z = K (-(rimSquare z).2, par z) from if_neg hv]
          exact hKside _ ⟨by linarith, by linarith [(rimSquare_mem hz).2.1]⟩
      have hnotin : θ ∉ Icc p q := fun h => hx ((hmidin θ h).1.trans_lt hr1)
      by_cases hθ' : θ ≤ 1 / 2
      · refine ⟨t, w, ?_, hw.le, he, fun h => absurd h hnotin, fun _ => hfree t u hu ht⟩
        rw [(hT₀v θ hθ).1 hθ', show 1 / 2 - (rimSquare z).1 * (1 / 2 - δ) = u from hu']
        exact ht.trans (by linarith)
      · have hT := abs_le.1 ((hT₀v θ hθ).2 (le_of_lt (not_le.1 hθ')))
        rw [abs_lt] at ht
        have hu2 : u = δ ∨ u = 1 - δ := by
          rcases le_abs.1 (not_lt.1 hx) with h | h
          · exact Or.inl (hu' ▸ by simp only [top, le_antisymm hmem.2 h]; ring)
          · exact Or.inr (hu' ▸ by
              simp only [top, show (rimSquare z).1 = -1 from le_antisymm (by linarith) hmem.1];
                  ring)
        rcases hu2 with h | h <;> rw [h] at ht hu
        · refine ⟨t + 1, w, abs_lt.2 ⟨by linarith, by linarith⟩, hw.le, by rw [hper, he],
            fun h => absurd h hnotin, fun _ k => ?_⟩
          have := hfree t δ hu (abs_lt.2 ht) (k + 1)
          rwa [Int.cast_add, Int.cast_one, show t + ((k : ℝ) + 1) = t + 1 + k by ring] at this
        · exact ⟨t, w, abs_lt.2 ⟨by linarith, by linarith⟩, hw.le, he,
            fun h => absurd h hnotin, fun _ => hfree t _ hu (abs_lt.2 ht)⟩
  have hp : 1 / 2 ≤ p := by simp only [p]; linarith
  have hq : q ≤ 1 := by simp only [q]; linarith
  have hpq : p ≤ q := by simp only [p, q]; linarith
  obtain ⟨T, w, hT, hw, hT1, hwper, hw1, hrim, hreal, hone, hout⟩ :=
    exists_rim_lift hper hΨd hΨi hp hpq hq hFc hT₀ hT₀1 hwit
  exact ⟨F, T, w, p, q, hFc, hFZ, hT, hw, hT1, hwper, hw1, hrim, hpq, by linarith, hreal, hone,
    hout⟩

end Skein

end
