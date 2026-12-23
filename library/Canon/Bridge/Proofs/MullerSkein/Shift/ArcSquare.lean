/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Manifold.TubeDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A disc seen as a square, and loops near the core of a tube

The unit disc is mapped onto the square `[-1, 1] × [-1, 1]`, the upper half circle over the right,
upper and left edges, the lower half over the left, lower and right ones.  A family of points
which tends uniformly to points of the core of a tube has, near the limit, tube coordinates in
any given open set about the limiting parameters.

## Main statements

* `Skein.rimSquare_turnPoint`, `Skein.rimSquare_turnPoint_middle`: the boundary of the square.
* `Skein.exists_rimAngle`: an angle along the boundary of the square.
* `Skein.eventually_exists_mem_tube`: the tube coordinates.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function Canon.Smoothing

noncomputable section

namespace Skein

/-- The map of the unit disc onto the square `[-1, 1] × [-1, 1]`: twice the real part, cut off at
`±1`, and the imaginary part divided by its largest value over that real part, this divisor
being kept constant where the first coordinate is cut off. -/
def rimSquare (z : ℂ) : ℝ × ℝ :=
  (max (-1) (min 1 (2 * z.re)), z.im / √(1 - min (z.re ^ 2) (1 / 4)))

/-- The map onto the square is continuous. -/
theorem continuous_rimSquare : Continuous rimSquare := by
  refine Continuous.prodMk (by fun_prop) (Complex.continuous_im.div (by fun_prop) fun z => ?_)
  have := min_le_right (z.re ^ 2) (1 / 4)
  exact (Real.sqrt_pos.2 (by linarith)).ne'

/-- The disc goes into the square. -/
theorem rimSquare_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (rimSquare z).1 ∈ Icc (-1 : ℝ) 1 ∧ (rimSquare z).2 ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  have h0 : (0 : ℝ) < √(1 - min (z.re ^ 2) (1 / 4)) :=
    Real.sqrt_pos.2 (by linarith [min_le_right (z.re ^ 2) (1 / 4)])
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have h2 : |z.im| ≤ √(1 - min (z.re ^ 2) (1 / 4)) :=
    Real.abs_le_sqrt (by linarith [min_le_left (z.re ^ 2) (1 / 4)])
  rw [rimSquare, mem_Icc, le_div_iff₀ h0, div_le_iff₀ h0]
  exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩

private theorem turnPoint_re_im (θ : ℝ) :
    (turnPoint θ).re = Real.cos (2 * π * θ) ∧ (turnPoint θ).im = Real.sin (2 * π * θ) :=
  ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- The rim of the disc on the boundary of the square. -/
theorem rimSquare_turnPoint {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (θ ≤ 1 / 2 → 0 ≤ (rimSquare (turnPoint θ)).2) ∧
      (1 / 2 ≤ θ → (rimSquare (turnPoint θ)).2 ≤ 0) ∧
      (|(rimSquare (turnPoint θ)).1| < 1 →
        (θ < 1 / 2 ∧ (rimSquare (turnPoint θ)).2 = 1) ∨
          (1 / 2 < θ ∧ (rimSquare (turnPoint θ)).2 = -1)) := by
  obtain ⟨hre, him⟩ := turnPoint_re_im θ
  have hup : θ ≤ 1 / 2 → 0 ≤ Real.sin (2 * π * θ) := fun h =>
    Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, hθ.1]) (by nlinarith [Real.pi_pos])
  have hdown : 1 / 2 ≤ θ → Real.sin (2 * π * θ) ≤ 0 := fun h => by
    rw [show 2 * π * θ = (2 * π * θ - π) + π by ring, Real.sin_add_pi]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, hθ.2]))
  refine ⟨fun h => div_nonneg (by rw [him]; exact hup h) (Real.sqrt_nonneg _),
    fun h => div_nonpos_of_nonpos_of_nonneg (by rw [him]; exact hdown h) (Real.sqrt_nonneg _),
    fun h => ?_⟩
  have hc : |Real.cos (2 * π * θ)| < 1 / 2 := by
    rw [← hre]
    by_contra hcon
    rcases le_abs.1 (not_lt.1 hcon) with hc | hc
    · simp [rimSquare, show (1 : ℝ) ≤ 2 * (turnPoint θ).re by linarith] at h
    · simp [rimSquare, show 2 * (turnPoint θ).re ≤ -1 by linarith,
        show 2 * (turnPoint θ).re ≤ 1 by linarith] at h
  have hsq : Real.cos (2 * π * θ) ^ 2 < 1 / 4 := by
    have := sq_abs (Real.cos (2 * π * θ))
    nlinarith [abs_nonneg (Real.cos (2 * π * θ))]
  have hden : √(1 - min ((turnPoint θ).re ^ 2) (1 / 4)) = |Real.sin (2 * π * θ)| := by
    rw [hre, min_eq_left hsq.le,
      show 1 - Real.cos (2 * π * θ) ^ 2 = Real.sin (2 * π * θ) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (2 * π * θ)], Real.sqrt_sq_eq_abs]
  have hs : Real.sin (2 * π * θ) ≠ 0 := fun h0 => by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * θ)]
  rcases lt_trichotomy θ (1 / 2) with h' | h' | h'
  · refine Or.inl ⟨h', ?_⟩
    simp only [rimSquare, hden, him, abs_of_nonneg (hup h'.le), div_self hs]
  · exact absurd (le_antisymm (hdown h'.ge) (hup h'.le)) hs
  · refine Or.inr ⟨h', ?_⟩
    simp only [rimSquare, hden, him, abs_of_nonpos (hdown h'.le), div_neg, div_self hs]

/-- The parameters of the middle of the lower edge. -/
theorem rimSquare_turnPoint_middle {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 / 4 ∧
      (∀ θ ∈ Icc (3 / 4 - θ₀) (3 / 4 + θ₀), |(rimSquare (turnPoint θ)).1| ≤ r ∧
        (rimSquare (turnPoint θ)).2 = -1) ∧
      ∀ θ ∈ Icc (1 / 2 : ℝ) 1, θ ∉ Ioo (3 / 4 - θ₀) (3 / 4 + θ₀) →
        r ≤ |(rimSquare (turnPoint θ)).1| := by
  set a := Real.arcsin (r / 2)
  have ha : 0 < a := Real.arcsin_pos.2 (by linarith)
  have ha1 : a < π / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
  have hsin : Real.sin a = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have h2π : 0 < 2 * π := by positivity
  refine ⟨a / (2 * π), by positivity, by rw [div_lt_iff₀ h2π]; linarith, fun θ hθ => ?_,
    fun θ hθ hout => ?_⟩
  all_goals
    set u := 2 * π * (θ - 3 / 4) with hu
    have hre : (turnPoint θ).re = Real.sin u := by
      rw [(turnPoint_re_im θ).1, show 2 * π * θ = u + π / 2 + π by rw [hu]; ring,
        Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  · have h1 : |u| ≤ a := by
      have h' : |θ - 3 / 4| ≤ a / (2 * π) := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [le_div_iff₀ h2π] at h'
      rw [hu, abs_mul, abs_of_pos h2π]
      linarith
    have h2 : |Real.sin u| ≤ r / 2 := by
      rw [abs_le] at h1 ⊢
      rw [← hsin, ← Real.sin_neg]
      constructor <;> refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;> linarith
    have h3 : |(rimSquare (turnPoint θ)).1| ≤ r := by
      rw [abs_le] at h2
      rw [abs_le, rimSquare, hre]
      exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
        max_le (by linarith) (min_le_of_right_le (by linarith))⟩
    have hθ' : θ ∈ Ioo (1 / 2 : ℝ) 1 := by
      have h' : a / (2 * π) < 1 / 4 := by rw [div_lt_iff₀ h2π]; linarith
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rcases (rimSquare_turnPoint ⟨by linarith [hθ'.1], hθ'.2.le⟩).2.2 (h3.trans_lt hr1) with
      ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd h' (not_lt.2 hθ'.1.le)
    · exact ⟨h3, h'⟩
  · have h1 : a ≤ |u| ∧ |u| ≤ π / 2 := by
      rw [hu, abs_mul, abs_of_pos h2π]
      refine ⟨?_, ?_⟩
      · have h' : a / (2 * π) ≤ |θ - 3 / 4| := by
          by_contra hcon
          obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hcon)
          exact hout ⟨by linarith, by linarith⟩
        rw [div_le_iff₀ h2π] at h'
        linarith
      · have h' : |θ - 3 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        nlinarith [Real.pi_pos]
    have h2 : r / 2 ≤ |Real.sin u| := by
      rw [← hsin]
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1.2 h1.1
      rcases le_total 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at this
        exact this.trans (le_abs_self _)
      · rw [abs_of_nonpos h0, Real.sin_neg] at this
        exact this.trans (neg_le_abs _)
    rw [rimSquare, hre]
    rcases le_total 0 (Real.sin u) with h0 | h0
    · rw [abs_of_nonneg h0] at h2
      exact (le_max_of_le_right (le_min hr1.le (by linarith))).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at h2
      refine le_trans ?_ (neg_le_abs _)
      rw [le_neg]
      exact max_le (by linarith) (min_le_of_right_le (by linarith))

/-- An angle along the boundary of the square: along the upper half circle it decreases with the
first coordinate from `1 - δ` to `δ`, and along the lower one it stays within `δ` of `1`. -/
theorem exists_rimAngle {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ → ℝ, Continuous T₀ ∧ (∀ θ, T₀ (θ + 1) = T₀ θ + 1) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (θ ≤ 1 / 2 → T₀ θ = 1 / 2 - (rimSquare (turnPoint θ)).1 * (1 / 2 - δ)) ∧
          (1 / 2 ≤ θ → |T₀ θ - 1| ≤ δ) := by
  let g : ℝ → ℝ := fun θ => if θ ≤ 1 / 2 then 1 / 2 - (rimSquare (turnPoint θ)).1 * (1 / 2 - δ)
    else 1 - δ + (θ - 1 / 2) * (4 * δ)
  have hx0 : (rimSquare (turnPoint 0)).1 = 1 := by
    simp [rimSquare, (turnPoint_re_im 0).1]
  have hxh : (rimSquare (turnPoint (1 / 2))).1 = -1 := by
    rw [rimSquare, (turnPoint_re_im _).1, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (continuous_const.sub ((continuous_fst.comp
      (continuous_rimSquare.comp contDiff_turnPoint.continuous)).mul continuous_const))
      (by fun_prop) continuous_id continuous_const fun θ hθ => ?_
    rw [show θ = 1 / 2 from hθ, hxh]
    ring
  have hg0 : g 0 = δ := by simp [g, hx0]
  have hg1 : g 1 = 1 + δ := by
    simp only [g, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    ring
  let h : ℝ → ℝ := fun θ => g θ - θ
  have hh : Continuous fun θ => h (Int.fract θ) :=
    ContinuousOn.comp_fract'' (hg.sub continuous_id).continuousOn (by
      show g 0 - 0 = g 1 - 1
      rw [hg0, hg1]
      ring)
  refine ⟨fun θ => h (Int.fract θ) + θ, hh.add continuous_id, fun θ => ?_, fun θ hθ => ?_⟩
  · simp only [Int.fract_add_one]
    ring
  have hval : h (Int.fract θ) + θ = g θ := by
    rcases hθ.2.eq_or_lt with rfl | h'
    · rw [Int.fract_one]
      show g 0 - 0 + 1 = g 1
      rw [hg0, hg1]
      ring
    · rw [Int.fract_eq_self.2 ⟨hθ.1, h'⟩]
      show g θ - θ + θ = g θ
      ring
  simp only [hval]
  refine ⟨fun h' => if_pos h', fun h' => ?_⟩
  rcases h'.eq_or_lt with h'' | h''
  · simp only [g, ← h'', le_refl, if_true, hxh]
    rw [abs_le]
    constructor <;> linarith
  · simp only [g, if_neg (not_le.2 h'')]
    rw [abs_le]
    constructor <;> nlinarith [hθ.2]

/-- **Tube coordinates near the core.**  Points which tend, uniformly over a compact set of
parameters `y`, to points of the core at parameters related to `y` by the open relation `A` have
near the limit small tube coordinates with related parameters. -/
theorem eventually_exists_mem_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Ψ : ℝ × ℂ → M}
    (hΨd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ p)
    {f : X × Y → M} {x₀ : X} {K : Set Y} (hK : IsCompact K) {Dom : Set (X × Y)}
    {A : Set (Y × ℝ)} (hA : IsOpen A)
    (hf : ∀ y ∈ K, ContinuousWithinAt f Dom (x₀, y))
    (hcore : ∀ y ∈ K, ∃ τ, (y, τ) ∈ A ∧ f (x₀, y) = Ψ (τ, 0)) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∈ Dom →
      ∃ (t : ℝ) (w : ℂ), (y, t) ∈ A ∧ ‖w‖ < 1 / 2 ∧ Ψ (t, w) = f (x, y) := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  obtain ⟨τ, hτ, he⟩ := hcore y hy
  obtain ⟨U₁, U₂, hU₁, hU₂, hyU, hτU, hUA⟩ := isOpen_prod_iff.1 hA y τ hτ
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℂ) J ∞ Ψ {p | ‖p.2‖ < 1} := fun p => hΨd p p.2
  have hN : Ψ '' (U₂ ×ˢ ball (0 : ℂ) (1 / 2)) ∈ 𝓝 (f (x₀, y)) := by
    rw [he, ← hloc.isLocalHomeomorphOn.map_nhds_eq
      (show ((τ, 0) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < 1} by simp)]
    exact image_mem_map ((hU₂.prod isOpen_ball).mem_nhds ⟨hτU, by simp⟩)
  have h1 : ∀ᶠ z in 𝓝 (x₀, y), z ∈ Dom → f z ∈ Ψ '' (U₂ ×ˢ ball (0 : ℂ) (1 / 2)) :=
    eventually_nhdsWithin_iff.1 ((hf y hy).preimage_mem_nhdsWithin hN)
  filter_upwards [h1, continuous_snd.continuousAt.preimage_mem_nhds (hU₁.mem_nhds hyU)]
    with z hz hzU hzD
  obtain ⟨⟨t, w⟩, ⟨ht, hw⟩, hzt⟩ := hz hzD
  exact ⟨t, w, hUA ⟨hzU, ht⟩, by simpa using hw, hzt⟩

end Skein

end
