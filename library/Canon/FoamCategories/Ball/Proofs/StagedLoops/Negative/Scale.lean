/-
Scaled coordinates about a negative crossing under a swept arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Frame
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Windows

/-!
# Scaled coordinates

About a negative crossing of the rest the level along its strands and the place along the arc,
both scaled by a small `ε`, are coordinates in which the strands are nearly straight: the gap
between them is bounded, all that is bent stays within a band, and the band is short against the
disc.

## Main definitions and results

* `FloerLinks.Sweep.scaledPos`, `scaledBase`, `scaledGap`: the coordinates along the runs, the
  lower strand and the gap between the strands in them.
* `FloerLinks.Sweep.IsScale`: what a small scale satisfies.
* `FloerLinks.Sweep.IsCrossingWindows.exists_isScale`: **small scales exist.**
* `FloerLinks.Sweep.IsCrossingWindows.isBendFrame`: **the frame of folds** of a small scale.
-/

noncomputable section

open Knot Set Filter
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A coordinate is no longer than the vector. -/
private theorem abs_apply_le (p : Space) (m : Fin 3) : |p m| ≤ ‖p‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le p m)

/-- Beyond the blend nothing is bent. -/
theorem bentGap_eq_of_le (d φ : ℝ → ℝ) (g : Fin 5 → ℝ) {x : ℝ} (hx : 7 ≤ |x|) :
    bentGap d φ g x = d x := by
  have h0 : foldBlend x = 0 := foldBlend.zero_of_le_dist (by simpa [foldBlend] using hx)
  simp [bentGap, h0]

/-- How much a gap bounded by `C` near the folds is bent at most. -/
def bendBound (C : ℝ) : ℝ := 24 * C + 12000

/-- A bent gap differs by a bounded amount. -/
theorem abs_bentGap_sub_le {d φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, |x| ≤ 7 → |d x| ≤ C)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (g : Fin 5 → ℝ) (x : ℝ) :
    |bentGap d φ g x - d x| ≤ bendBound C := by
  rw [bendBound]
  rcases le_or_gt 7 |x| with h | h
  · rw [bentGap_eq_of_le d φ g h, sub_self, abs_zero]
    positivity
  have hs : ∀ m, |saturate (g m)| ≤ 12 := fun m => abs_saturate_le _
  have hb : ∀ {s t B : ℝ}, |s| ≤ 12 → |t| ≤ B → |s * t| ≤ 12 * B := fun hs ht => by
    rw [abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) (by norm_num)
  have hφ' : ∀ y, |φ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hφ y).1], (hφ y).2⟩
  have h3 : |x ^ 3 - 3 * x| ≤ 364 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg x) h.le 3]
  have e : bentGap d φ g x - d x = foldBlend x * ((saturate (g 0) * (x ^ 3 - 3 * x) +
      saturate (g 1) * x + saturate (g 2) * 1 + saturate (g 3) * φ x + saturate (g 4) * φ (-x)) -
      (saturate (g 0) * d x + saturate (g 1) * d x)) := by
    simp only [bentGap, rawGap, Function.comp_apply]
    ring
  rw [e, abs_mul, abs_of_nonneg foldBlend.nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) foldBlend.le_one).trans ?_
  refine (abs_sub _ _).trans ?_
  have h₁ := (abs_add_le _ _).trans (add_le_add (hb (hs 0) (hd x h.le)) (hb (hs 1) (hd x h.le)))
  have h₂ := hb (hs 0) h3
  have h₃ := hb (hs 1) h.le
  have h₄ := hb (hs 2) (abs_one (α := ℝ)).le
  have h₅ := hb (hs 3) (hφ' x)
  have h₆ := hb (hs 4) (hφ' (-x))
  have h₇ := abs_add_le (saturate (g 0) * (x ^ 3 - 3 * x)) (saturate (g 1) * x)
  have h₈ := abs_add_le (saturate (g 0) * (x ^ 3 - 3 * x) + saturate (g 1) * x)
    (saturate (g 2) * 1)
  have h₉ := abs_add_le (saturate (g 0) * (x ^ 3 - 3 * x) + saturate (g 1) * x +
    saturate (g 2) * 1) (saturate (g 3) * φ x)
  have h₁₀ := abs_add_le (saturate (g 0) * (x ^ 3 - 3 * x) + saturate (g 1) * x +
    saturate (g 2) * 1 + saturate (g 3) * φ x) (saturate (g 4) * φ (-x))
  linarith

/-- Multiples of a small number are small. -/
private theorem eventually_mul_lt (K : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * K < v :=
  ((((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
    hv)).filter_mono nhdsWithin_le_nhds

variable {n : ℕ} {M : Link (𝓡 3) Space n} {i j k : Fin n} {a b : ℝ} {ρ : ℝ → ℝ}
  {c σ θ κ u₀ w R r C Y ε : ℝ} {γ γ' : ℝ → Space} {E : ℝ → ℝ} {lo hi : Fin 3 → ℝ}

/-- The coordinates along the three runs, scaled by `ε`: the level along the strands of the rest,
the place along the arc. -/
def scaledPos (M : Link (𝓡 3) Space n) (i j k : Fin n) (c σ θ ε : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun x => (level M c σ j x - level M c σ j θ) / ε + 5 / 2,
    fun x => (level M c σ k x - level M c σ j θ) / ε + 5 / 2,
    fun x => σ * (M i x 0 - M j θ 0) / (c * ε)]

/-- The place `X` of the lower strand over the scaled level. -/
def scaledBase (γ' : ℝ → Space) (X c σ ε x : ℝ) : ℝ :=
  σ * (γ' (ε * (x - 5 / 2)) 0 - X) / (c * ε)

/-- The gap between the strands over the scaled level. -/
def scaledGap (E : ℝ → ℝ) (c ε x : ℝ) : ℝ := E (ε * (x - 5 / 2)) / (c * ε)

/-- A scale `ε` that is small for windows and a disc of radius `R`: near the folds the gap is at
most `C`, and all bent strands stay within the band of half width `Y`; the runs cover the folds and
the band, which is short against the disc and stays between the ends of the arc; the lifts and
pushes are short, and the upper strand stays near the crossing, against `r`. -/
structure IsScale (M : Link (𝓡 3) Space n) (i j k : Fin n) (c σ θ : ℝ) (γ γ' : ℝ → Space)
    (E : ℝ → ℝ) (lo hi : Fin 3 → ℝ) (R r C Y ε : ℝ) : Prop where
  /-- The scale is positive. -/
  pos : 0 < ε
  /-- The bound of the gap is one of a distance. -/
  nonneg : 0 ≤ C
  /-- The gap is bounded near the folds. -/
  gap_le : ∀ x, |x - 5 / 2| ≤ 12 → |scaledGap E c ε x| ≤ C
  /-- The strands stay in the band. -/
  base_le : ∀ x, |x - 5 / 2| ≤ 12 → |scaledBase γ' (M j θ 0) c σ ε x| + C + bendBound C < Y
  /-- The standing runs cover the folds. -/
  folds : ∀ q, q ≠ 2 → scaledPos M i j k c σ θ ε q (lo q) < -7 ∧
    7 < scaledPos M i j k c σ θ ε q (hi q)
  /-- The arc covers the band. -/
  band : ε * (Y * c) < M i (lo 2) 0 - M j θ 0 ∧ ε * (Y * c) < M j θ 0 - M i (hi 2) 0
  /-- Twice the band is between the ends of the arc. -/
  inside : ε * (2 * Y * c) < 1 - |M j θ 0|
  /-- The arc over it is short against the disc. -/
  short : ε * (2 * Y * (c + 1)) < R / 2
  /-- So are the lifts of the arc. -/
  lift : ε * (24 / c) < R / 2
  /-- Near the folds the upper strand stays near the crossing. -/
  upper : ∀ u, |u| ≤ ε * 10 → ‖γ u - M j θ‖ < r / 4
  /-- The pushes are short. -/
  push : ε * (bendBound C * ‖(!₂[σ * c, 1, 0] : Space)‖) < r / 4

namespace IsScale

variable (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε)

include S

/-- The band is wide. -/
theorem band_pos : 0 < Y := by
  have h := S.base_le (5 / 2) (by norm_num)
  have h₀ := S.nonneg
  rw [bendBound] at h
  linarith [abs_nonneg (scaledBase γ' (M j θ 0) c σ ε (5 / 2))]

/-- Near the folds the gap is bounded. -/
theorem gap_le_seven {x : ℝ} (hx : |x| ≤ 7) : |scaledGap E c ε x| ≤ C :=
  S.gap_le x (abs_le.2 ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩)

end IsScale

namespace IsCrossingWindows

variable (W : IsCrossingWindows M i a b ρ c σ j k θ κ u₀ γ γ' E w R lo hi)

include W

/-- The runs lie in the windows. -/
theorem mem_window {q : Fin 3} {x : ℝ} (hx : x ∈ Icc (lo q) (hi q)) :
    x ∈ Ioo (![θ, κ, u₀] q - w) (![θ, κ, u₀] q + w) :=
  ⟨(W.runs q).1.trans_le hx.1, hx.2.trans_lt (W.runs q).2.2.2⟩

/-- The runs are intervals about the middles of the windows. -/
theorem mem_run (q : Fin 3) : ![θ, κ, u₀] q ∈ Ioo (lo q) (hi q) :=
  ⟨(W.runs q).2.1, (W.runs q).2.2.1⟩

/-- The runs are intervals. -/
theorem lt (q : Fin 3) : lo q < hi q := (W.mem_run q).1.trans (W.mem_run q).2

/-- Along a standing run the level rises through that of the crossing. -/
theorem level_lt {l : Fin n} {τ : ℝ} (q : Fin 3) (hq : ![θ, κ, u₀] q = τ)
    (hpos : ∀ x ∈ Ioo (τ - w) (τ + w), 0 < deriv (level M c σ l) x)
    (hτ : level M c σ l τ = level M c σ j θ) :
    level M c σ l (lo q) < level M c σ j θ ∧ level M c σ j θ < level M c σ l (hi q) := by
  have hm : StrictMonoOn (level M c σ l) (Icc (lo q) (hi q)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_level M c σ l).continuous.continuousOn
      fun x hx => hpos x (hq ▸ W.mem_window (interior_subset hx))
  have hτ' := hq ▸ W.mem_run q
  rw [← hτ]
  exact ⟨hm (left_mem_Icc.2 (W.lt q).le) (Ioo_subset_Icc_self hτ') hτ'.1,
    hm (Ioo_subset_Icc_self hτ') (right_mem_Icc.2 (W.lt q).le) hτ'.2⟩

/-- Along the arc the place falls through that of the crossing. -/
theorem place_lt : M j θ 0 < M i (lo 2) 0 ∧ M i (hi 2) 0 < M j θ 0 := by
  have hfall : StrictAntiOn (fun x => M i x 0) (Icc (lo 2) (hi 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((contDiff_euclidean.1 (M.contDiff i)) 0).continuous.continuousOn fun x hx =>
        (W.moving x (W.mem_window (q := 2) (interior_subset hx))).2.2
  exact ⟨W.place.symm.trans_lt (hfall (left_mem_Icc.2 (W.lt 2).le)
    (Ioo_subset_Icc_self (W.mem_run 2)) (W.mem_run 2).1),
    (hfall (Ioo_subset_Icc_self (W.mem_run 2)) (right_mem_Icc.2 (W.lt 2).le)
      (W.mem_run 2).2).trans_eq W.place⟩

/-- **Small scales exist.** -/
theorem exists_isScale (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hp : M j θ 0 = M k κ 0) (hr : 0 < r) :
    ∃ C Y ε, IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hw0, hw1⟩ := W.width
  have hE0 : E 0 = 0 := by
    have e := (W.upper θ ⟨by linarith, by linarith⟩).2.2.2.2
    simpa [W.lower_zero, hp] using e
  obtain ⟨CE, uE, hCE, huE, hEb⟩ :=
    exists_linear_bound (W.smooth_gap.differentiable (by simp) 0) hE0
  obtain ⟨C₁, u₁, hC₁, hu₁, hγb⟩ :=
    exists_linear_bound (W.smooth_upper.differentiable (by simp) 0) W.upper_zero
  obtain ⟨C₂, u₂, hC₂, hu₂, hγb'⟩ :=
    exists_linear_bound (W.smooth_lower.differentiable (by simp) 0) W.lower_zero
  set C := 12 * CE / c with hC
  set Y := 12 * C₂ / c + C + bendBound C + 1 with hY
  obtain ⟨hl₀, hh₀⟩ := W.level_lt 0 rfl (fun x hx => (W.upper x hx).2.2.1) rfl
  obtain ⟨hl₁, hh₁⟩ := W.level_lt 1 rfl (fun x hx => (W.lower x hx).2.2.1) W.same_level
  obtain ⟨hl₂, hh₂⟩ := W.place_lt
  obtain ⟨ε, hε : 0 < ε, hεE, hε₁, hε₂, hεl₀, hεh₀, hεl₁, hεh₁, hεl₂, hεh₂, hεX, hεarc, hεshift,
    hεball, hεpush⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_mul_lt 12 huE).and ((eventually_mul_lt 10 hu₁).and
      ((eventually_mul_lt 12 hu₂).and ((eventually_mul_lt 10 (sub_pos.2 hl₀)).and
      ((eventually_mul_lt 10 (sub_pos.2 hh₀)).and ((eventually_mul_lt 10 (sub_pos.2 hl₁)).and
      ((eventually_mul_lt 10 (sub_pos.2 hh₁)).and
      ((eventually_mul_lt (Y * c) (sub_pos.2 hl₂)).and
      ((eventually_mul_lt (Y * c) (sub_pos.2 hh₂)).and
      ((eventually_mul_lt (2 * Y * c) (sub_pos.2 W.inside)).and
      ((eventually_mul_lt (2 * Y * (c + 1)) (half_pos W.radius)).and
      ((eventually_mul_lt (24 / c) (half_pos W.radius)).and
      ((eventually_mul_lt (10 * C₁) (show 0 < r / 4 by linarith)).and
      (eventually_mul_lt (bendBound C * ‖(!₂[σ * c, 1, 0] : Space)‖)
        (show 0 < r / 4 by linarith)))))))))))))))).exists
  have hcε : 0 < c * ε := mul_pos hc hε
  have hscale : ∀ x, |x - 5 / 2| ≤ 12 → |ε * (x - 5 / 2)| ≤ ε * 12 := fun x hx => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hx hε.le
  refine ⟨C, Y, ε, hε, by positivity, fun x hx => ?_, fun x hx => ?_, fun q hq => ?_,
    ⟨hεl₂, hεh₂⟩, hεX, hεarc, hεshift, fun u hu => ?_, hεpush⟩
  · have hb := hEb _ ((hscale x hx).trans hεE.le)
    rw [sub_zero, Real.norm_eq_abs] at hb
    rw [scaledGap, abs_div, abs_of_pos hcε, div_le_iff₀ hcε, hC]
    calc |E (ε * (x - 5 / 2))| ≤ CE * (ε * 12) :=
          hb.trans (mul_le_mul_of_nonneg_left (hscale x hx) hCE)
      _ = 12 * CE / c * (c * ε) := by field_simp
  · have hb := (abs_apply_le (γ' (ε * (x - 5 / 2)) - M k κ) 0).trans
      (hγb' _ ((hscale x hx).trans hε₂.le))
    rw [PiLp.sub_apply, ← hp] at hb
    have hβ : |scaledBase γ' (M j θ 0) c σ ε x| ≤ 12 * C₂ / c := by
      rw [scaledBase, abs_div, abs_mul, hσ1, one_mul, abs_of_pos hcε, div_le_iff₀ hcε]
      calc |γ' (ε * (x - 5 / 2)) 0 - M j θ 0| ≤ C₂ * (ε * 12) :=
            hb.trans (mul_le_mul_of_nonneg_left (hscale x hx) hC₂)
        _ = 12 * C₂ / c * (c * ε) := by field_simp
    linarith
  · fin_cases q
    · show (level M c σ j (lo 0) - level M c σ j θ) / ε + 5 / 2 < -7 ∧
        7 < (level M c σ j (hi 0) - level M c σ j θ) / ε + 5 / 2
      rw [← lt_sub_iff_add_lt, ← sub_lt_iff_lt_add, div_lt_iff₀ hε, lt_div_iff₀ hε]
      constructor <;> linarith
    · show (level M c σ k (lo 1) - level M c σ j θ) / ε + 5 / 2 < -7 ∧
        7 < (level M c σ k (hi 1) - level M c σ j θ) / ε + 5 / 2
      rw [← lt_sub_iff_add_lt, ← sub_lt_iff_lt_add, div_lt_iff₀ hε, lt_div_iff₀ hε]
      constructor <;> linarith
    · exact absurd rfl hq
  · refine (hγb u (hu.trans hε₁.le)).trans_lt (lt_of_le_of_lt ?_ hεball)
    exact (mul_le_mul_of_nonneg_left hu hC₁).trans (le_of_eq (by ring))

/-- **The frame of folds** of a small scale. -/
theorem isBendFrame (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε) (hσ : σ = 1 ∨ σ = -1)
    (hc : 0 < c) {ψ₀ : ContDiffBump (0 : ℝ)} (hψ₀ : ψ₀.rIn = Y) :
    IsBendFrame ![j, k, i] lo hi (scaledPos M i j k c σ θ ε) (scaledBase γ' (M j θ 0) c σ ε)
      (scaledGap E c ε) ψ₀ Y σ := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε := S.pos
  have hcε : 0 < c * ε := mul_pos hc hε
  have hX : ContDiff ℝ ∞ fun x => M i x 0 := (contDiff_euclidean.1 (M.contDiff i)) 0
  have hposd : ∀ l x, HasDerivAt (fun x => (level M c σ l x - level M c σ j θ) / ε + 5 / 2)
      (deriv (level M c σ l) x / ε) x := fun l x =>
    (((((contDiff_level M c σ l).differentiable (by simp) x).hasDerivAt).sub_const _).div_const
      _).add_const _
  refine ⟨W.lt, fun q => ?_, hσ, fun q hq x hx => ?_, S.folds, fun x hx => ?_, fun y hy => ?_,
    (contDiff_const.mul ((((contDiff_euclidean.1 W.smooth_lower) 0).comp (by fun_prop)).sub
      contDiff_const)).div_const _, (W.smooth_gap.comp (by fun_prop)).div_const _,
    fun x hx => ?_, fun x hx => ?_, ?_, ψ₀.contDiff, fun y => ⟨ψ₀.nonneg, ψ₀.le_one⟩,
    fun y hy => ψ₀.one_of_mem_closedBall (by simpa [hψ₀] using hy), fun φ hφ g x hx => ?_⟩
  · fin_cases q
    · exact (((contDiff_level M c σ j).sub contDiff_const).div_const _).add contDiff_const
    · exact (((contDiff_level M c σ k).sub contDiff_const).div_const _).add contDiff_const
    · exact (contDiff_const.mul (hX.sub contDiff_const)).div_const _
  · fin_cases q
    · show 0 < deriv (fun x => (level M c σ j x - level M c σ j θ) / ε + 5 / 2) x
      rw [(hposd j x).deriv]
      exact div_pos (W.upper x (W.mem_window (q := 0) hx)).2.2.1 hε
    · show 0 < deriv (fun x => (level M c σ k x - level M c σ j θ) / ε + 5 / 2) x
      rw [(hposd k x).deriv]
      exact div_pos (W.lower x (W.mem_window (q := 1) hx)).2.2.1 hε
    · exact absurd rfl hq
  · have hd : HasDerivAt (fun x => σ * (M i x 0 - M j θ 0) / (c * ε))
        (σ * deriv (fun x => M i x 0) x / (c * ε)) x :=
      ((((hX.differentiable (by simp) x).hasDerivAt).sub_const _).const_mul _).div_const _
    show σ * deriv (fun x => σ * (M i x 0 - M j θ 0) / (c * ε)) x < 0
    rw [hd.deriv, ← mul_div_assoc, ← mul_assoc, hσ2, one_mul]
    exact div_neg_of_neg_of_pos (W.moving x (W.mem_window (q := 2) hx)).2.2 hcε
  · show y ∈ uIcc (σ * (M i (lo 2) 0 - M j θ 0) / (c * ε)) (σ * (M i (hi 2) 0 - M j θ 0) / (c * ε))
    have hA : Y ≤ (M i (lo 2) 0 - M j θ 0) / (c * ε) := by
      rw [le_div_iff₀ hcε]
      linarith [S.band.1]
    have hB : (M i (hi 2) 0 - M j θ 0) / (c * ε) ≤ -Y := by
      rw [div_le_iff₀ hcε]
      linarith [S.band.2]
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      exact mem_uIcc.2 (.inr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    · simp only [neg_mul, one_mul, neg_div]
      exact mem_uIcc.2 (.inl ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  · exact div_neg_of_neg_of_pos (W.gap_neg _ (mul_neg_of_pos_of_neg hε (by linarith))) hcε
  · exact div_pos (W.gap_pos _ (mul_pos hε (by linarith))) hcε
  · have hin' : HasDerivAt (fun x : ℝ => ε * (x - 5 / 2)) ε (5 / 2) := by
      simpa using ((hasDerivAt_id (5 / 2 : ℝ)).sub_const (5 / 2)).const_mul ε
    exact lt_of_lt_of_eq (div_pos (mul_pos W.gap_rise hε) hcε)
      ((((W.smooth_gap.differentiable (by simp) 0).hasDerivAt.comp_of_eq (5 / 2) hin'
        (by simp)).div_const (c * ε)).deriv).symm
  · have hx' : |x - 5 / 2| ≤ 12 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₁ := S.base_le x hx'
    have h₂ := abs_bentGap_sub_le S.nonneg (fun x => S.gap_le_seven) hφ g x
    have h₃ := S.gap_le x hx'
    have h₄ := abs_add_le (scaledBase γ' (M j θ 0) c σ ε x) (bentGap (scaledGap E c ε) φ g x)
    have h₅ := abs_sub_abs_le_abs_sub (bentGap (scaledGap E c ε) φ g x) (scaledGap E c ε x)
    have h₆ := S.nonneg
    constructor
    · have : 0 ≤ bendBound C := (abs_nonneg _).trans h₂
      linarith
    · linarith

end IsCrossingWindows

end FloerLinks.Sweep

end
