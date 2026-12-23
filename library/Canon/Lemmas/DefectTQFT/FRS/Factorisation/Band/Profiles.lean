/-
Profiles of radii and angles which bend a thin band under the circle onto a wide one.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Profiles of a bent band

A radius falls with the depth, affinely down to a given value at depth `1` and on to less than a
fifth at depth `5`; the angle `π/2` is carried with growing depth down to given ones, the angles
near `0` and `π` kept.  Cut off, they give smooth bijections of the plane of radii and angles.

## Main definitions

* `DefectTQFT.FRS.BandProfile.radiusAt L t`: the radius at depth `t`, `L` at depth `1`.
* `DefectTQFT.FRS.BandProfile.legWeight b`: how far the leg is turned at each depth.

## Main results

* `DefectTQFT.FRS.BandProfile.exists_pull`: the map of the angles which carries `π/2` to `1/10`.
* `DefectTQFT.FRS.BandProfile.exists_planeBend`: the bijection of radii and angles.
-/

open Set
open scoped ContDiff Topology Real
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch deriv_switch_nonneg)

noncomputable section

namespace DefectTQFT.FRS.BandProfile

/-- A switch is differentiable. -/
theorem hasDerivAt_switch (a b t : ℝ) : HasDerivAt (switch a b) (deriv (switch a b) t) t :=
  ((contDiff_switch a b).differentiable (by simp) t).hasDerivAt

/-- Beyond its window a switch is constant. -/
theorem deriv_switch_of_gt {a b t : ℝ} (hab : a < b) (ht : b < t) : deriv (switch a b) t = 0 := by
  have h : switch a b =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs using switch_of_ge hab hs.le
  rw [h.deriv_eq, deriv_const]

/-- Before its window a switch is constant. -/
theorem deriv_switch_of_lt {a b t : ℝ} (hab : a < b) (ht : t < a) : deriv (switch a b) t = 0 := by
  have h : switch a b =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs using switch_of_le hab hs.le
  rw [h.deriv_eq, deriv_const]

/-- A positive falling function which is `1 - x` up to `0`. -/
def decay (x : ℝ) : ℝ := (1 - switch 0 (1 / 2) x) * (1 - x) + switch 0 (1 / 2) x * Real.exp (-2 * x)

theorem contDiff_decay : ContDiff ℝ ∞ decay :=
  ((contDiff_const.sub (contDiff_switch _ _)).mul (contDiff_const.sub contDiff_id)).add
    ((contDiff_switch _ _).mul (contDiff_const.mul contDiff_id).exp)

theorem decay_of_nonpos {x : ℝ} (h : x ≤ 0) : decay x = 1 - x := by
  rw [decay, switch_of_le (show (0 : ℝ) < 1 / 2 by norm_num) h]
  ring

theorem decay_pos (x : ℝ) : 0 < decay x := by
  rcases lt_or_ge x (1 / 2) with h | h
  · have h0 := switch_nonneg 0 (1 / 2) x
    have h1 := switch_le_one 0 (1 / 2) x
    rcases le_or_gt (switch 0 (1 / 2) x) (1 / 2) with hs | hs
    · have : 0 < (1 - switch 0 (1 / 2) x) * (1 - x) := mul_pos (by linarith) (by linarith)
      have := mul_nonneg h0 (Real.exp_pos (-2 * x)).le
      rw [decay]; linarith
    · have : 0 < switch 0 (1 / 2) x * Real.exp (-2 * x) := mul_pos (by linarith) (Real.exp_pos _)
      have : 0 ≤ (1 - switch 0 (1 / 2) x) * (1 - x) := mul_nonneg (by linarith) (by linarith)
      rw [decay]; linarith
  · rw [decay, switch_of_ge (show (0 : ℝ) < 1 / 2 by norm_num) h, sub_self, zero_mul, zero_add,
      one_mul]
    exact Real.exp_pos _

/-- The exponential is below the line on the window. -/
theorem exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith)
  have he : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  have hx : 2 * x ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hx), Real.exp_pos (2 * x),
    mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 - x by linarith)]

theorem exists_hasDerivAt_decay (x : ℝ) : ∃ e < (0 : ℝ), HasDerivAt decay e x := by
  have hs := hasDerivAt_switch 0 (1 / 2) x
  have he : HasDerivAt (fun y : ℝ => Real.exp (-2 * y)) (Real.exp (-2 * x) * (-2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (-2)).exp
  have h : HasDerivAt decay ((0 - deriv (switch 0 (1 / 2)) x) * (1 - x) +
      (1 - switch 0 (1 / 2) x) * (0 - 1) + (deriv (switch 0 (1 / 2)) x * Real.exp (-2 * x) +
        switch 0 (1 / 2) x * (Real.exp (-2 * x) * (-2 * 1)))) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub hs).mul
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).add (hs.mul he)
  refine ⟨_, ?_, h⟩
  have hwin : 0 ≤ deriv (switch 0 (1 / 2)) x * (1 - x - Real.exp (-2 * x)) := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [deriv_switch_of_lt (show (0 : ℝ) < 1 / 2 by norm_num) hx, zero_mul]
    rcases lt_or_ge (1 / 2) x with hx' | hx'
    · rw [deriv_switch_of_gt (show (0 : ℝ) < 1 / 2 by norm_num) hx', zero_mul]
    exact mul_nonneg (deriv_switch_nonneg (by norm_num) x)
      (sub_nonneg.2 (exp_le_one_sub hx hx'))
  have h0 := switch_nonneg 0 (1 / 2) x
  have h1 := switch_le_one 0 (1 / 2) x
  rcases le_or_gt (switch 0 (1 / 2) x) (1 / 2) with hs' | hs'
  · nlinarith [mul_nonneg h0 (Real.exp_pos (-2 * x)).le]
  · nlinarith [mul_pos (show (0 : ℝ) < switch 0 (1 / 2) x by linarith) (Real.exp_pos (-2 * x))]

/-- The radius at depth `t`: affine down to `L` at depth `1`, then falling below a fifth, never
below `4/25`. -/
def radiusAt (L t : ℝ) : ℝ :=
  4 / 25 + (L - 4 / 25) * decay ((t - 1) * ((1 - L) / (L - 4 / 25))) *
    (1 - 24 / 25 * switch 1 5 t)

variable {L : ℝ}

theorem radiusAt_of_le (hL : L ∈ Ioo (4 / 25 : ℝ) 1) {t : ℝ} (ht : t ≤ 1) :
    radiusAt L t = 1 - t * (1 - L) := by
  have hm : 0 < L - 4 / 25 := sub_pos.2 hL.1
  have hc : 0 ≤ (1 - L) / (L - 4 / 25) := div_nonneg (by linarith [hL.2]) hm.le
  rw [radiusAt, decay_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc),
    switch_of_le (by norm_num) ht, mul_zero, sub_zero, mul_one, mul_sub, mul_one, mul_comm (t - 1),
    ← mul_assoc, mul_div_cancel₀ _ hm.ne']
  ring

theorem lt_radiusAt (hL : L ∈ Ioo (4 / 25 : ℝ) 1) (t : ℝ) : 4 / 25 < radiusAt L t :=
  lt_add_of_pos_right _ (mul_pos (mul_pos (sub_pos.2 hL.1) (decay_pos _))
    (by linarith [switch_le_one 1 5 t]))

theorem radiusAt_pos (hL : L ∈ Ioo (4 / 25 : ℝ) 1) (t : ℝ) : 0 < radiusAt L t :=
  (show (0 : ℝ) < 4 / 25 by norm_num).trans (lt_radiusAt hL t)

theorem exists_hasDerivAt_radiusAt (hL : L ∈ Ioo (4 / 25 : ℝ) 1) (t : ℝ) :
    ∃ e < (0 : ℝ), HasDerivAt (radiusAt L) e t := by
  have hm : 0 < L - 4 / 25 := sub_pos.2 hL.1
  set c := (1 - L) / (L - 4 / 25) with hcdef
  have hc : 0 < c := div_pos (by linarith [hL.2]) hm
  obtain ⟨e, he, hd⟩ := exists_hasDerivAt_decay ((t - 1) * c)
  have h1 : HasDerivAt (fun s => decay ((s - 1) * c)) (e * (1 * c)) t :=
    HasDerivAt.comp (h₂ := decay) t hd (((hasDerivAt_id t).sub_const 1).mul_const _)
  have h2 : HasDerivAt (fun s => 1 - 24 / 25 * switch 1 5 s)
      (-(24 / 25 * deriv (switch 1 5) t)) t :=
    ((hasDerivAt_switch 1 5 t).const_mul _).const_sub _
  refine ⟨_, ?_, ((h1.const_mul (L - 4 / 25)).mul h2).const_add (4 / 25)⟩
  have hD : 0 < 1 - 24 / 25 * switch 1 5 t := by linarith [switch_le_one 1 5 t]
  have ha : (L - 4 / 25) * (e * (1 * c)) * (1 - 24 / 25 * switch 1 5 t) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm
      (mul_neg_of_neg_of_pos he (by linarith))) hD
  have hb : 0 ≤ (L - 4 / 25) * decay ((t - 1) * c) * (24 / 25 * deriv (switch 1 5) t) :=
    mul_nonneg (mul_pos hm (decay_pos _)).le
      (mul_nonneg (by norm_num) (deriv_switch_nonneg (by norm_num) t))
  linarith

theorem strictAnti_radiusAt (hL : L ∈ Ioo (4 / 25 : ℝ) 1) : StrictAnti (radiusAt L) :=
  strictAnti_of_deriv_neg fun t => by
    obtain ⟨e, he, hd⟩ := exists_hasDerivAt_radiusAt hL t
    rwa [hd.deriv]

theorem radiusAt_five (hL : L ∈ Ioo (4 / 25 : ℝ) 1) : radiusAt L 5 ≤ 1 / 5 := by
  have hm : 0 < L - 4 / 25 := sub_pos.2 hL.1
  have hx : 0 ≤ (5 - 1) * ((1 - L) / (L - 4 / 25)) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith [hL.2]) hm.le)
  have hd : decay ((5 - 1) * ((1 - L) / (L - 4 / 25))) ≤ 1 := by
    have hanti : StrictAnti decay := strictAnti_of_deriv_neg fun x => by
      obtain ⟨e, he, hd⟩ := exists_hasDerivAt_decay x
      rwa [hd.deriv]
    have h0 := hanti.antitone hx
    rwa [decay_of_nonpos le_rfl, sub_zero] at h0
  have h1 : (L - 4 / 25) * decay ((5 - 1) * ((1 - L) / (L - 4 / 25))) ≤ 1 :=
    mul_le_one₀ (by linarith [hL.2]) (decay_pos _).le hd
  rw [radiusAt, switch_of_ge (by norm_num) le_rfl]
  linarith

theorem contDiff_radiusAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r τ : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hr0 : ∀ x, r x - 4 / 25 ≠ 0) (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun x => radiusAt (r x) (τ x) :=
  contDiff_const.add (((hr.sub contDiff_const).mul (contDiff_decay.comp
    ((hτ.sub contDiff_const).mul
      ((contDiff_const.sub hr).div (hr.sub contDiff_const) hr0)))).mul
    (contDiff_const.sub (contDiff_const.mul ((contDiff_switch 1 5).comp hτ))))

/-- **The pull.**  The line has an increasing map which fixes what is outside
`(1/200, π - 1/200)` and carries `π/2` to `1/10`. -/
theorem exists_pull : ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ φ, 0 < deriv Ψ φ) ∧
    (∀ φ, φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → Ψ φ = φ) ∧ Ψ (π / 2) = 1 / 10 := by
  have hπ2 := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  set ℓ : ℝ → ℝ := fun φ => 1 / 10 + (φ - π / 2) / 100 with hℓ
  have hℓs : ContDiff ℝ ∞ ℓ := by rw [hℓ]; fun_prop
  have hℓd : ∀ φ, 0 < deriv ℓ φ := fun φ => by
    have h : HasDerivAt ℓ (1 / 100) φ := by
      have h' := (((hasDerivAt_id φ).sub_const (π / 2)).div_const 100).const_add (1 / 10)
      exact h'
    rw [h.deriv]; norm_num
  obtain ⟨Ψ₁, hΨ₁, hd₁, hlo, hhi⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show (1 / 200 : ℝ) < 1 / 100 by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) contDiffOn_id hℓs.contDiffOn (fun _ _ => by simp) (fun φ _ => hℓd φ)
    (fun φ hφ => by
      show φ ≤ 1 / 10 + (φ - π / 2) / 100
      linarith [hφ.2])
  obtain ⟨Ψ, hΨ, hd, hlo', hhi'⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show π - 1 / 100 < π - 1 / 200 by linarith) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hΨ₁.contDiffOn contDiffOn_id (fun φ _ => hd₁ φ) (fun _ _ => by simp)
    (fun φ hφ => by
      rw [hhi φ (by linarith [hφ.1])]
      show 1 / 10 + (φ - π / 2) / 100 ≤ φ
      linarith [hφ.1])
  refine ⟨Ψ, hΨ, hd, fun φ hφ => ?_, ?_⟩
  · rcases le_or_gt φ (1 / 200) with h | h
    · exact (hlo' φ (by linarith)).trans (hlo φ h)
    · exact hhi' φ (not_lt.1 fun h' => hφ ⟨h, h'⟩)
  · rw [hlo' _ (by linarith), hhi _ (by linarith)]
    show 1 / 10 + (π / 2 - π / 2) / 100 = 1 / 10
    ring

/-- The slope at which the leg stands at a depth. -/
def legSlope (b : Bool) (t : ℝ) : ℝ :=
  if b then 3 / 4
  else 7 / 50 + switch (13 / 20) (2 / 3) t * (3 / 4 - 5 / 3 * (1 - t) - 7 / 50)

/-- How far the pull is applied at a depth. -/
def legWeight (b : Bool) (t : ℝ) : ℝ :=
  switch (1 / 4) (1 / 2) t * ((π / 2 - Real.arctan (legSlope b t)) / (π / 2 - 1 / 10))

theorem contDiff_legWeight (b : Bool) : ContDiff ℝ ∞ (legWeight b) := by
  have h : ContDiff ℝ ∞ (legSlope b) := by
    cases b
    · exact contDiff_const.add ((contDiff_switch _ _).mul
        ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub
          contDiff_const))
    · exact contDiff_const
  exact (contDiff_switch _ _).mul ((contDiff_const.sub (Real.contDiff_arctan.comp h)).div_const _)

theorem le_legSlope (b : Bool) (t : ℝ) : 7 / 50 ≤ legSlope b t := by
  cases b
  · rcases le_or_gt t (13 / 20) with h | h
    · simp [legSlope, switch_of_le (show (13 / 20 : ℝ) < 2 / 3 by norm_num) h]
    · have h' : 0 ≤ switch (13 / 20) (2 / 3) t * (3 / 4 - 5 / 3 * (1 - t) - 7 / 50) :=
        mul_nonneg (switch_nonneg _ _ t) (by linarith)
      simp only [legSlope, Bool.false_eq_true, if_false]
      linarith
  · norm_num [legSlope]

theorem one_tenth_le_arctan {p : ℝ} (hp : 7 / 50 ≤ p) : 1 / 10 ≤ Real.arctan p := by
  have hπ := Real.two_le_pi
  have ht : Real.tan (1 / 10) ≤ 7 / 50 := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := 1 / 10)
    have hs := Real.sin_le (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by norm_num at hc; linarith)]
    norm_num at hc
    linarith
  calc (1 / 10 : ℝ) = Real.arctan (Real.tan (1 / 10)) :=
        (Real.arctan_tan (by linarith) (by linarith)).symm
    _ ≤ Real.arctan p := Real.arctan_strictMono.monotone (ht.trans hp)

theorem legWeight_mem (b : Bool) (t : ℝ) : legWeight b t ∈ Icc (0 : ℝ) 1 := by
  have hπ := Real.two_le_pi
  have h1 := one_tenth_le_arctan (le_legSlope b t)
  have h2 := Real.arctan_lt_pi_div_two (legSlope b t)
  have hq : (π / 2 - Real.arctan (legSlope b t)) / (π / 2 - 1 / 10) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  exact ⟨mul_nonneg (switch_nonneg _ _ t) hq.1,
    mul_le_one₀ (switch_le_one _ _ t) hq.1 hq.2⟩

/-- Where the pull carries `π/2` with the weight of a depth. -/
theorem pull_legWeight (b : Bool) (t : ℝ) :
    π / 2 + legWeight b t * (1 / 10 - π / 2) =
      π / 2 - switch (1 / 4) (1 / 2) t * (π / 2 - Real.arctan (legSlope b t)) := by
  have hπ := Real.two_le_pi
  have h : π / 2 - 1 / 10 ≠ 0 := by linarith
  rw [legWeight, mul_assoc, show (1 / 10 : ℝ) - π / 2 = -(π / 2 - 1 / 10) by ring, mul_neg,
    div_mul_cancel₀ _ h]
  ring

/-- A smooth map with positive slope which fixes what is outside an interval is onto. -/
theorem surjective_of_fixed {f : ℝ → ℝ} (hf : Continuous f) {lo hi : ℝ} (hlh : lo ≤ hi)
    (h : ∀ x, x ∉ Ioo lo hi → f x = x) : Function.Surjective f := fun y => by
  by_cases hy : y ∈ Ioo lo hi
  · obtain ⟨x, -, hx⟩ := intermediate_value_Icc hlh hf.continuousOn
      (show y ∈ Icc (f lo) (f hi) by
        rw [h lo fun e => lt_irrefl _ e.1, h hi fun e => lt_irrefl _ e.2]
        exact Ioo_subset_Icc_self hy)
    exact ⟨x, hx⟩
  · exact ⟨y, h y hy⟩

variable {r : ℝ → ℝ} {κ : ℝ}

/-- The turn of the angles by a map `Ψ`, applied with the weight of the depth near radius `1`. -/
theorem exists_angleTurn {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨd : ∀ φ, 0 < deriv Ψ φ)
    (hΨi : ∀ φ, φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → Ψ φ = φ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw01 : ∀ t, w t ∈ Icc (0 : ℝ) 1) (κ : ℝ) :
    ∃ A G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ G ∧
      (∀ ρ φ, G (ρ, A (ρ, φ)) = φ) ∧ (∀ ρ φ, A (ρ, G (ρ, φ)) = φ) ∧
      (∀ ρ, Monotone fun φ => A (ρ, φ)) ∧
      (∀ ρ φ, ρ ≤ 1 / 2 ∨ φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → A (ρ, φ) = φ) ∧
      ∀ ρ φ, 17 / 20 ≤ ρ → A (ρ, φ) = φ + w ((1 - ρ) / κ) * (Ψ φ - φ) := by
  have hπ := Real.two_le_pi
  have hhalf : (1 / 2 : ℝ) < 17 / 20 := by norm_num
  set v : ℝ → ℝ := fun ρ => switch (1 / 2) (17 / 20) ρ * w ((1 - ρ) / κ) with hv
  have hv01 : ∀ ρ, v ρ ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨mul_nonneg (switch_nonneg _ _ ρ) (hw01 _).1,
      mul_le_one₀ (switch_le_one _ _ ρ) (hw01 _).1 (hw01 _).2⟩
  set A : ℝ × ℝ → ℝ := fun q => q.2 + v q.1 * (Ψ q.2 - q.2) with hA
  have hvs : ContDiff ℝ ∞ v :=
    (contDiff_switch _ _).mul (hw.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hAs : ContDiff ℝ ∞ A :=
    contDiff_snd.add ((hvs.comp contDiff_fst).mul ((hΨ.comp contDiff_snd).sub contDiff_snd))
  have hAd : ∀ ρ φ, 0 < deriv (fun u => A (ρ, u)) φ := fun ρ φ => by
    have h : HasDerivAt (fun u => A (ρ, u)) (1 + v ρ * (deriv Ψ φ - 1)) φ :=
      (hasDerivAt_id φ).add (((hΨ.differentiable (by simp) φ).hasDerivAt.sub
        (hasDerivAt_id φ)).const_mul (v ρ))
    rw [h.deriv]
    rcases le_or_gt (v ρ) (1 / 2) with hh | hh
    · nlinarith [hΨd φ, (hv01 ρ).1]
    · nlinarith [hΨd φ, (hv01 ρ).2]
  have hfix : ∀ ρ φ, ρ ≤ 1 / 2 ∨ φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → A (ρ, φ) = φ :=
    fun ρ φ h => by
      rcases h with h | h
      · simp only [hA, hv, switch_of_le hhalf h, zero_mul, add_zero]
      · simp only [hA, hΨi φ h, sub_self, mul_zero, add_zero]
  obtain ⟨G, hG, hG1, hG2⟩ := Real.exists_contDiff_fibrewise_inverse hAs hAd fun ρ =>
    surjective_of_fixed (hAs.continuous.comp (continuous_const.prodMk continuous_id))
      (show (1 / 200 : ℝ) ≤ π - 1 / 200 by linarith) fun φ h => hfix ρ φ (Or.inr h)
  exact ⟨A, G, hAs, hG, hG1, hG2, fun ρ => (strictMono_of_deriv_pos (hAd ρ)).monotone, hfix,
    fun ρ φ h => by simp only [hA, hv, switch_of_ge hhalf h, one_mul]⟩

/-- The squeeze of the radii by the amount `χ` of the angle. -/
theorem exists_radiusSqueeze (hr : ContDiff ℝ ∞ r) (hr01 : ∀ φ, r φ ∈ Ioo (4 / 25 : ℝ) 1)
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 50)) {χ : ℝ → ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ ψ, χ ψ ∈ Icc (0 : ℝ) 1) :
    ∃ (H G : ℝ × ℝ → ℝ) (a : ℝ → ℝ), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧
      (∀ ψ ρ, G (ψ, H (ψ, ρ)) = ρ) ∧ (∀ ψ ρ, H (ψ, G (ψ, ρ)) = ρ) ∧
      (∀ ψ, StrictMono fun ρ => H (ψ, ρ)) ∧ (∀ ψ, H (ψ, 1) = 1) ∧
      Continuous a ∧ (∀ ψ, 0 < a ψ) ∧ (∀ ψ ρ, χ ψ = 0 ∨ ρ ≤ a ψ → H (ψ, ρ) = ρ) ∧
      (∀ ψ ρ, χ ψ = 1 → 1 / 2 ≤ ρ → H (ψ, ρ) = radiusAt (r ψ) ((1 - ρ) / κ)) ∧
      ∀ ψ ρ, 1 / 2 ≤ ρ → 4 / 25 ≤ H (ψ, ρ) := by
  have hr0 : ∀ φ, r φ - 4 / 25 ≠ 0 := fun φ => (sub_pos.2 (hr01 φ).1).ne'
  set a : ℝ → ℝ := fun ψ => radiusAt (r ψ) (1 / κ) / 4 with ha
  have ha0 : ∀ ψ, 0 < a ψ := fun ψ => div_pos (radiusAt_pos (hr01 ψ) _) (by norm_num)
  have hlt : ∀ ψ, a ψ < 2 * a ψ := fun ψ => by linarith [ha0 ψ]
  have has : ContDiff ℝ ∞ a := (contDiff_radiusAt hr hr0 contDiff_const).div_const _
  set H : ℝ × ℝ → ℝ := fun q => q.2 + χ q.1 * switch (a q.1) (2 * a q.1) q.2 *
    (radiusAt (r q.1) ((1 - q.2) / κ) - q.2) with hH
  have hsw : ContDiff ℝ ∞ fun q : ℝ × ℝ => switch (a q.1) (2 * a q.1) q.2 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_snd.sub (has.comp contDiff_fst)).div
        ((contDiff_const.mul (has.comp contDiff_fst)).sub (has.comp contDiff_fst))
        fun q => (sub_pos.2 (hlt q.1)).ne')
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_snd.add (((hχs.comp contDiff_fst).mul hsw).mul
      ((contDiff_radiusAt (hr.comp contDiff_fst) (fun q => hr0 q.1)
        ((contDiff_const.sub contDiff_snd).div_const _)).sub contDiff_snd))
  have hB1 : ∀ ψ, 4 * a ψ < 1 := fun ψ => by
    have h := strictAnti_radiusAt (hr01 ψ) (show (0 : ℝ) < 1 / κ from div_pos one_pos hκ.1)
    rw [radiusAt_of_le (hr01 ψ) zero_le_one, zero_mul, sub_zero] at h
    simp only [ha]
    linarith
  have hHd : ∀ ψ ρ, 0 < deriv (fun u => H (ψ, u)) ρ := fun ψ ρ => by
    obtain ⟨e, he, hd⟩ := exists_hasDerivAt_radiusAt (hr01 ψ) ((1 - ρ) / κ)
    have h1 : HasDerivAt (fun u => radiusAt (r ψ) ((1 - u) / κ)) (e * (-1 / κ)) ρ :=
      HasDerivAt.comp (h₂ := radiusAt (r ψ)) ρ hd
        (((hasDerivAt_id ρ).const_sub 1).div_const κ)
    have h : HasDerivAt (fun u => u + χ ψ * switch (a ψ) (2 * a ψ) u *
        (radiusAt (r ψ) ((1 - u) / κ) - u))
        (1 + (χ ψ * deriv (switch (a ψ) (2 * a ψ)) ρ * (radiusAt (r ψ) ((1 - ρ) / κ) - ρ) +
          χ ψ * switch (a ψ) (2 * a ψ) ρ * (e * (-1 / κ) - 1))) ρ :=
      (hasDerivAt_id ρ).add
        (((hasDerivAt_switch (a ψ) (2 * a ψ) ρ).const_mul (χ ψ)).mul (h1.sub (hasDerivAt_id ρ)))
    rw [show deriv (fun u => H (ψ, u)) ρ = _ from h.deriv]
    have hpos : 0 < e * (-1 / κ) :=
      mul_pos_of_neg_of_neg he (div_neg_of_neg_of_pos (by norm_num) hκ.1)
    have hwin : 0 ≤ χ ψ * deriv (switch (a ψ) (2 * a ψ)) ρ *
        (radiusAt (r ψ) ((1 - ρ) / κ) - ρ) := by
      rcases lt_or_ge (2 * a ψ) ρ with hρ | hρ
      · rw [deriv_switch_of_gt (hlt ψ) hρ, mul_zero, zero_mul]
      refine mul_nonneg (mul_nonneg (hχ01 ψ).1 (deriv_switch_nonneg (hlt ψ) ρ)) ?_
      rcases lt_or_ge ρ 0 with hρ0 | hρ0
      · linarith [radiusAt_pos (hr01 ψ) ((1 - ρ) / κ)]
      · have h4 := (strictAnti_radiusAt (hr01 ψ)).antitone
          ((div_le_div_iff_of_pos_right hκ.1).2 (show 1 - ρ ≤ 1 by linarith))
        have h5 : radiusAt (r ψ) (1 / κ) = 4 * a ψ := by simp only [ha]; ring
        linarith [ha0 ψ]
    have hθ0 := mul_nonneg (hχ01 ψ).1 (switch_nonneg (a ψ) (2 * a ψ) ρ)
    rcases le_or_gt (χ ψ * switch (a ψ) (2 * a ψ) ρ) (1 / 2) with hh | hh
    · nlinarith [mul_nonneg hθ0 hpos.le]
    · have hθ1 : χ ψ * switch (a ψ) (2 * a ψ) ρ ≤ 1 :=
        mul_le_one₀ (hχ01 ψ).2 (switch_nonneg _ _ ρ) (switch_le_one _ _ ρ)
      nlinarith [mul_pos (show (0 : ℝ) < χ ψ * switch (a ψ) (2 * a ψ) ρ by linarith) hpos]
  have hlow : ∀ ψ ρ, χ ψ = 0 ∨ ρ ≤ a ψ → H (ψ, ρ) = ρ := fun ψ ρ h => by
    rcases h with h | h
    · simp only [hH, h, zero_mul, add_zero]
    · simp only [hH, switch_of_le (hlt ψ) h, mul_zero, zero_mul, add_zero]
  have htop : ∀ ψ ρ, 1 / 2 ≤ ρ →
      H (ψ, ρ) = ρ + χ ψ * (radiusAt (r ψ) ((1 - ρ) / κ) - ρ) := fun ψ ρ hρ => by
    have h2 : 2 * a ψ ≤ ρ := by linarith [hB1 ψ, ha0 ψ]
    simp only [hH, switch_of_ge (hlt ψ) h2, mul_one]
  have hhigh : ∀ ψ ρ, 1 ≤ ρ →
      H (ψ, ρ) = 1 + (ρ - 1) * (1 - χ ψ + χ ψ * ((1 - r ψ) / κ)) := fun ψ ρ hρ => by
    have h : (1 - ρ) / κ ≤ 1 :=
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.1.le).trans zero_le_one
    rw [htop ψ ρ (by linarith), radiusAt_of_le (hr01 ψ) h]
    field_simp [hκ.1.ne']
    ring
  have hone : ∀ ψ, H (ψ, 1) = 1 := fun ψ => by rw [hhigh ψ 1 le_rfl]; ring
  have hsurj : ∀ ψ, Function.Surjective fun u => H (ψ, u) := fun ψ y => by
    rcases le_or_gt y (a ψ) with hy | hy
    · exact ⟨y, hlow ψ y (Or.inr hy)⟩
    set s := 1 - χ ψ + χ ψ * ((1 - r ψ) / κ) with hs
    have hs0 : 0 < s := by
      have h1 : 0 < (1 - r ψ) / κ := div_pos (by linarith [(hr01 ψ).2]) hκ.1
      rcases eq_or_lt_of_le (hχ01 ψ).1 with hc | hc
      · simp [hs, ← hc]
      · have := mul_pos hc h1
        linarith [(hχ01 ψ).2]
    have hk : 0 ≤ (max y 1 - 1) / s := div_nonneg (by linarith [le_max_right y 1]) hs0.le
    have hhi : H (ψ, 1 + (max y 1 - 1) / s) = max y 1 := by
      rw [hhigh ψ _ (by linarith), ← hs, add_sub_cancel_left, div_mul_cancel₀ _ hs0.ne']
      ring
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc
      (show a ψ ≤ 1 + (max y 1 - 1) / s by linarith [hB1 ψ, ha0 ψ])
      (hHs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show y ∈ Icc (H (ψ, a ψ)) (H (ψ, 1 + (max y 1 - 1) / s)) by
        rw [hlow ψ _ (Or.inr le_rfl), hhi]
        exact ⟨hy.le, le_max_left y 1⟩)
    exact ⟨u, hu⟩
  obtain ⟨G, hG, hG1, hG2⟩ := Real.exists_contDiff_fibrewise_inverse hHs hHd hsurj
  refine ⟨H, G, a, hHs, hG, hG1, hG2, fun ψ => strictMono_of_deriv_pos (hHd ψ), hone,
    has.continuous, ha0, hlow,
    fun ψ ρ h1 h2 => (by rw [htop ψ ρ h2, h1]; ring), fun ψ ρ h2 => ?_⟩
  have hB := lt_radiusAt (hr01 ψ) ((1 - ρ) / κ)
  obtain ⟨h0, h1⟩ := hχ01 ψ
  rw [htop ψ ρ h2]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hB.le),
    mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ ρ - 4 / 25 by linarith)]

/-- **The bend of radii and angles.**  Near radius `1` it is the turn of the angle followed by the
radius of the depth; it fixes small radii and the angles away from those of a half turn, and
leaves radii from `1/2` on above `4/25`. -/
theorem exists_planeBend (hr : ContDiff ℝ ∞ r) (hr01 : ∀ φ, r φ ∈ Ioo (4 / 25 : ℝ) 1)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 200)) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 50))
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨd : ∀ φ, 0 < deriv Ψ φ)
    (hΨi : ∀ φ, φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → Ψ φ = φ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw01 : ∀ t, w t ∈ Icc (0 : ℝ) 1) :
    ∃ P Q : ℝ × ℝ → ℝ × ℝ, ∃ c > (0 : ℝ), ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧
      (∀ q, Q (P q) = q) ∧ (∀ q, P (Q q) = q) ∧
      (∀ q : ℝ × ℝ, q.1 ≤ c ∨ q.2 ∉ Ioo (-(δ / 2)) (π + δ / 2) → P q = q) ∧
      (∀ q : ℝ × ℝ, (P q).1 ≤ 1 ↔ q.1 ≤ 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 5, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4),
        P (1 - κ * t, φ) = (radiusAt (r (φ + w t * (Ψ φ - φ))) t, φ + w t * (Ψ φ - φ))) ∧
      ∀ ρ φ, 1 / 2 ≤ ρ → φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) →
        4 / 25 ≤ (P (ρ, φ)).1 ∧ (P (ρ, φ)).2 = φ := by
  have hπ' := Real.pi_le_four
  obtain ⟨A, GA, hAs, hGA, hGA1, hGA2, hAm, hAfix, hAtop⟩ :=
    exists_angleTurn hΨ hΨd hΨi hw hw01 κ
  set χ : ℝ → ℝ := fun ψ =>
    switch (-(δ / 2)) (-(δ / 4)) ψ * (1 - switch (π + δ / 4) (π + δ / 2) ψ) with hχ
  have hl : -(δ / 2) < -(δ / 4) := by linarith [hδ.1]
  have hh : π + δ / 4 < π + δ / 2 := by linarith [hδ.1]
  have hχ01 : ∀ ψ, χ ψ ∈ Icc (0 : ℝ) 1 := fun ψ =>
    ⟨mul_nonneg (switch_nonneg _ _ ψ) (sub_nonneg.2 (switch_le_one _ _ ψ)),
      mul_le_one₀ (switch_le_one _ _ ψ) (sub_nonneg.2 (switch_le_one _ _ ψ))
        (by linarith [switch_nonneg (π + δ / 4) (π + δ / 2) ψ])⟩
  have hχ0 : ∀ ψ, ψ ∉ Ioo (-(δ / 2)) (π + δ / 2) → χ ψ = 0 := fun ψ h => by
    rcases not_and_or.1 h with h | h
    · simp only [hχ, switch_of_le hl (not_lt.1 h), zero_mul]
    · simp only [hχ, switch_of_ge hh (not_lt.1 h), sub_self, mul_zero]
  have hχ1 : ∀ ψ, -(δ / 4) ≤ ψ → ψ ≤ π + δ / 4 → χ ψ = 1 := fun ψ h h' => by
    simp only [hχ, switch_of_ge hl h, switch_of_le hh h', sub_zero, mul_one]
  obtain ⟨H, GH, a, hHs, hGH, hGH1, hGH2, hHm, hone, hac, ha0, hlow, htop, hbound⟩ :=
    exists_radiusSqueeze hr hr01 hκ ((contDiff_switch _ _).mul
      (contDiff_const.sub (contDiff_switch _ _))) hχ01
  obtain ⟨ψ₀, -, hψ₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 5)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hac.continuousOn
  have hP1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => GH (q.2, q.1) :=
    hGH.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨fun q => (H (A q, q.1), A q), fun q => (GH (q.2, q.1), GA (GH (q.2, q.1), q.2)),
    min (1 / 2) (a ψ₀), lt_min (by norm_num) (ha0 ψ₀),
    (hHs.comp (hAs.prodMk contDiff_fst)).prodMk hAs,
    hP1.prodMk (hGA.comp (hP1.prodMk contDiff_snd)),
    fun q => ?_, fun q => ?_, fun q hq => ?_, fun q => ?_, fun t ht φ hφ => ?_,
    fun ρ φ hρ hφ => ⟨hbound _ _ hρ, hAfix ρ φ (Or.inr hφ)⟩⟩
  · refine Prod.ext (hGH1 _ _) ?_
    show GA (GH (A q, H (A q, q.1)), A q) = q.2
    rw [hGH1]
    exact hGA1 q.1 q.2
  · show (H (A (GH (q.2, q.1), GA (GH (q.2, q.1), q.2)), GH (q.2, q.1)),
      A (GH (q.2, q.1), GA (GH (q.2, q.1), q.2))) = q
    rw [hGA2, hGH2]
  · have hAq : A q = q.2 := hAfix q.1 q.2 <| by
      rcases hq with h | h
      · exact Or.inl (h.trans (min_le_left _ _))
      · exact Or.inr fun h' => h ⟨by linarith [h'.1, hδ.1], by linarith [h'.2, hδ.1]⟩
    refine Prod.ext ?_ hAq
    show H (A q, q.1) = q.1
    rw [hAq]
    refine hlow _ _ ?_
    by_cases hm : q.2 ∈ Ioo (-(δ / 2)) (π + δ / 2)
    · rcases hq with h | h
      · exact Or.inr ((h.trans (min_le_right _ _)).trans
          (hψ₀ ⟨by linarith [hm.1, hδ.2], by linarith [hm.2, hδ.2]⟩))
      · exact absurd hm h
    · exact Or.inl (hχ0 _ hm)
  · show H (A q, q.1) ≤ 1 ↔ q.1 ≤ 1
    conv_lhs => rw [← hone (A q)]
    exact (hHm (A q)).le_iff_le
  · have hρ : 9 / 10 ≤ 1 - κ * t := by nlinarith [ht.1, ht.2, hκ.1, hκ.2]
    have hdepth : (1 - (1 - κ * t)) / κ = t := by
      rw [sub_sub_cancel, mul_comm, mul_div_cancel_right₀ _ hκ.1.ne']
    have hAφ : A (1 - κ * t, φ) = φ + w t * (Ψ φ - φ) := by
      rw [hAtop _ _ (by linarith), hdepth]
    refine Prod.ext ?_ hAφ
    show H (A (1 - κ * t, φ), 1 - κ * t) = _
    have hlo := hAm (1 - κ * t) hφ.1
    have hhi := hAm (1 - κ * t) hφ.2
    dsimp only at hlo hhi
    rw [hAfix _ (-δ / 4) (Or.inr fun h => by linarith [h.1, hδ.1])] at hlo
    rw [hAfix _ (π + δ / 4) (Or.inr fun h => by linarith [h.2, hδ.1])] at hhi
    rw [htop _ _ (hχ1 _ (by linarith) hhi) (by linarith), hdepth, hAφ]

end DefectTQFT.FRS.BandProfile

end
