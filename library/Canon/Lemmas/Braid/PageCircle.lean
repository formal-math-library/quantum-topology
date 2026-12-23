import Canon.Lemmas.Braid.PageGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Subpath

/-!
# The circle around a removed point of the page of a closed braid

The page of a closed braid on `n` strands is a half-plane without the points `0, …, n - 1`
(`Braid.Straighten.page`), and the classes of its loops are computed by a crossing function
(`Braid.Straighten.exists_page_cocycle`).  This file computes the crossing function on the small
circle around one removed point: the circle of radius `δ` about the point `k`, run through
counterclockwise from the point below `k` (`Braid.Straighten.slotCircle`), lies in the page for
`0 < δ ≤ 1 / 8` (`Braid.Straighten.slotCircle_mem_page`) and every crossing function has the
value `x_k` on it (`Braid.Straighten.cocycle_slotCircle`).  The circle is cut at the parameters
`3 / 8` and `5 / 8`: the first and the last arc avoid the rays that go up from the removed
points, and the middle arc crosses the ray of `k` from the right to the left inside the strip
around it.
-/

open Set MulOpposite unitInterval

namespace Braid.Straighten

variable {n : ℕ}

/-- The circle of radius `δ` about the point `k`, run through counterclockwise from the point
below `k`. -/
noncomputable def slotCircle (k : ℕ) (δ : ℝ) :
    Path ((k : ℂ) - δ * Complex.I) ((k : ℂ) - δ * Complex.I) where
  toFun t := (k : ℂ) - δ * Complex.I * Complex.exp (2 * Real.pi * t * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The point of the circle at the parameter `t`. -/
theorem slotCircle_apply (k : ℕ) (δ : ℝ) (t : I) :
    slotCircle k δ t = (k : ℂ) - δ * Complex.I * Complex.exp (2 * Real.pi * t * Complex.I) :=
  rfl

/-- The real part of a point of the circle. -/
theorem re_slotCircle (k : ℕ) (δ : ℝ) (t : I) :
    (slotCircle k δ t).re = k + δ * Real.sin (2 * Real.pi * t) := by
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [slotCircle_apply, h]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The imaginary part of a point of the circle. -/
theorem im_slotCircle (k : ℕ) (δ : ℝ) (t : I) :
    (slotCircle k δ t).im = -(δ * Real.cos (2 * Real.pi * t)) := by
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [slotCircle_apply, h]
  simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The real part of a point of a small circle about `k` differs from `k` by at most the
radius. -/
theorem abs_re_slotCircle_sub_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (t : I) :
    |(slotCircle k δ t).re - k| ≤ δ := by
  rw [re_slotCircle, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)

/-- A point of a small circle about `k` does not lie on the vertical line through another
integer point. -/
theorem re_slotCircle_ne (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (t : I)
    {j : Fin n} (hj : j ≠ k) : (slotCircle k δ t).re ≠ j := by
  intro h
  have h1 := abs_re_slotCircle_sub_le k hδ t
  rw [h] at h1
  have h2 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    have h3 : (1 : ℤ) ≤ |(j : ℤ) - k| := by
      have : (j : ℤ) - k ≠ 0 := fun h0 => hj (Fin.ext (by omega))
      exact Int.one_le_abs this
    exact_mod_cast h3
  linarith

/-- The circle of radius at most `1 / 8` about a removed point lies in the page. -/
theorem slotCircle_mem_page (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (t : I) :
    slotCircle k δ t ∈ page n := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := abs_re_slotCircle_sub_le k hδ t
    have h2 := (abs_le.1 h1).2
    linarith
  · by_cases hjk : j = k
    · subst hjk
      have h1 : ‖slotCircle j δ t - (j : ℂ)‖ = δ := by
        rw [slotCircle_apply, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg hδ.le]
        have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
        ring
      rw [hj, sub_self, norm_zero] at h1
      exact hδ.ne h1
    · refine re_slotCircle_ne k hδ hδ' t hjk ?_
      rw [hj]
      simp

/-- The first arc of the circle, up to the parameter `3 / 8`, avoids the rays that go up from
the removed points. -/
theorem slotCircle_mem_pageCut_of_le (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {t : I}
    (ht : (t : ℝ) ≤ 3 / 8) : slotCircle k δ t ∈ pageCut n := by
  refine ⟨(slotCircle_mem_page k hδ hδ' t).1, fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨h1, h2⟩ := hj
    rw [re_slotCircle, add_eq_left, mul_eq_zero] at h1
    have h3 : Real.sin (2 * Real.pi * t) = 0 := h1.resolve_left hδ.ne'
    have h4 : (t : ℝ) = 0 := by
      by_contra h0
      have h5 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have h6 : 0 < Real.sin (2 * Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      exact h6.ne' h3
    rw [im_slotCircle, h4, mul_zero, Real.cos_zero, mul_one] at h2
    linarith
  · exact re_slotCircle_ne k hδ hδ' t hjk hj.1

/-- The last arc of the circle, from the parameter `5 / 8` on, avoids the rays that go up from
the removed points. -/
theorem slotCircle_mem_pageCut_of_ge (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {t : I}
    (ht : 5 / 8 ≤ (t : ℝ)) : slotCircle k δ t ∈ pageCut n := by
  refine ⟨(slotCircle_mem_page k hδ hδ' t).1, fun j hj => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    obtain ⟨h1, h2⟩ := hj
    rw [re_slotCircle, add_eq_left, mul_eq_zero] at h1
    have h3 : Real.sin (2 * Real.pi * t) = 0 := h1.resolve_left hδ.ne'
    have h4 : (t : ℝ) = 1 := by
      by_contra h0
      have h5 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h0
      have h6 : Real.sin (2 * Real.pi * t - 2 * Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      rw [Real.sin_sub_two_pi] at h6
      exact h6.ne h3
    rw [im_slotCircle, h4, mul_one, Real.cos_two_pi, mul_one] at h2
    linarith
  · exact re_slotCircle_ne k hδ hδ' t hjk hj.1

/-- The middle arc of the circle, between the parameters `3 / 8` and `5 / 8`, lies in the strip
around the ray that goes up from the centre. -/
theorem slotCircle_mem_sheet (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {t : I}
    (ht : 3 / 8 ≤ (t : ℝ)) (ht' : (t : ℝ) ≤ 5 / 8) : slotCircle k δ t ∈ sheet n k := by
  refine ⟨(abs_re_slotCircle_sub_le k hδ t).trans_lt (by linarith), ?_⟩
  rw [im_slotCircle, neg_pos]
  refine mul_neg_of_pos_of_neg hδ ?_
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

/-- **The crossing function on the circle around a removed point.**  A function on the paths of
the plane that is multiplicative and invariant under homotopy on the paths of the page, is `1`
on the paths that avoid the rays going up from the removed points and is read off from the sides
of the end points on the paths inside the strip around one ray, has the value `x_k` on the
circle of radius at most `1 / 8` about the point `k`, run through counterclockwise from the
point below `k`. -/
theorem cocycle_slotCircle {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    Ψ _ _ (slotCircle k δ) = op (FreeGroup.of k) := by
  set c := slotCircle k δ with hc
  have hcp : ∀ t, c t ∈ page n := slotCircle_mem_page k hδ hδ'
  let t₁ : I := ⟨3 / 8, by norm_num, by norm_num⟩
  let t₂ : I := ⟨5 / 8, by norm_num, by norm_num⟩
  have h01 : (0 : I) ≤ t₁ := t₁.2.1
  have h12 : t₁ ≤ t₂ := Subtype.mk_le_mk.2 (by norm_num)
  have h21 : t₂ ≤ (1 : I) := t₂.2.2
  -- the three arcs
  have hp₁ : ∀ t, c.subpath 0 t₁ t ∈ pageCut n := fun t =>
    slotCircle_mem_pageCut_of_le k hδ hδ' (Icc.convexComb_le h01 t)
  have hp₂ : ∀ t, c.subpath t₁ t₂ t ∈ sheet n k := fun t =>
    slotCircle_mem_sheet k hδ hδ' (Icc.le_convexComb h12 t) (Icc.convexComb_le h12 t)
  have hp₃ : ∀ t, c.subpath t₂ 1 t ∈ pageCut n := fun t =>
    slotCircle_mem_pageCut_of_ge k hδ hδ' (Icc.le_convexComb h21 t)
  have hq₁ : ∀ t, c.subpath 0 t₁ t ∈ page n := fun t => hcp _
  have hq₂ : ∀ t, c.subpath t₁ t₂ t ∈ page n := fun t => hcp _
  have hq₃ : ∀ t, c.subpath t₂ 1 t ∈ page n := fun t => hcp _
  have hq₂₃ : ∀ t, ((c.subpath t₁ t₂).trans (c.subpath t₂ 1)) t ∈ page n :=
    Path.trans_mem hq₂ hq₃
  have hq : ∀ t, ((c.subpath 0 t₁).trans ((c.subpath t₁ t₂).trans (c.subpath t₂ 1))) t ∈
      page n := Path.trans_mem hq₁ hq₂₃
  -- the circle is the composite of its three arcs, up to homotopy in the page
  have hhom : ((c.subpath 0 1).subtypeMk fun t => hcp _).Homotopic
      (((c.subpath 0 t₁).trans ((c.subpath t₁ t₂).trans (c.subpath t₂ 1))).subtypeMk hq) := by
    set γ := c.subtypeMk hcp with hγ
    have e1 : ((γ.subpath 0 t₁).trans ((γ.subpath t₁ t₂).trans (γ.subpath t₂ 1))).Homotopic
        (γ.subpath 0 1) :=
      ((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.subpathTransSubpath γ t₁ t₂ 1⟩).trans
        ⟨Path.Homotopy.subpathTransSubpath γ 0 t₁ 1⟩
    refine Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => ?_) e1.symm
    rw [Path.subtypeMk_trans _ _ hq₁ hq₂₃, Path.subtypeMk_trans _ _ hq₂ hq₃]
    rfl
  have e0 : Ψ _ _ c = Ψ _ _ (c.subpath 0 1) :=
    VanKampen.congr_of_forall_eq Ψ _ _ fun t => by
      simp [Path.subpath]
  rw [e0, hH (c.subpath 0 1) _ (fun t => hcp _) hq hhom, hM _ _ hq₁ hq₂₃, hM _ _ hq₂ hq₃,
    hC _ hp₁, hC _ hp₃, hS k _ hp₂, one_mul, mul_one]
  have ha : side k (c t₁) = 1 := by
    have h : ¬ (c t₁).re < (k : ℕ) := by
      rw [hc, re_slotCircle, not_lt]
      have h1 : 0 < Real.sin (2 * Real.pi * (t₁ : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by
            show 2 * Real.pi * (3 / 8 : ℝ) < Real.pi
            nlinarith [Real.pi_pos])
      nlinarith
    rw [side, if_neg h]
  have hb : side k (c t₂) = FreeGroup.of k := by
    have h : (c t₂).re < (k : ℕ) := by
      rw [hc, re_slotCircle]
      have h1 : Real.sin (2 * Real.pi * (t₂ : ℝ) - 2 * Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt
          (by
            show 2 * Real.pi * (5 / 8 : ℝ) - 2 * Real.pi < 0
            nlinarith [Real.pi_pos])
          (by
            show -Real.pi < 2 * Real.pi * (5 / 8 : ℝ) - 2 * Real.pi
            nlinarith [Real.pi_pos])
      rw [Real.sin_sub_two_pi] at h1
      nlinarith
    rw [side, if_pos h]
  rw [ha, hb, inv_one, mul_one]

end Braid.Straighten
