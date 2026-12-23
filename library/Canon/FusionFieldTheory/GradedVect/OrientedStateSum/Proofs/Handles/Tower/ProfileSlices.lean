/-
The slices of a superlevel of the profile.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Profile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The slices of the profile

For a fixed abscissa the profile is a product of factors affine in `y²`, so where it is positive
its positive superlevels are intervals in `y²`.  If a positive superlevel has points over two
abscissae and none over one between, then the least of the maxima over the abscissae between is a
critical value of the profile, taken below the axis.  The same holds on the axis between two
holes, and the maximum there is a critical value.

## Main results

* `FusionFieldTheory.Handles.Tower.le_profile_between`: **the slices are intervals.**
* `FusionFieldTheory.Handles.Tower.exists_critical_between`: **a gap gives a critical value.**
-/

open Set Filter Surface.StandardModel
open scoped Topology

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- A point where the profile is not negative lies in the unit disc. -/
theorem sq_add_sq_le_of_profile_nonneg {x y : ℝ} (h : 0 ≤ profile g x y) :
    x ^ 2 + y ^ 2 ≤ 1 := by
  linarith [(profile_nonneg_iff.1 h).1]

/-- Where the profile is positive so are all its factors. -/
theorem factors_pos_of_profile_pos {x y : ℝ} (h : 0 < profile g x y) :
    0 < 1 - x ^ 2 - y ^ 2 ∧ ∀ j, 0 < hole g j x y := by
  obtain ⟨hd, hh⟩ := profile_nonneg_iff.1 h.le
  have hne := h.ne'
  rw [profile_eq, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hne
  exact ⟨hd.lt_of_ne hne.1.symm, fun j => (hh j).lt_of_ne (hne.2 j (Finset.mem_univ j)).symm⟩

/-- **The slices are intervals.** A positive superlevel of the profile at two points of a vertical
line holds wherever `y²` is between. -/
theorem le_profile_between {x y₁ y y₂ t : ℝ} (ht : 0 < t) (h₁ : t ≤ profile g x y₁)
    (h₂ : t ≤ profile g x y₂) (hy₁ : y₁ ^ 2 ≤ y ^ 2) (hy₂ : y ^ 2 ≤ y₂ ^ 2) :
    t ≤ profile g x y := by
  obtain ⟨hA₁, hh₁⟩ := factors_pos_of_profile_pos (ht.trans_le h₁)
  obtain ⟨hA₂, hh₂⟩ := factors_pos_of_profile_pos (ht.trans_le h₂)
  obtain heq | hlt := (hy₁.trans hy₂).eq_or_lt
  · have he : y ^ 2 = y₁ ^ 2 := le_antisymm (hy₂.trans_eq heq.symm) hy₁
    simpa only [profile, he] using h₁
  obtain ⟨a, b, ha, hb, hab, hu⟩ :
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * y₁ ^ 2 + b * y₂ ^ 2 = y ^ 2 := by
    refine ⟨(y₂ ^ 2 - y ^ 2) / (y₂ ^ 2 - y₁ ^ 2), (y ^ 2 - y₁ ^ 2) / (y₂ ^ 2 - y₁ ^ 2),
      div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩ <;>
      field_simp [(sub_pos.2 hlt).ne'] <;> ring
  have hA := Real.geom_mean_le_arith_mean2_weighted ha hb hA₁.le hA₂.le hab
  have hh : ∀ j, hole g j x y₁ ^ a * hole g j x y₂ ^ b ≤ hole g j x y := fun j =>
    (Real.geom_mean_le_arith_mean2_weighted ha hb (hh₁ j).le (hh₂ j).le hab).trans_eq (by
      simp only [hole]
      linear_combination hu + ((x - (-1 + (2 * (j : ℝ) + 1) / g)) ^ 2 -
        (1 / (3 * (g : ℝ))) ^ 2) * hab)
  have hA' : (1 - x ^ 2 - y₁ ^ 2) ^ a * (1 - x ^ 2 - y₂ ^ 2) ^ b ≤ 1 - x ^ 2 - y ^ 2 :=
    hA.trans_eq (by linear_combination -hu + (1 - x ^ 2) * hab)
  have hmul : profile g x y₁ ^ a * profile g x y₂ ^ b ≤ profile g x y := by
    rw [profile_eq, profile_eq, profile_eq,
      Real.mul_rpow hA₁.le (Finset.prod_nonneg fun j _ => (hh₁ j).le),
      Real.mul_rpow hA₂.le (Finset.prod_nonneg fun j _ => (hh₂ j).le),
      ← Real.finsetProd_rpow _ _ (fun j _ => (hh₁ j).le),
      ← Real.finsetProd_rpow _ _ (fun j _ => (hh₂ j).le), mul_mul_mul_comm,
      ← Finset.prod_mul_distrib]
    exact mul_le_mul hA'
      (Finset.prod_le_prod (fun j _ => mul_nonneg (Real.rpow_nonneg (hh₁ j).le _)
        (Real.rpow_nonneg (hh₂ j).le _)) fun j _ => hh j)
      (Finset.prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hh₁ j).le _)
        (Real.rpow_nonneg (hh₂ j).le _))
      ((mul_nonneg (Real.rpow_nonneg hA₁.le _) (Real.rpow_nonneg hA₂.le _)).trans hA')
  refine le_trans ?_ hmul
  calc t = t ^ a * t ^ b := by rw [← Real.rpow_add ht, hab, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow ht.le h₁ ha) (Real.rpow_le_rpow ht.le h₂ hb)
        (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (ht.le.trans h₁) _)

/-- Over every abscissa inside the unit interval some value below the axis is positive. -/
theorem exists_profile_pos {x : ℝ} (hx : x ^ 2 < 1) :
    ∃ y ∈ Icc (-1 : ℝ) 0, 0 < profile g x y := by
  let u := √(1 - x ^ 2)
  have hu : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hh : ∀ j, 0 < hole g j x u := fun j => not_le.1 fun hle => by
    have h := disc_pos_of_hole_nonpos hle
    rw [hu2] at h
    linarith
  have hev : ∀ᶠ y in 𝓝[<] u, ∀ j, 0 < hole g j x y := eventually_all.2 fun j =>
    mem_nhdsWithin_of_mem_nhds (continuousAt_const.eventually_lt
      (hasDerivAt_hole j x u).continuousAt (hh j))
  obtain ⟨y, hy, hy'⟩ := (hev.and (Ioo_mem_nhdsLT hu)).exists
  refine ⟨-y, ⟨?_, by linarith [hy'.1]⟩, ?_⟩
  · have : u ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])
    linarith [hy'.2]
  · rw [profile_neg, profile_eq]
    exact mul_pos (by nlinarith [hy'.1, hy'.2]) (Finset.prod_pos fun j _ => hy j)

/-- At the least of the maxima some maximum increases towards either side. -/
theorem exists_deriv_nonneg {K : Set ℝ} (hK : IsCompact K) {xm m : ℝ} {e δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ s ∈ Ioo 0 δ, ∃ y ∈ K, m ≤ profile g (xm + e * s) y)
    (hle : ∀ y ∈ K, profile g xm y ≤ m) :
    ∃ y ∈ K, profile g xm y = m ∧ 0 ≤ e * fderiv ℝ (planeProfile g) (xm, y) (1, 0) := by
  let s : ℕ → ℝ := fun n => δ / (n + 2)
  have hs : ∀ n, s n ∈ Ioo 0 δ := fun n => ⟨by positivity,
    div_lt_self hδ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  choose y hy hyge using fun n => hge (s n) (hs n)
  have hmvt : ∀ n, ∃ ξ ∈ Icc 0 (s n),
      0 ≤ e * fderiv ℝ (planeProfile g) (xm + e * ξ, y n) (1, 0) := fun n => by
    have hd : ∀ ξ, HasDerivAt (fun t => profile g (xm + e * t) (y n))
        (e * fderiv ℝ (planeProfile g) (xm + e * ξ, y n) (1, 0)) ξ := fun ξ => by
      have h := ((contDiff_planeProfile (g := g) (n := 1)).differentiable one_ne_zero
        (xm + e * ξ, y n)).hasFDerivAt.comp_hasDerivAt ξ
          ((((hasDerivAt_id ξ).const_mul e).const_add xm).prodMk (hasDerivAt_const ξ (y n)))
      refine h.congr_deriv ?_
      rw [show ((e * 1, (0 : ℝ)) : ℝ × ℝ) = e • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope _ _ (hs n).1
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
    refine ⟨ξ, Ioo_subset_Icc_self hξ, he.symm.le.trans' (div_nonneg ?_ (by linarith [(hs n).1]))⟩
    simp only [mul_zero, add_zero]
    linarith [hle _ (hy n), hyge n]
  choose ξ hξ hξ0 using hmvt
  obtain ⟨y', hy', φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hξ0' : Tendsto ξ atTop (𝓝 0) := squeeze_zero (fun n => (hξ n).1) (fun n => (hξ n).2) hs0
  have hpair : ∀ {a : ℕ → ℝ}, Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => (xm + e * a (φ n), y (φ n))) atTop (𝓝 (xm, y')) := fun ha => by
    have h := ((ha.comp hφ.tendsto_atTop).const_mul e).const_add xm
    rw [mul_zero, add_zero] at h
    exact h.prodMk_nhds hlim
  refine ⟨y', hy', le_antisymm (hle _ hy') ?_, ?_⟩
  · exact ge_of_tendsto
      (((contDiff_planeProfile (g := g) (n := 1)).continuous.tendsto _).comp (hpair hs0))
      (Eventually.of_forall fun n => hyge (φ n))
  · have hc : Continuous fun p => e * fderiv ℝ (planeProfile g) p (1, 0) :=
      continuous_const.mul
        (((contDiff_planeProfile (n := 1)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)
    exact ge_of_tendsto ((hc.tendsto _).comp (hpair hξ0')) (Eventually.of_forall fun n => hξ0 (φ n))

/-- A vanishing pair of partial derivatives is a vanishing derivative. -/
theorem fderiv_planeProfile_eq_zero {x y : ℝ}
    (h₁ : fderiv ℝ (planeProfile g) (x, y) (1, 0) = 0) (h₂ : HasDerivAt (profile g x) 0 y) :
    fderiv ℝ (planeProfile g) (x, y) = 0 := by
  have h : HasDerivAt (profile g x) (fderiv ℝ (planeProfile g) (x, y) (0, 1)) y :=
    ((contDiff_planeProfile (n := 1)).differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt
      y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  refine ContinuousLinearMap.ext fun v => ?_
  rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, h₁, h.unique h₂]
  simp

/-- **A gap gives a critical value.** Between two abscissae over which the profile reaches a
positive level the least maximum, if below that level, is a critical value below the axis. -/
theorem exists_critical_between {x₁ x₂ x₃ y₁ y₃ t : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (ht : 0 < t) (h₁ : t ≤ profile g x₁ y₁) (h₃ : t ≤ profile g x₃ y₃)
    (h₂ : ∀ y, profile g x₂ y < t) :
    ∃ x y, y ≤ 0 ∧ profile g x y ∈ Ioo 0 t ∧ fderiv ℝ (planeProfile g) (x, y) = 0 := by
  have hc : Continuous fun p : ℝ × ℝ => profile g p.1 p.2 :=
    (contDiff_planeProfile (g := g) (n := 0)).continuous
  have hneg : ∀ {x y}, t ≤ profile g x y → -|y| ∈ Icc (-1 : ℝ) 0 ∧
      t ≤ profile g x (-|y|) := fun {x y} h => by
    refine ⟨⟨?_, neg_nonpos.2 (abs_nonneg y)⟩, ?_⟩
    · have := abs_le_one_iff_mul_self_le_one.2
        (show y * y ≤ 1 by nlinarith [sq_add_sq_le_of_profile_nonneg (ht.le.trans h)])
      linarith
    · rcases abs_choice y with h' | h' <;> rw [h']
      · rwa [profile_neg]
      · rwa [neg_neg]
  let M : ℝ → ℝ := fun x => sSup ((fun y => profile g x y) '' Icc (-1) 0)
  have hM : Continuous M :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).continuous_sSup hc
  have hMle : ∀ x, ∀ y ∈ Icc (-1 : ℝ) 0, profile g x y ≤ M x := fun x y hy =>
    le_csSup (isCompact_Icc.image (hc.comp (continuous_const.prodMk continuous_id))).bddAbove
      ⟨y, hy, rfl⟩
  have hMex : ∀ x, ∃ y ∈ Icc (-1 : ℝ) 0, M x = profile g x y := fun x => by
    obtain ⟨y, hy, he⟩ := (isCompact_Icc.image (hc.comp (continuous_const.prodMk continuous_id))
      ).sSup_mem ((nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)).image fun y => profile g x y)
    exact ⟨y, hy, he.symm⟩
  obtain ⟨xm, hxm, hmin⟩ := (isCompact_Icc (a := x₁) (b := x₃)).exists_isMinOn
    (nonempty_Icc.2 (h12.trans h23)) hM.continuousOn
  have hlt : M xm < t := by
    obtain ⟨y, -, hy⟩ := hMex x₂
    exact lt_of_le_of_lt (hmin ⟨h12, h23⟩) (hy ▸ h₂ y)
  have hne₁ : xm ≠ x₁ := fun h => by
    linarith [hMle x₁ _ (hneg h₁).1, (hneg h₁).2, h ▸ hlt]
  have hne₃ : xm ≠ x₃ := fun h => by
    linarith [hMle x₃ _ (hneg h₃).1, (hneg h₃).2, h ▸ hlt]
  have hlo : x₁ < xm := hxm.1.lt_of_ne hne₁.symm
  have hhi : xm < x₃ := hxm.2.lt_of_ne hne₃
  have hm0 : 0 < M xm := by
    have hsq : ∀ {x y}, t ≤ profile g x y → |x| ≤ 1 := fun {x y} h =>
      abs_le_one_iff_mul_self_le_one.2
        (by nlinarith [sq_add_sq_le_of_profile_nonneg (ht.le.trans h)])
    obtain ⟨y, hy, hy0⟩ := exists_profile_pos (g := g) (x := xm) (by
      nlinarith [(abs_le.1 (hsq h₁)).1, (abs_le.1 (hsq h₃)).2])
    exact hy0.trans_le (hMle xm y hy)
  have hle : ∀ y ∈ Icc (-1 : ℝ) 0, profile g xm y ≤ M xm := hMle xm
  have hside : ∀ e : ℝ, ∀ δ > 0, (∀ s ∈ Ioo 0 δ, xm + e * s ∈ Icc x₁ x₃) →
      ∃ y ∈ Icc (-1 : ℝ) 0, profile g xm y = M xm ∧
        0 ≤ e * fderiv ℝ (planeProfile g) (xm, y) (1, 0) := fun e δ hδ hin =>
    exists_deriv_nonneg isCompact_Icc hδ (fun s hs => by
      obtain ⟨y, hy, he⟩ := hMex (xm + e * s)
      exact ⟨y, hy, he ▸ hmin (hin s hs)⟩) hle
  obtain ⟨yr, hyr, hr, hr0⟩ := hside 1 (x₃ - xm) (by linarith) fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨yl, hyl, hl, hl0⟩ := hside (-1) (xm - x₁) (by linarith) fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc' : Continuous fun y => fderiv ℝ (planeProfile g) (xm, y) (1, 0) :=
    (((contDiff_planeProfile (n := 1)).continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ uIcc yl yr, fderiv ℝ (planeProfile g) (xm, y) (1, 0) = 0 := by
    obtain ⟨y, hy, he⟩ := intermediate_value_uIcc hc'.continuousOn
      (mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩) :
        (0 : ℝ) ∈ uIcc (fderiv ℝ (planeProfile g) (xm, yl) (1, 0))
          (fderiv ℝ (planeProfile g) (xm, yr) (1, 0)))
    exact ⟨y, hy, he⟩
  have hyI : y ∈ Icc (-1 : ℝ) 0 := uIcc_subset_Icc hyl hyr hy
  have hym : profile g xm y = M xm := le_antisymm (hle y hyI) (by
    rcases mem_uIcc.1 hy with h | h
    · exact le_profile_between hm0 hr.ge hl.ge (by nlinarith [hyr.2]) (by nlinarith [hyI.2])
    · exact le_profile_between hm0 hl.ge hr.ge (by nlinarith [hyl.2]) (by nlinarith [hyI.2]))
  have hd : HasDerivAt (profile g xm)
      (fderiv ℝ (planeProfile g) (xm, y) (0, 1)) y :=
    ((contDiff_planeProfile (n := 1)).differentiable one_ne_zero (xm, y)).hasFDerivAt
      |>.comp_hasDerivAt
      y ((hasDerivAt_const y xm).prodMk (hasDerivAt_id y))
  have hmax : IsLocalMax (profile g xm) y := Eventually.of_forall fun s => by
    by_cases hs : 0 < profile g xm s
    · have h1 := abs_le_one_iff_mul_self_le_one.2
        (show s * s ≤ 1 by nlinarith [sq_add_sq_le_of_profile_nonneg hs.le])
      have h2 := hle (-|s|) ⟨by linarith, neg_nonpos.2 (abs_nonneg s)⟩
      rcases abs_choice s with h' | h' <;> rw [h'] at h2 <;>
        simpa [profile_neg, hym] using h2
    · linarith [hym ▸ hm0]
  exact ⟨xm, y, hyI.2, hym ▸ ⟨hm0, hlt⟩,
    fderiv_planeProfile_eq_zero hy0 (hmax.hasDerivAt_eq_zero hd ▸ hd)⟩

/-- Abscissae on one side of every centre have positive profile between on the axis. -/
theorem profile_axis_pos {x₁ x x₃ : ℝ} (h1 : x₁ ≤ x) (h3 : x ≤ x₃)
    (hp₁ : 0 < profile g x₁ 0) (hp₃ : 0 < profile g x₃ 0)
    (hside : ∀ j : Fin g, centre g j ≤ x₁ ∨ x₃ ≤ centre g j) : 0 < profile g x 0 := by
  obtain ⟨hA₁, hh₁⟩ := factors_pos_of_profile_pos hp₁
  obtain ⟨hA₃, hh₃⟩ := factors_pos_of_profile_pos hp₃
  rw [profile_eq]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · rcases le_total 0 x with h | h <;> nlinarith
  · have a := hh₁ j
    have b := hh₃ j
    rw [hole_eq_halfWidth] at a b ⊢
    rcases hside j with h | h <;> nlinarith

/-- **The axis between two holes.** A value below the level between two values at least it gives a
critical value on the axis. -/
theorem exists_critical_axis {x₁ x₂ x₃ t : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (ht : 0 < t)
    (h₁ : t ≤ profile g x₁ 0) (h₃ : t ≤ profile g x₃ 0) (h₂ : profile g x₂ 0 < t)
    (hside : ∀ j : Fin g, centre g j ≤ x₁ ∨ x₃ ≤ centre g j) :
    ∃ x, profile g x 0 ∈ Ioo 0 t ∧ fderiv ℝ (planeProfile g) (x, 0) = 0 := by
  have hc : Continuous fun x => profile g x 0 :=
    ((contDiff_planeProfile (g := g) (n := 0)).continuous).comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := x₁) (b := x₃)).exists_isMinOn
    (nonempty_Icc.2 (h12.trans h23)) hc.continuousOn
  have hlt : profile g x 0 < t := lt_of_le_of_lt (hmin ⟨h12, h23⟩) h₂
  have hne₁ : x₁ ≠ x := fun h => by subst h; linarith
  have hne₃ : x ≠ x₃ := fun h => by subst h; linarith
  refine ⟨x, ⟨profile_axis_pos hx.1 hx.2 (ht.trans_le h₁) (ht.trans_le h₃) hside, hlt⟩,
    fderiv_planeProfile_eq_zero ?_ ?_⟩
  · refine (hmin.isLocalMin (Icc_mem_nhds (hx.1.lt_of_ne hne₁) (hx.2.lt_of_ne hne₃))
      ).hasDerivAt_eq_zero ?_
    exact ((contDiff_planeProfile (n := 1)).differentiable one_ne_zero (x, 0)
      ).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
  · have h := ((contDiff_planeProfile (g := g) (n := 1)).differentiable one_ne_zero
      (x, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ)))
    replace h : HasDerivAt (profile g x) _ 0 := h
    have hneg : HasDerivAt (fun s => profile g x (-s))
        (-fderiv ℝ (planeProfile g) (x, 0) (0, 1)) 0 := by
      simpa [Function.comp_def] using h.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    simp only [profile_neg] at hneg
    have := h.unique hneg
    exact h.congr_deriv (by linarith)

end FusionFieldTheory.Handles.Tower
