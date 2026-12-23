import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv

/-!
# Levels of the fold of a birth

The critical values of the fold of a birth are a function `f` with positive third derivative, so
`f'` is strictly convex.  When each level near the two ends of the window is taken once on the
fold in the content, rising, this fold is one interval, from the lower end to the upper one, and
two critical points have their values in one gap between levels.  Tilting `f` at the least point
`η` of `f'` on an interval keeps this, keeps two critical values in their gap and adds no critical
point.  For given critical points and values the functions form a convex set with a cubic in it,
whose levels outside the critical values are taken exactly once.

## Main definitions

* `CobordismLow.Sites.birthCubic`: the cubic with given critical points and values.

## Main results

* `CobordismLow.Sites.exists_eq_Ioo_of_levels`, `disjoint_Icc_criticalValues`.
* `CobordismLow.Sites.existsUnique_isMinOn_deriv`, `continuous_of_isMinOn_Icc`: the point `η`.
* `CobordismLow.Sites.exists_criticalValues_tilt`, `tilt_deriv_pos`:
  the tilt.
* `CobordismLow.Sites.eq_of_level`, `deriv_pos_of_level`: levels outside the gap.
* `CobordismLow.Sites.convex_setOf_birth_normalised`, `birthCubic_mem`.
* `CobordismLow.Sites.existsUnique_level_gt`, `existsUnique_level_lt`, `continuous_of_sign_change`:
  crossings and their continuity.
-/

open Set Filter Topology

namespace CobordismLow.Sites

variable {f : ℝ → ℝ} {I L : Set ℝ} {b₀ b₁ h₀ h₁ v₀ v₁ p q : ℝ}

/-- A point of a bounded open set of the line lies in an interval of it with both ends outside. -/
private theorem exists_component (hI : IsOpen I) (hb : Bornology.IsBounded I) {x : ℝ} (hx : x ∈ I) :
    ∃ p q, x ∈ Ioo p q ∧ Ioo p q ⊆ I ∧ p ∉ I ∧ q ∉ I ∧ p ∈ closure I ∧ q ∈ closure I := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hout : ∀ y : ℝ, C < |y| → y ∉ I := fun y hy h ↦
    hy.not_ge (Real.norm_eq_abs y ▸ hC y h)
  have hxC : |x| ≤ C := Real.norm_eq_abs x ▸ hC x hx
  set Lo := Iic x ∩ Iᶜ
  set Hi := Ici x ∩ Iᶜ
  have hp : sSup Lo ∈ Lo := (isClosed_Iic.inter hI.isClosed_compl).csSup_mem
    ⟨-|C| - 1, mem_Iic.2 (by linarith [neg_abs_le x, le_abs_self C]), hout _ (by
      rw [abs_of_nonpos (by linarith [abs_nonneg C])]; linarith [le_abs_self C])⟩
    ⟨x, fun y hy ↦ hy.1⟩
  have hq : sInf Hi ∈ Hi := (isClosed_Ici.inter hI.isClosed_compl).csInf_mem
    ⟨|C| + 1, mem_Ici.2 (by linarith [le_abs_self x, le_abs_self C]), hout _ (by
      rw [abs_of_nonneg (by linarith [abs_nonneg C])]; linarith [le_abs_self C])⟩
    ⟨x, fun y hy ↦ hy.1⟩
  set p := sSup Lo
  set q := sInf Hi
  have hpx : p < x := (mem_Iic.1 hp.1).lt_of_ne fun e ↦ hp.2 (e ▸ hx)
  have hxq : x < q := (mem_Ici.1 hq.1).lt_of_ne fun e ↦ hq.2 (e ▸ hx)
  have hsub : Ioo p q ⊆ I := fun y hy ↦ by
    by_contra hyI
    rcases le_total y x with h | h
    · exact hy.1.not_ge (le_csSup ⟨x, fun z hz ↦ hz.1⟩ ⟨h, hyI⟩)
    · exact hy.2.not_ge (csInf_le ⟨x, fun z hz ↦ hz.1⟩ ⟨h, hyI⟩)
  have hcl : Icc p q ⊆ closure I := (closure_Ioo (hpx.trans hxq).ne).symm.subset.trans
    (closure_mono hsub)
  exact ⟨p, q, ⟨hpx, hxq⟩, hsub, hp.2, hq.2, hcl (left_mem_Icc.2 (hpx.trans hxq).le),
    hcl (right_mem_Icc.2 (hpx.trans hxq).le)⟩

/-- A continuous function takes each value strictly between those at two points between them. -/
theorem exists_eq_of_mem_uIoo {a b v : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hv : v ∈ uIoo (f a) (f b)) : ∃ y ∈ Ioo a b, f y = v := by
  rcases le_total (f a) (f b) with h | h
  · rw [uIoo_of_le h] at hv
    exact intermediate_value_Ioo hab hf hv
  · rw [uIoo_of_ge h] at hv
    exact intermediate_value_Ioo' hab hf hv

/-- When the levels near both ends of the window are taken once, rising, on an open set whose
frontier lies over the ends, the set is one interval, from the lower end to the upper one. -/
theorem exists_eq_Ioo_of_levels (hI : IsOpen I) (hb : Bornology.IsBounded I)
    (hf : ContinuousOn f (closure I)) (hmap : MapsTo f I (Ioo b₀ b₁))
    (hedge : ∀ x ∈ closure I, x ∉ I → f x = b₀ ∨ f x = b₁) (h₀' : b₀ < h₀) (h₁' : h₁ < b₁)
    (hL₀ : Ioo b₀ h₀ ⊆ L) (hL₁ : Ioo h₁ b₁ ⊆ L)
    (huniq : ∀ v ∈ L, ∀ x ∈ I, ∀ y ∈ I, f x = v → f y = v → x = y)
    (hrise : ∀ v ∈ L, ∀ x ∈ I, f x = v → 0 < deriv f x) (hne : I.Nonempty) :
    ∃ p q, p < q ∧ I = Ioo p q ∧ f p = b₀ ∧ f q = b₁ := by
  -- the two ends of an interval of the set lie over the two ends, the lower one on the left
  have key : ∀ x ∈ I, ∃ p q, x ∈ Ioo p q ∧ Ioo p q ⊆ I ∧ p ∉ I ∧ q ∉ I ∧ Icc p q ⊆ closure I ∧
      f p = b₀ ∧ f q = b₁ := by
    intro x hx
    obtain ⟨p, q, hxpq, hsub, hp, hq, hpc, hqc⟩ := exists_component hI hb hx
    have hpq : p < q := hxpq.1.trans hxpq.2
    have hcl : Icc p q ⊆ closure I := (closure_Ioo hpq.ne).symm.subset.trans (closure_mono hsub)
    refine ⟨p, q, hxpq, hsub, hp, hq, hcl, ?_⟩
    have h₂ : ∀ v ∈ L, v ∈ uIoo (f p) (f x) → v ∈ uIoo (f x) (f q) → False :=
      fun v hv hl hr ↦ by
        obtain ⟨y, hy, hyv⟩ := exists_eq_of_mem_uIoo hxpq.1.le
          (hf.mono ((Icc_subset_Icc_right hxpq.2.le).trans hcl)) hl
        obtain ⟨z, hz, hzv⟩ := exists_eq_of_mem_uIoo hxpq.2.le
          (hf.mono ((Icc_subset_Icc_left hxpq.1.le).trans hcl)) hr
        exact (hy.2.trans hz.1).ne (huniq v hv y (hsub ⟨hy.1, hy.2.trans hxpq.2⟩) z
          (hsub ⟨hxpq.1.trans hz.1, hz.2⟩) hyv hzv)
    have hfx := hmap hx
    obtain ⟨v, hv₁, hv₂⟩ := exists_between (lt_min h₀' hfx.1)
    obtain ⟨w, hw₁, hw₂⟩ := exists_between (max_lt h₁' hfx.2)
    rw [lt_min_iff] at hv₂
    rw [max_lt_iff] at hw₁
    rcases hedge p hpc hp with hp' | hp' <;> rcases hedge q hqc hq with hq' | hq'
    · refine (h₂ v (hL₀ ⟨hv₁, hv₂.1⟩) ?_ ?_).elim
      · rw [hp', uIoo_of_le hfx.1.le]; exact ⟨hv₁, hv₂.2⟩
      · rw [hq', uIoo_of_ge hfx.1.le]; exact ⟨hv₁, hv₂.2⟩
    · exact ⟨hp', hq'⟩
    · -- falling from the upper end to the lower one
      exfalso
      have hvL := hL₀ ⟨hv₁, hv₂.1⟩
      obtain ⟨y, hy, hyv⟩ := exists_eq_of_mem_uIoo hxpq.2.le
        (hf.mono ((Icc_subset_Icc_left hxpq.1.le).trans hcl))
        (by rw [hq', uIoo_of_ge hfx.1.le]; exact ⟨hv₁, hv₂.2⟩)
      have hyI : y ∈ I := hsub ⟨hxpq.1.trans hy.1, hy.2⟩
      have hd := hrise v hvL y hyI hyv
      have hslope := ((hasDerivAt_iff_tendsto_slope.1
        (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt).mono_left
          (nhdsWithin_mono y fun z (hz : z ∈ Ioi y) ↦ hz.ne')).eventually_const_lt hd
      obtain ⟨z, hz, hzy⟩ := (hslope.and (Ioo_mem_nhdsGT hy.2)).exists
      rw [slope_def_field, hyv] at hz
      have hz' : v < f z := by
        rcases div_pos_iff.1 hz with h | h <;> linarith [h.1, h.2, hzy.1]
      obtain ⟨w, hw, hwv⟩ := exists_eq_of_mem_uIoo hzy.2.le
        (hf.mono ((Icc_subset_Icc_left ((hxpq.1.trans hy.1).trans hzy.1).le).trans hcl))
        (by rw [hq', uIoo_of_ge (hv₁.trans hz').le]; exact ⟨hv₁, hz'⟩)
      exact (hzy.1.trans hw.1).ne (huniq v hvL y hyI w
        (hsub ⟨((hxpq.1.trans hy.1).trans hzy.1).trans hw.1, hw.2⟩) hyv hwv)
    · refine (h₂ w (hL₁ ⟨hw₁.1, hw₂⟩) ?_ ?_).elim
      · rw [hp', uIoo_of_ge hfx.2.le]; exact ⟨hw₁.2, hw₂⟩
      · rw [hq', uIoo_of_le hfx.2.le]; exact ⟨hw₁.2, hw₂⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, q, hxpq, hsub, hp, hq, hcl, hfp, hfq⟩ := key x hx
  refine ⟨p, q, hxpq.1.trans hxpq.2, subset_antisymm (fun y hy ↦ ?_) hsub, hfp, hfq⟩
  obtain ⟨p', q', hy', hsub', hp', hq', hcl', hfp', hfq'⟩ := key y hy
  by_contra hn
  have hdis : q ≤ p' ∨ q' ≤ p := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hn
    rcases hn with h | h
    · refine Or.inr (not_lt.1 fun h' ↦ hp (hsub' ⟨hy'.1.trans_le h, h'⟩))
    · refine Or.inl (not_lt.1 fun h' ↦ hq (hsub' ⟨h', h.trans_lt hy'.2⟩))
  obtain ⟨v, hv₁, hv₂⟩ := exists_between (lt_min h₀' ((hmap hx).1.trans (hmap hx).2))
  rw [lt_min_iff] at hv₂
  have hvI : v ∈ uIoo b₀ b₁ := Ioo_subset_uIoo ⟨hv₁, hv₂.2⟩
  obtain ⟨z, hz, hzv⟩ := exists_eq_of_mem_uIoo (hxpq.1.trans hxpq.2).le (hf.mono hcl)
    (by rwa [hfp, hfq])
  obtain ⟨z', hz', hzv'⟩ := exists_eq_of_mem_uIoo (hy'.1.trans hy'.2).le (hf.mono hcl')
    (by rwa [hfp', hfq'])
  have := huniq v (hL₀ ⟨hv₁, hv₂.1⟩) z (hsub hz) z' (hsub' hz') hzv hzv'
  rcases hdis with h | h <;> linarith [hz.1, hz.2, hz'.1, hz'.2]

section Convex

variable (hf : ContDiff ℝ 3 f) (h3 : ∀ x, 0 < iteratedDeriv 3 f x)
include hf h3

/-- A positive third derivative makes the derivative strictly convex. -/
theorem strictConvexOn_deriv : StrictConvexOn ℝ univ (deriv f) :=
  strictConvexOn_univ_of_deriv2_pos (hf.continuous_deriv (by norm_num)) fun x ↦ by
    simpa [iteratedDeriv_succ] using h3 x

/-- Between two points of non-positive slope the slope is non-positive. -/
theorem deriv_nonpos_of_mem_Icc {a b x : ℝ} (ha : deriv f a ≤ 0) (hb : deriv f b ≤ 0)
    (hx : x ∈ Icc a b) : deriv f x ≤ 0 :=
  ((((strictConvexOn_deriv hf h3).convexOn.convex_le 0).ordConnected).out ⟨trivial, ha⟩
    ⟨trivial, hb⟩ hx).2

/-- Between two points of non-positive slope the function does not increase. -/
theorem antitoneOn_of_deriv_nonpos_ends {a b : ℝ} (ha : deriv f a ≤ 0) (hb : deriv f b ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hf.continuous.continuousOn
    (hf.differentiable (by norm_num)).differentiableOn fun _ hx ↦
      deriv_nonpos_of_mem_Icc hf h3 ha hb (interior_subset hx)

/-- Outside two critical points the slope is positive. -/
theorem deriv_pos_of_outside {c₁ c₂ x : ℝ} (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0)
    (h₂ : deriv f c₂ = 0) (hx : x < c₁ ∨ c₂ < x) : 0 < deriv f x := by
  by_contra! hle
  rcases hx with hx | hx
  · have := (strictConvexOn_deriv hf h3).lt_on_openSegment trivial trivial (hx.trans hc).ne
      (by rw [openSegment_eq_Ioo (hx.trans hc)]; exact ⟨hx, hc⟩)
    rw [h₁, h₂] at this
    exact this.not_ge (max_le hle le_rfl)
  · have := (strictConvexOn_deriv hf h3).lt_on_openSegment trivial trivial (hc.trans hx).ne
      (by rw [openSegment_eq_Ioo (hc.trans hx)]; exact ⟨hc, hx⟩)
    rw [h₁, h₂] at this
    exact this.not_ge (max_le le_rfl hle)

/-- The levels taken rising avoid the values between those at two critical points. -/
theorem disjoint_Icc_criticalValues {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h₁ : deriv f c₁ = 0)
    (h₂ : deriv f c₂ = 0) (hI : Icc c₁ c₂ ⊆ I) (hrise : ∀ v ∈ L, ∀ x ∈ I, f x = v → 0 < deriv f x) :
    Disjoint L (Icc (f c₂) (f c₁)) := by
  refine Set.disjoint_left.2 fun v hv hv' ↦ ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hc hf.continuous.continuousOn hv'
  exact (hrise _ hv x (hI hx) rfl).not_ge (deriv_nonpos_of_mem_Icc hf h3 h₁.le h₂.le hx)

/-- The slope has one least point on a compact interval. -/
theorem existsUnique_isMinOn_deriv (hpq : p ≤ q) :
    ∃! η, η ∈ Icc p q ∧ IsMinOn (deriv f) (Icc p q) η := by
  obtain ⟨η, hη, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq)
    (hf.continuous_deriv (by norm_num)).continuousOn
  exact ⟨η, ⟨hη, hmin⟩, fun η' h' ↦ ((strictConvexOn_deriv hf h3).subset (subset_univ _)
    (convex_Icc p q)).eq_of_isMinOn h'.2 hmin h'.1 hη⟩

variable {η : ℝ} (hη : η ∈ Icc p q) (hmin : IsMinOn (deriv f) (Icc p q) η)

omit hf h3 in
/-- A tilt adds no critical point. -/
theorem tilt_deriv_pos (hmin : IsMinOn (deriv f) (Icc p q) η) {s z : ℝ} (hz : z ∈ Icc p q)
    (h : 0 < deriv f η + s) : 0 < deriv f z + s := by
  linarith [isMinOn_iff.1 hmin z hz]

variable (hp : 0 < deriv f p) (hq : 0 < deriv f q)
include hη hmin hp hq

omit h3 in
/-- A point of non-positive slope lies between two critical points inside the interval, one on
each side of the least point of the slope. -/
theorem deriv_le_zero_mem {z : ℝ} (hz : z ∈ Icc p q) (hle : deriv f z ≤ 0) :
    deriv f η ≤ 0 ∧ ∃ c₁ ∈ Ioc p z ∩ Iic η, ∃ c₂ ∈ Ico z q ∩ Ici η,
      deriv f c₁ = 0 ∧ deriv f c₂ = 0 := by
  have hηle : deriv f η ≤ 0 := (hmin hz).trans hle
  have hc := (hf.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
  obtain ⟨w₁, hw₁, hw₁'⟩ : ∃ w ∈ Icc p (min z η), deriv f w = 0 := by
    refine intermediate_value_Icc' (le_min hz.1 hη.1) hc.continuousOn ⟨?_, hp.le⟩
    rcases min_choice z η with h | h <;> rw [h] <;> assumption
  obtain ⟨w₂, hw₂, hw₂'⟩ : ∃ w ∈ Icc (max z η) q, deriv f w = 0 := by
    refine intermediate_value_Icc (max_le hz.2 hη.2) hc.continuousOn ⟨?_, hq.le⟩
    rcases max_choice z η with h | h <;> rw [h] <;> assumption
  refine ⟨hηle, w₁, ⟨⟨hw₁.1.lt_of_ne fun e ↦ ?_, hw₁.2.trans (min_le_left _ _)⟩,
    hw₁.2.trans (min_le_right _ _)⟩, w₂, ⟨⟨(le_max_left _ _).trans hw₂.1,
      hw₂.2.lt_of_ne fun e ↦ ?_⟩, (le_max_right _ _).trans hw₂.1⟩, hw₁', hw₂'⟩
  · exact hp.ne' (e ▸ hw₁')
  · exact hq.ne' (e.symm ▸ hw₂')

/-- Where the slope of a tilt at the least point of the slope is non-positive, the tilted values
lie between those of the function at two critical points around it, inside the interval. -/
theorem exists_criticalValues_tilt {s z : ℝ} (hs : 0 ≤ s) (hz : z ∈ Icc p q)
    (hzs : deriv f z + s ≤ 0) : z ∈ Ioo p q ∧ ∃ c₁ c₂, p < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < q ∧
      deriv f c₁ = 0 ∧ deriv f c₂ = 0 ∧ f z + s * (z - η) ∈ Icc (f c₂) (f c₁) := by
  obtain ⟨-, c₁, ⟨hc₁, hc₁η⟩, c₂, ⟨hc₂, hc₂η⟩, h₁, h₂⟩ :=
    deriv_le_zero_mem hf hη hmin hp hq hz (by linarith)
  refine ⟨⟨hc₁.1.trans_le hc₁.2, hc₂.1.trans_lt hc₂.2⟩, c₁, c₂, hc₁.1, hc₁.2.trans hc₂.1, hc₂.2,
    h₁, h₂, ?_⟩
  have hanti := antitoneOn_of_deriv_nonpos_ends hf h3 h₁.le h₂.le
  have hc₁₂ : c₁ ≤ c₂ := hc₁.2.trans hc₂.1
  have hzI : z ∈ Icc c₁ c₂ := ⟨hc₁.2, hc₂.1⟩
  have hηI : η ∈ Icc c₁ c₂ := ⟨hc₁η, hc₂η⟩
  have htilt : ∀ {a b : ℝ}, a ≤ b → deriv f a + s ≤ 0 → deriv f b + s ≤ 0 →
      f b + s * (b - η) ≤ f a + s * (a - η) := by
    intro a b hab ha hb
    have := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) hf.continuous.continuousOn
      (hf.differentiable (by norm_num)).differentiableOn (C := -s) (fun x hx ↦ by
        have hx' : x ∈ Icc a b := interior_subset hx
        have := ((((strictConvexOn_deriv hf h3).convexOn.convex_le (-s)).ordConnected).out
          ⟨trivial, by linarith⟩ ⟨trivial, by linarith⟩ hx').2
        linarith) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    nlinarith
  have hηs : deriv f η + s ≤ 0 := by linarith [isMinOn_iff.1 hmin z hz]
  rcases le_total z η with h | h
  · have h₃ := htilt h hzs hηs
    have h₄ := hanti hηI (right_mem_Icc.2 hc₁₂) hc₂η
    have h₅ := hanti (left_mem_Icc.2 hc₁₂) hzI hc₁.2
    exact ⟨by simp at h₃; linarith, by nlinarith⟩
  · have h₃ := htilt h hηs hzs
    have h₄ := hanti (left_mem_Icc.2 hc₁₂) hηI hc₁η
    have h₅ := hanti hzI (right_mem_Icc.2 hc₁₂) hc₂.1
    exact ⟨by nlinarith, by simp at h₃; linarith⟩

variable (hcrit : ∀ c ∈ Icc p q, deriv f c = 0 → f c ∈ Ioo v₀ v₁)
include hcrit

/-- A level outside the gap is taken only rising. -/
theorem deriv_pos_of_level {x v : ℝ} (hx : x ∈ Icc p q) (hv : v ∉ Ioo v₀ v₁) (hfx : f x = v) :
    0 < deriv f x := by
  by_contra! hle
  obtain ⟨-, c₁, ⟨hc₁, -⟩, c₂, ⟨hc₂, -⟩, h₁, h₂⟩ :=
    deriv_le_zero_mem hf hη hmin hp hq hx hle
  have hanti := antitoneOn_of_deriv_nonpos_ends hf h3 h₁.le h₂.le
  have hxI : x ∈ Icc c₁ c₂ := ⟨hc₁.2, hc₂.1⟩
  have h₅ := hanti (left_mem_Icc.2 (hc₁.2.trans hc₂.1)) hxI hc₁.2
  have h₆ := hanti hxI (right_mem_Icc.2 (hc₁.2.trans hc₂.1)) hc₂.1
  exact hv ⟨(hcrit c₂ ⟨hx.1.trans hc₂.1, hc₂.2.le⟩ h₂).1.trans_le (h₆.trans_eq hfx),
    hfx.symm.trans_le h₅ |>.trans_lt (hcrit c₁ ⟨hc₁.1.le, hc₁.2.trans hx.2⟩ h₁).2⟩

/-- A level outside the gap is taken at most once. -/
theorem eq_of_level {x y v : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hv : v ∉ Ioo v₀ v₁)
    (hfx : f x = v) (hfy : f y = v) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx hfy hfx (le_of_not_ge hxy)).symm
  by_contra hne
  have hlt : x < y := hxy.lt_of_ne hne
  have hc := hf.continuous.continuousOn (s := Icc x y)
  have hd : ∀ w, HasDerivAt f (deriv f w) w := fun w ↦
    (hf.differentiable (by norm_num) w).hasDerivAt
  -- just right of `x` the values are above the level, just left of `y` below it
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ Ioo x y, v < f a := by
    have h := ((hasDerivAt_iff_tendsto_slope.1 (hd x)).mono_left
      (nhdsWithin_mono x fun z (hz : z ∈ Ioi x) ↦ hz.ne')).eventually_const_lt
        (deriv_pos_of_level hf h3 hη hmin hp hq hcrit hx hv hfx)
    obtain ⟨a, ha, hax⟩ := (h.and (Ioo_mem_nhdsGT hlt)).exists
    refine ⟨a, hax, ?_⟩
    rw [slope_def_field, hfx, div_pos_iff_of_pos_right (sub_pos.2 hax.1)] at ha
    linarith
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ Ioo x y, f b < v := by
    have h := ((hasDerivAt_iff_tendsto_slope.1 (hd y)).mono_left
      (nhdsWithin_mono y fun z (hz : z ∈ Iio y) ↦ hz.ne)).eventually_const_lt
        (deriv_pos_of_level hf h3 hη hmin hp hq hcrit hy hv hfy)
    obtain ⟨b, hb, hby⟩ := (h.and (Ioo_mem_nhdsLT hlt)).exists
    refine ⟨b, hby, ?_⟩
    rw [slope_comm, slope_def_field, hfy, div_pos_iff_of_pos_right (sub_pos.2 hby.2)] at hb
    linarith
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hc
  obtain ⟨m, hm, hmin'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hc
  have hMv : v < f M := ha'.trans_le (isMaxOn_iff.1 hmax a (Ioo_subset_Icc_self ha))
  have hmv : f m < v := (isMinOn_iff.1 hmin' b (Ioo_subset_Icc_self hb)).trans_lt hb'
  have hMi : M ∈ Ioo x y := ⟨hM.1.lt_of_ne fun e ↦ hMv.ne' (e ▸ hfx),
    hM.2.lt_of_ne fun e ↦ hMv.ne' (e.symm ▸ hfy)⟩
  have hmi : m ∈ Ioo x y := ⟨hm.1.lt_of_ne fun e ↦ hmv.ne (e ▸ hfx),
    hm.2.lt_of_ne fun e ↦ hmv.ne (e.symm ▸ hfy)⟩
  have hsub : Ioo x y ⊆ Icc p q := fun w hw ↦ ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
  exact hv ⟨(hcrit m (hsub hmi) (hmin'.isLocalMin (Icc_mem_nhds hmi.1 hmi.2)).deriv_eq_zero).1.trans
      hmv, hMv.trans
    (hcrit M (hsub hMi) (hmax.isLocalMax (Icc_mem_nhds hMi.1 hMi.2)).deriv_eq_zero).2⟩

end Convex

/-- The functions with positive third derivative and given critical points and values form a
convex set. -/
theorem convex_setOf_birth_normalised (c₁ c₂ w₁ w₂ : ℝ) :
    Convex ℝ {f : ℝ → ℝ | ContDiff ℝ 3 f ∧ (∀ x, 0 < iteratedDeriv 3 f x) ∧ deriv f c₁ = 0 ∧
      deriv f c₂ = 0 ∧ f c₁ = w₁ ∧ f c₂ = w₂} := by
  rintro f ⟨hf, hf3, hf₁, hf₂, hf₃, hf₄⟩ g ⟨hg, hg3, hg₁, hg₂, hg₃, hg₄⟩ u v hu hv huv
  have hd : ∀ c, deriv (u • f + v • g) c = u * deriv f c + v * deriv g c := fun c ↦ by
    rw [show u • f + v • g = fun x ↦ u * f x + v * g x from rfl,
      deriv_fun_add ((hf.differentiable (by norm_num) c).const_mul u)
        ((hg.differentiable (by norm_num) c).const_mul v),
      deriv_const_mul_field, deriv_const_mul_field]
  refine ⟨(hf.const_smul u).add (hg.const_smul v), fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [show u • f + v • g = fun x ↦ u * f x + v * g x from rfl,
      iteratedDeriv_fun_add (contDiffAt_const.mul hf.contDiffAt)
        (contDiffAt_const.mul hg.contDiffAt),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    exact (convex_Ioi (0 : ℝ)) (hf3 x) (hg3 x) hu hv huv
  · rw [hd, hf₁, hg₁]; simp
  · rw [hd, hf₂, hg₂]; simp
  · simp [hf₃, hg₃, ← add_mul, huv]
  · simp [hf₄, hg₄, ← add_mul, huv]

/-- The cubic with critical points `c₁`, `c₂` and values `w₁`, `w₂` there. -/
noncomputable def birthCubic (c₁ c₂ w₁ w₂ : ℝ) (x : ℝ) : ℝ :=
  (w₁ + w₂) / 2 + (w₁ - w₂) / 4 *
    (((2 * x - c₁ - c₂) / (c₂ - c₁)) ^ 3 - 3 * ((2 * x - c₁ - c₂) / (c₂ - c₁)))

/-- The cubic has the given critical points and values and positive third derivative. -/
theorem birthCubic_mem {c₁ c₂ w₁ w₂ : ℝ} (hc : c₁ < c₂) (hw : w₂ < w₁) :
    birthCubic c₁ c₂ w₁ w₂ ∈ {f : ℝ → ℝ | ContDiff ℝ 3 f ∧ (∀ x, 0 < iteratedDeriv 3 f x) ∧
      deriv f c₁ = 0 ∧ deriv f c₂ = 0 ∧ f c₁ = w₁ ∧ f c₂ = w₂} := by
  have hd : c₂ - c₁ ≠ 0 := (sub_pos.2 hc).ne'
  set t : ℝ → ℝ := fun x ↦ (2 * x - c₁ - c₂) / (c₂ - c₁)
  set K := (w₁ - w₂) / 4
  set r := 2 / (c₂ - c₁)
  have ht : ∀ x, HasDerivAt t r x := fun x ↦ by
    simpa using ((((hasDerivAt_id x).const_mul 2).sub_const c₁).sub_const c₂).div_const (c₂ - c₁)
  have h₁ : deriv (birthCubic c₁ c₂ w₁ w₂) = fun x ↦ K * (3 * t x ^ 2 * r - 3 * r) := by
    funext x
    refine (((((ht x).fun_pow 3).sub ((ht x).const_mul 3)).const_mul K).const_add
      ((w₁ + w₂) / 2)).deriv.trans ?_
    ring
  have h₂ : deriv (deriv (birthCubic c₁ c₂ w₁ w₂)) = fun x ↦ K * (6 * t x * r ^ 2) := by
    funext x
    rw [h₁]
    refine (((((ht x).fun_pow 2).const_mul 3).mul_const r).sub_const (3 * r)
      |>.const_mul K).deriv.trans ?_
    ring
  have hK : 0 < K := by simp only [K]; linarith
  have hr : 0 < r := div_pos two_pos (sub_pos.2 hc)
  have hc₁ : t c₁ = -1 := by simp only [t]; field_simp; ring
  have hc₂ : t c₂ = 1 := by simp only [t]; field_simp; ring
  refine ⟨by unfold birthCubic; fun_prop, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h₂,
      ((((ht x).const_mul 6).mul_const (r ^ 2)).const_mul K).deriv]
    positivity
  · rw [h₁]; simp [hc₁]
  · rw [h₁]; simp [hc₂]
  · show (w₁ + w₂) / 2 + K * (t c₁ ^ 3 - 3 * t c₁) = w₁
    rw [hc₁]; ring
  · show (w₁ + w₂) / 2 + K * (t c₂ ^ 3 - 3 * t c₂) = w₂
    rw [hc₂]; ring

/-- A level above both critical values is taken once to the right of the critical points, and
nowhere else. -/
theorem existsUnique_level_gt (hf : ContDiff ℝ 3 f) (h3 : ∀ x, 0 < iteratedDeriv 3 f x)
    {c₁ c₂ v : ℝ} (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) (hv : f c₁ < v) :
    ∃ x, c₂ < x ∧ f x = v ∧ ∀ y, f y = v → y = x := by
  have hanti := antitoneOn_of_deriv_nonpos_ends hf h3 h₁.le h₂.le
  have hpos := fun {x} ↦ deriv_pos_of_outside hf h3 hc h₁ h₂ (x := x)
  have hd := (hf.differentiable (by norm_num))
  have hright : StrictMonoOn f (Ici c₂) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hf.continuous.continuousOn fun x hx ↦ hpos (Or.inr (by rwa [interior_Ici] at hx))
  have hleft : StrictMonoOn f (Iic c₁) := strictMonoOn_of_deriv_pos (convex_Iic _)
    hf.continuous.continuousOn fun x hx ↦ hpos (Or.inl (by rwa [interior_Iic] at hx))
  have hv₂ : f c₂ < v := (hanti (left_mem_Icc.2 hc.le) (right_mem_Icc.2 hc.le) hc.le).trans_lt hv
  set C := deriv f (c₂ + 1)
  have hC : 0 < C := hpos (Or.inr (by linarith))
  have hconv := strictConvexOn_deriv hf h3
  obtain ⟨X, hXc, hX⟩ : ∃ X, c₂ + 1 ≤ X ∧ v ≤ f X := by
    refine ⟨c₂ + 1 + max ((v - f (c₂ + 1)) / C) 0, le_add_of_nonneg_right (le_max_right _ _), ?_⟩
    have h := (convex_Ici (c₂ + 1)).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      hd.differentiableOn (C := C) (fun x hx ↦ by
        rw [interior_Ici] at hx
        by_contra! hlt
        have := hconv.lt_on_openSegment trivial trivial
          (show c₂ < x by linarith [mem_Ioi.1 hx]).ne
          (by rw [openSegment_eq_Ioo (show c₂ < x by linarith [mem_Ioi.1 hx])]
              exact ⟨lt_add_one c₂, hx⟩)
        rw [h₂] at this
        exact absurd this (not_lt.2 (max_le hC.le hlt.le)))
      (c₂ + 1) (mem_Ici.2 le_rfl) (c₂ + 1 + max ((v - f (c₂ + 1)) / C) 0)
      (mem_Ici.2 (le_add_of_nonneg_right (le_max_right _ _)))
      (le_add_of_nonneg_right (le_max_right _ _))
    have : v - f (c₂ + 1) ≤ C * max ((v - f (c₂ + 1)) / C) 0 := by
      rw [← div_le_iff₀' hC]
      exact le_max_left _ _
    rw [add_sub_cancel_left] at h
    linarith
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Ioc (show c₂ ≤ X by linarith)
    hf.continuous.continuousOn (⟨hv₂, hX⟩ : v ∈ Ioc (f c₂) (f X))
  refine ⟨x, hx.1, hxv, fun y hy ↦ ?_⟩
  rcases lt_or_ge c₂ y with hy' | hy'
  · exact hright.injOn hy'.le hx.1.le (hy.trans hxv.symm)
  · exfalso
    rcases le_total y c₁ with h | h
    · exact (hleft.monotoneOn h (mem_Iic.2 le_rfl) h).not_gt (hy ▸ hv)
    · exact (hanti (left_mem_Icc.2 hc.le) ⟨h, hy'⟩ h).not_gt (hy ▸ hv)

/-- A level below both critical values is taken once to the left of the critical points, and
nowhere else. -/
theorem existsUnique_level_lt (hf : ContDiff ℝ 3 f) (h3 : ∀ x, 0 < iteratedDeriv 3 f x)
    {c₁ c₂ v : ℝ} (hc : c₁ < c₂) (h₁ : deriv f c₁ = 0) (h₂ : deriv f c₂ = 0) (hv : v < f c₂) :
    ∃ x, x < c₁ ∧ f x = v ∧ ∀ y, f y = v → y = x := by
  set g : ℝ → ℝ := fun x ↦ -f (-x)
  have hd : ∀ x, deriv g x = deriv f (-x) := fun x ↦ by
    simp only [g, deriv.fun_neg, deriv_comp_neg, neg_neg]
  obtain ⟨x, hx, hxv, huniq⟩ := existsUnique_level_gt (f := g) (hf.comp contDiff_neg).neg
    (fun x ↦ by
      have : iteratedDeriv 3 g x = iteratedDeriv 3 f (-x) := by
        simp only [g, iteratedDeriv_fun_neg, iteratedDeriv_comp_neg]
        norm_num
      exact this ▸ h3 (-x))
    (c₁ := -c₂) (c₂ := -c₁) (v := -v) (neg_lt_neg hc) (by rw [hd, neg_neg, h₂])
    (by rw [hd, neg_neg, h₁]) (by simpa [g] using hv)
  refine ⟨-x, by linarith, neg_inj.1 hxv, fun y hy ↦ ?_⟩
  rw [← huniq (-y) (by simp [g, hy]), neg_neg]

section Continuity

variable {P : Type*} [TopologicalSpace P]

/-- A point at which a continuous family of functions changes sign is continuous. -/
theorem continuous_of_sign_change {F : ℝ × P → ℝ} (hF : Continuous F) {a b ξ : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hξ : ∀ s, ξ s ∈ Ioo (a s) (b s))
    (hneg : ∀ s, ∀ x ∈ Ioo (a s) (ξ s), F (x, s) < 0)
    (hpos : ∀ s, ∀ x ∈ Ioo (ξ s) (b s), 0 < F (x, s)) : Continuous ξ := by
  refine continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨x, hx₁, hx₂⟩ := exists_between (max_lt hl (hξ s₀).1)
    rw [max_lt_iff] at hx₁
    filter_upwards [continuousAt_const.eventually_lt hb.continuousAt (hx₂.trans (hξ s₀).2),
      (hF.comp (Continuous.prodMk_right x)).continuousAt.eventually_lt continuousAt_const
        (hneg s₀ x ⟨hx₁.2, hx₂⟩)] with s hs (hFs : F (x, s) < 0)
    exact hx₁.1.trans_le (not_lt.1 fun h ↦ (hpos s x ⟨h, hs⟩).not_gt hFs)
  · obtain ⟨x, hx₂, hx₁⟩ := exists_between (lt_min hu (hξ s₀).2)
    rw [lt_min_iff] at hx₁
    filter_upwards [ha.continuousAt.eventually_lt continuousAt_const ((hξ s₀).1.trans hx₂),
      continuousAt_const.eventually_lt (hF.comp (Continuous.prodMk_right x)).continuousAt
        (hpos s₀ x ⟨hx₂, hx₁.2⟩)] with s hs (hFs : 0 < F (x, s))
    exact (not_lt.1 fun h ↦ (hneg s x ⟨hs, h⟩).not_gt hFs).trans_lt hx₁.1

/-- The least point of a continuous family of functions on a moving interval is continuous when it
is unique. -/
theorem continuous_of_isMinOn_Icc {F : ℝ × P → ℝ} (hF : Continuous F) {a b η : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hη : ∀ s, η s ∈ Icc (a s) (b s))
    (hmin : ∀ s, IsMinOn (fun x ↦ F (x, s)) (Icc (a s) (b s)) (η s))
    (huniq : ∀ s, ∀ x ∈ Icc (a s) (b s),
      IsMinOn (fun x ↦ F (x, s)) (Icc (a s) (b s)) x → x = η s) : Continuous η := by
  set G : Set (ℝ × P) := {z | z.1 ∈ Icc (a z.2) (b z.2) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    F z ≤ F (a z.2 + t * (b z.2 - a z.2), z.2)}
  have hG : IsClosed G := by
    have e : G = {z : ℝ × P | a z.2 ≤ z.1} ∩ {z | z.1 ≤ b z.2} ∩
        ⋂ t ∈ Icc (0 : ℝ) 1, {z | F z ≤ F (a z.2 + t * (b z.2 - a z.2), z.2)} :=
      Set.ext fun z ↦ by simp [G]
    rw [e]
    exact ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst
      (by fun_prop))).inter (isClosed_biInter fun t _ ↦ isClosed_le hF (by fun_prop))
  have hGeq : ∀ z : ℝ × P, z ∈ G ↔ z.1 = η z.2 := by
    rintro ⟨x, s⟩
    refine ⟨fun ⟨hx, h⟩ ↦ huniq s x hx fun y hy ↦ ?_, fun h ↦ ?_⟩
    · rcases ((hx.1.trans hx.2).eq_or_lt) with he | hlt
      · obtain rfl : y = x := le_antisymm (hy.2.trans (he.symm.trans_le hx.1))
          (hx.2.trans (he.symm.trans_le hy.1))
        exact le_refl (F (y, s))
      · have := h ((y - a s) / (b s - a s)) ⟨div_nonneg (by linarith [hy.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
        rwa [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel] at this
    · obtain rfl : x = η s := h
      refine ⟨hη s, fun t ht ↦ hmin s ?_⟩
      have h₀ : a s ≤ b s := (hη s).1.trans (hη s).2
      constructor <;> nlinarith [ht.1, ht.2]
  refine continuous_iff_continuousAt.2 fun s₀ ↦ tendsto_def.2 fun U hU ↦ ?_
  obtain ⟨V, hVU, hV, hηV⟩ := mem_nhds_iff.1 hU
  set K := Icc (a s₀ - 1) (b s₀ + 1) ∩ Vᶜ
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.inter_right hV.isClosed_compl)
  have hbad : IsClosed (Prod.snd '' ((fun z : K × P ↦ ((z.1 : ℝ), z.2)) ⁻¹' G)) :=
    isClosedMap_snd_of_compactSpace _
      (hG.preimage (continuous_subtype_val.fst'.prodMk continuous_snd))
  have hs₀ : s₀ ∉ Prod.snd '' ((fun z : K × P ↦ ((z.1 : ℝ), z.2)) ⁻¹' G) := by
    rintro ⟨⟨⟨x, hx⟩, s⟩, hz, he⟩
    obtain rfl : s = s₀ := he
    have hxη : x = η s := (hGeq (x, s)).1 hz
    exact hx.2 (hxη ▸ hηV)
  filter_upwards [hbad.isOpen_compl.mem_nhds hs₀,
    continuousAt_const.eventually_lt ha.continuousAt (show a s₀ - 1 < a s₀ by linarith),
    hb.continuousAt.eventually_lt continuousAt_const (show b s₀ < b s₀ + 1 by linarith)]
    with s hs hs₁ hs₂
  refine hVU (by_contra fun hn ↦ hs ⟨(⟨η s, ⟨⟨?_, ?_⟩, hn⟩⟩, s), (hGeq _).2 rfl, rfl⟩)
  · exact hs₁.le.trans (hη s).1
  · exact (hη s).2.trans hs₂.le

end Continuity

end CobordismLow.Sites
