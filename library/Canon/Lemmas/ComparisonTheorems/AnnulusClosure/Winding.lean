/-
The closure of an oriented n-tangle winds n times around the axis.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wrap
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian

/-!
# The winding number of the closure of a tangle

A closed curve that crosses a radius of the annulus in the positive direction only winds around the
axis as often as it does so.  The closure of an `n`-tangle crosses a radius in the part of the
annulus with the straight strands `n` times, once along each of them.

## Main results

* `ComparisonTheorems.AnnulusClosure.ncard_crossings`: the number of crossings in one period.
* `ComparisonTheorems.AnnulusClosure.IsClosure.hasWinding`: the winding number of a closure.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Function Homfly
open Homfly.Annulus (region)
open scoped ContDiff

variable {u : ℝ → ℝ} {c : ℝ}

/-- A function that crosses a level upwards only stays above it afterwards. -/
theorem lt_of_upward (hu : Differentiable ℝ u) (h : ∀ t, u t = c → 0 < deriv u t) {s t : ℝ}
    (hs : u s = c) (hst : s < t) : c < u t := by
  have hle : ∀ r, s ≤ r → c ≤ u r := fun r hr => by
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -u x)
      (f' := fun x => -deriv u x) (a := s) (b := r) (B := fun _ => -c) (B' := fun _ => 0)
      hu.continuous.neg.continuousOn (fun x _ => (hu x).hasDerivAt.neg.hasDerivWithinAt)
      (by simp [hs]) (fun x => hasDerivAt_const _ _)
      (fun x _ hx => neg_neg_of_pos (h x (neg_injective hx))) (right_mem_Icc.2 hr)
    linarith
  refine (hle t hst.le).lt_of_ne fun e => ?_
  have hmin : IsLocalMin u t := by
    filter_upwards [Ioi_mem_nhds hst] with r hr
    exact e ▸ hle r (mem_Ioi.1 hr).le
  exact (h t e.symm).ne' hmin.deriv_eq_zero

/-- A function that crosses a level upwards only stays below it before. -/
theorem gt_of_upward (hu : Differentiable ℝ u) (h : ∀ t, u t = c → 0 < deriv u t) {s t : ℝ}
    (ht : u t = c) (hst : s < t) : u s < c := by
  have := lt_of_upward (u := fun x => -u (-x)) (c := -c) (hu.comp differentiable_neg).neg
    (fun x hx => by
      have h1 : deriv (fun x => -u (-x)) x = deriv u (-x) := by
        rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      rw [h1]
      exact h _ (neg_injective hx)) (s := -t) (t := -s) (by simp [ht]) (neg_lt_neg hst)
  simp only [neg_neg] at this
  linarith

/-- **The number of crossings.** A function that grows by the integer `k` in each period and crosses
the levels `c + m` upwards only does so `k` times in a period. -/
theorem ncard_crossings (hu : Differentiable ℝ u) {k : ℤ} (hk : ∀ t, u (t + 1) = u t + k)
    (h : ∀ t (m : ℤ), u t = c + m → 0 < deriv u t) :
    {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, u t = c + m}.Finite ∧
      ({t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, u t = c + m}.ncard : ℤ) = k := by
  set S := {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, u t = c + m}
  set a := ⌈u 0 - c⌉
  have h1 : u 1 = u 0 + k := by simpa using hk 0
  have hF : ∀ {t : ℝ} {m : ℤ}, u t = c + m → ⌊u t - c⌋ = m := fun e => by simp [e]
  have hmem : (fun t => ⌊u t - c⌋) '' S = Ico a (a + k) := by
    ext m
    constructor
    · rintro ⟨t, ⟨⟨h0, ht⟩, m, hm⟩, rfl⟩
      simp only [hF hm]
      have e0 : u 0 ≤ c + m := by
        rcases h0.eq_or_lt with rfl | h0
        · exact hm.le
        · exact (gt_of_upward hu (fun t => h t m) hm h0).le
      have e1 := lt_of_upward hu (fun t => h t m) hm ht
      refine ⟨Int.ceil_le.2 (by linarith), ?_⟩
      have : m - k < a := Int.lt_ceil.2 (by push_cast; linarith)
      omega
    · rintro ⟨h0, hm⟩
      have e0 : u 0 ≤ c + m := by linarith [Int.ceil_le.1 h0]
      have e1 : c + m < u 1 := by
        have : m - k < a := by omega
        have := Int.lt_ceil.1 this
        push_cast at this
        linarith
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hu.continuous.continuousOn
        ⟨e0, e1.le⟩
      refine ⟨t, ⟨⟨ht.1, ht.2.lt_of_ne ?_⟩, m, e⟩, hF e⟩
      rintro rfl
      exact e1.ne' e
  have hinj : InjOn (fun t => ⌊u t - c⌋) S := by
    rintro s ⟨-, m, hm⟩ t ⟨-, m', hm'⟩ e
    simp only [hF hm, hF hm'] at e
    subst e
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd hm' (lt_of_upward hu (fun t => h t m) hm hst).ne'
    · exact hst
    · exact absurd hm (lt_of_upward hu (fun t => h t m) hm' hst).ne'
  have hk0 : 0 ≤ k := by
    by_contra! hneg
    have e1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have e2 : u 0 - c ≤ a := Int.le_ceil _
    have e3 : (a : ℝ) - 1 < u 0 - c := by linarith [Int.ceil_lt_add_one (u 0 - c)]
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hu.continuous.continuousOn
      (show c + ((a - 1 : ℤ) : ℝ) ∈ Icc (u 1) (u 0) by push_cast; constructor <;> linarith)
    have h0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; push_cast at e; linarith)
    have := gt_of_upward hu (fun t => h t (a - 1)) e h0
    push_cast at this
    linarith
  have hfin : S.Finite := Finite.of_finite_image (hmem ▸ finite_Ico a (a + k)) hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image, hmem, ← Finset.coe_Ico, ncard_coe_finset, Int.card_Ico]
  simpa using hk0

variable {n : ℕ}

/-- The framed points of a tangle lie over the closed rectangle, away from its left and its right
side. -/
theorem mem_box_of_mem_points (T : NTangle n) {q : EuclideanSpace ℝ (Fin 3) ×
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.1.points) :
    (0 < q.1 0 ∧ q.1 0 < n + 1) ∧ 0 ≤ q.1 1 ∧ q.1 1 ≤ 1 := by
  obtain ⟨-, -, -, -, -, ha, hc, h0, h1, -⟩ := T.2
  have hin : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ thickening (PlanarAlgebra.standardBox n) →
      (0 < p 0 ∧ p 0 < n + 1) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun hp => by
    have := (mem_thickening_standardBox n).1 hp
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩
  have hend : ∀ {p : EuclideanSpace ℝ (Fin 3)},
      p ∈ onPlane '' squareTop n ∪ onPlane '' squareBottom n →
        (0 < p 0 ∧ p 0 < n + 1) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := by
    rintro _ (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩) <;>
    · simp [onPlane]
      positivity
  rcases hq with hq | hq <;> obtain ⟨j, t, ht, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
  · rcases ht.1.eq_or_lt with rfl | ht0
    · exact hend (Or.inl (h0 ▸ mem_range_self j))
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hend (Or.inr (h1 ▸ mem_range_self j))
    exact hin (ha j t ⟨ht0, ht1⟩)
  · exact hin (hc j t)

/-- The velocity of a straight strand. -/
theorem deriv_downwards (c s : ℝ) :
    deriv (fun s : ℝ => (!₂[c, -s, 0] : EuclideanSpace ℝ (Fin 3))) s = !₂[0, -1, 0] := by
  have h : (fun s : ℝ => (!₂[c, -s, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun s => !₂[c, 0, 0] + s • !₂[0, -1, 0] := by
    funext s
    ext i
    fin_cases i <;> simp
  rw [h]
  simpa using (((hasDerivAt_id s).smul_const (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3))).const_add
    !₂[c, 0, 0]).deriv

/-- **The winding number of a closure.** A closure of an `n`-tangle winds `n` times around the
axis. -/
theorem IsClosure.hasWinding {T : NTangle n} {L : ClosedLink region} (h : IsClosure T L) :
    SkeinCount.HasWinding L n := by
  obtain ⟨T', -, -, hL⟩ := h
  have hf := L.2.isFramed
  set γ : Fin L.1.2.1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun j => (L.1.2.2.2 j).1
  have hs : ∀ j, ContDiff ℝ ∞ fun t => shadow (γ j t) := fun j =>
    SkeinCount.contDiff_shadow.comp (hf.contDiff j)
  choose g k hg hexp hper hint using fun j => SkeinCount.exists_log (hs j)
    (fun t => congrArg shadow (hf.periodic j t)) fun t h0 => by
      have := (Annulus.mem_thickening_region.1 (L.2.2.2.2.2.2.2.1 j t)).1
      rw [show shadow _ = 0 from h0, norm_zero] at this
      linarith
  set P : Fin n → EuclideanSpace ℝ (Fin 3) := fun i => wrap n !₂[(i : ℝ) + 1, -(1 / 2), 0]
  set r : Fin n → ℝ := fun i => 2 - ((i : ℝ) + 1) / (n + 1)
  have hr : ∀ i, 0 < r i := fun i => by
    have h1 : ((i : ℝ) + 1) / (n + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by
        have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
        linarith)
    simp only [r]
    linarith
  have hc0 : Real.cos (Real.pi * (1 + 2⁻¹)) = 0 := by
    rw [show Real.pi * (1 + 2⁻¹) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hs0 : Real.sin (Real.pi * (1 + 2⁻¹)) = -1 := by
    rw [show Real.pi * (1 + 2⁻¹) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hPr : ∀ i, P i = !₂[0, -r i, 0] := fun i => by
    ext k
    fin_cases k <;> simp [P, r, wrap, Braid.ClosedBraid.cyl, hc0, hs0]
  have hA : ∀ (j : Fin L.1.2.1) (t : ℝ) (m : ℤ), (g j t).im / (2 * Real.pi) = 3 / 4 + m →
      (∃ i, γ j t = P i) ∧ 0 < deriv (fun t => (g j t).im / (2 * Real.pi)) t := by
    intro j t m hm
    have him : (g j t).im = Real.pi * (1 + 2⁻¹) + m * (2 * Real.pi) := by
      rw [div_eq_iff (by positivity)] at hm
      rw [hm]
      ring
    have hre0 : γ j t 0 = 0 := by
      have := congrArg Complex.re (hexp j t)
      rw [Complex.exp_re, him, Real.cos_add_int_mul_two_pi, hc0, mul_zero] at this
      exact this.symm
    have him0 : γ j t 1 < 0 := by
      have := congrArg Complex.im (hexp j t)
      rw [Complex.exp_im, him, Real.sin_add_int_mul_two_pi, hs0, mul_neg_one] at this
      exact (this.symm.trans_lt (neg_neg_of_pos (Real.exp_pos _)))
    have hq : (γ j t, deriv (γ j) t, (L.1.2.2.2 j).2 t) ∈ L.1.points :=
      L.2.mem_points_iff.2 ⟨j, t, 1, 1, 0, one_pos, one_pos, by simp [γ]⟩
    rw [hL] at hq
    obtain ⟨q, hq | ⟨hq, hq1⟩, he⟩ := hq
    · obtain ⟨⟨-, h0⟩, h1, h2⟩ := mem_box_of_mem_points T' hq
      have h3 : q.1 0 / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 h0
      have h4 : (2 - q.1 0 / ((n : ℝ) + 1)) * Real.sin (Real.pi * (1 - q.1 1)) = γ j t 1 :=
        congrArg (fun q => q.1 1) he
      have h5 : 0 ≤ Real.sin (Real.pi * (1 - q.1 1)) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (by linarith))
        (mul_le_of_le_one_right Real.pi_pos.le (by linarith))
      exact absurd him0 (h4 ▸ not_lt.2 (mul_nonneg (by linarith) h5))
    · obtain ⟨i, s, -, a, e, b, ha, -, rfl⟩ := mem_iUnion.1 hq
      have hs1 : 0 ≤ s ∧ s ≤ 1 := by simpa using hq1.symm
      have h0 : r i * Real.cos (Real.pi * (1 + s)) = γ j t 0 := by
        simpa [pushPoints, wrap, Braid.ClosedBraid.cyl] using congrArg (fun q => q.1 0) he
      have hs2 : s = 1 / 2 := by
        rw [hre0, mul_eq_zero, or_iff_right (hr i).ne', mul_add, mul_one, add_comm,
          Real.cos_add_pi, neg_eq_zero, ← Real.cos_pi_div_two] at h0
        have := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le hs1.1,
          mul_le_of_le_one_right Real.pi_pos.le hs1.2⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h0
        field_simp at this
        linarith
      subst hs2
      refine ⟨⟨i, (congrArg Prod.fst he).symm⟩, ?_⟩
      have h1 : a * (r i * Real.pi) = deriv (γ j) t 0 := by
        simpa [pushPoints, fderiv_wrap, deriv_downwards, hs0, hc0] using
          congrArg (fun q => q.2.1 0) he
      have hgt := ((hg j).differentiable (by simp) t).hasDerivAt
      have hx : HasDerivAt (fun t => (g j t).re) (deriv (g j) t).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hgt
      have hy : HasDerivAt (fun t => (g j t).im) (deriv (g j) t).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hgt
      have hz : HasDerivAt (fun t => γ j t 0) (deriv (γ j) t 0) t :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hf.contDiff j).differentiable (by simp) t).hasDerivAt
      have h2 := (hx.exp.mul hy.cos).unique (hz.congr_of_eventuallyEq (.of_forall fun t =>
        (Complex.exp_re _).symm.trans (congrArg Complex.re (hexp j t))))
      rw [him, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hc0, hs0, ← h1] at h2
      rw [(hy.div_const (2 * Real.pi)).deriv]
      refine div_pos ?_ Real.two_pi_pos
      have h3 : 0 < a * (r i * Real.pi) := mul_pos ha (mul_pos (hr i) Real.pi_pos)
      rw [← h2] at h3
      simpa [Real.exp_pos] using h3
  have hB : ∀ i, ∃ j, ∃ t ∈ Ico (0 : ℝ) 1, γ j t = P i ∧
      ∃ m : ℤ, (g j t).im / (2 * Real.pi) = 3 / 4 + m := by
    intro i
    have hq : pushPoints (wrap n) (!₂[(i : ℝ) + 1, -(1 / 2), 0], !₂[0, -1, 0], vertical) ∈
        L.1.points := by
      rw [hL]
      refine mem_image_of_mem _ (Or.inr ⟨mem_iUnion.2 ⟨i, 1 / 2, mem_univ _, 1, 1, 0, one_pos,
        one_pos, ?_⟩, by norm_num⟩)
      rw [deriv_downwards]
      simp
    obtain ⟨j, t, _, _, _, -, -, he⟩ := L.2.mem_points_iff.1 hq
    have he' : γ j (Int.fract t) = P i := by
      have h1 : γ j (Int.fract t) = γ j t := by
        rw [Int.fract]
        simpa using (hf.periodic j).sub_int_mul_eq (x := t) ⌊t⌋
      exact h1.trans (congrArg Prod.fst he).symm
    refine ⟨j, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, he', ?_⟩
    have h1 : Complex.exp (g j (Int.fract t)) =
        Complex.exp (Real.log (r i) + (Real.pi * (1 + 2⁻¹) : ℝ) * Complex.I) := by
      rw [hexp, he', hPr, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hr i),
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc0, hs0]
      apply Complex.ext <;> simp [shadow]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨m, ?_⟩
    rw [hm, div_eq_iff (by positivity)]
    simp
    ring
  have hP : Injective P := fun i i' h => by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simp only [hPr] at h1
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simpa [r, div_left_inj' hn, Fin.val_inj] using h1
  have hcard := fun j => ncard_crossings (u := fun t => (g j t).im / (2 * Real.pi)) (c := 3 / 4)
    (k := k j) ((Complex.imCLM.differentiable.comp ((hg j).differentiable (by simp))).div_const _)
    (fun t => by
      rw [hper]
      simp
      field_simp) fun t m ht => (hA j t m ht).2
  choose J t ht hJ hm using hB
  have hbij : Bijective (fun i => ⟨J i, t i, ht i, hm i⟩ : Fin n → Σ j,
      {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, (g j t).im / (2 * Real.pi) = 3 / 4 + m}) := by
    refine ⟨fun i i' h => hP ?_, ?_⟩
    · rw [← hJ, ← hJ]
      exact congrArg (fun x : Σ j,
        {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, (g j t).im / (2 * Real.pi) = 3 / 4 + m} => γ x.1 x.2) h
    · rintro ⟨j, s, hs, m, hm'⟩
      obtain ⟨i, hi⟩ := (hA j s m hm').1
      obtain ⟨rfl, rfl⟩ := L.2.2.2.2.1 (J i) j (t i) (ht i) s hs ((hJ i).trans hi.symm)
      exact ⟨i, rfl⟩
  have hsum : ∑ j, k j = n := by
    have : ∀ j, Finite {t ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, (g j t).im / (2 * Real.pi) = 3 / 4 + m} :=
      fun j => (hcard j).1
    have h1 := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_sigma, Nat.card_fin] at h1
    rw [h1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => (hcard j).2.symm
  rw [SkeinCount.HasWinding, Finset.sum_congr rfl fun j _ => hint j, ← Finset.mul_sum]
  exact_mod_cast congrArg (fun m : ℤ => 2 * (Real.pi : ℂ) * Complex.I * m) hsum

end ComparisonTheorems.AnnulusClosure
