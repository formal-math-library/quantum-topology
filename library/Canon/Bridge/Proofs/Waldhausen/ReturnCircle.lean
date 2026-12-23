/-
A circle of the surface off the rims for the closed curve of a return.
-/
import Canon.Bridge.Proofs.Waldhausen.PairLoop

/-!
# The circle of a return

An arc that returns to a rim is shortened to leave and enter a thin strip about the rim, and is
closed up by an arc of the circle of that strip on its side.  The circle obtained misses all
rims, and in the union of itself, the strip and the disc it is homotopic to the arc closed up
along the rim.

* `WaldhausenSphere.pairMap γ β`: two paths as a map of the unit circle.
* `WaldhausenSphere.isNullPair_iff_of_homotopy`: null pairs along homotopies of pairs.
* `WaldhausenSphere.DiscSystem.Return.exists_circle`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- Two paths as a map of the unit circle, the first on its upper and the second on its lower
half. -/
def pairMap (γ β : ℝ → N) (z : ℂ) : N :=
  if 0 ≤ z.im then γ (Real.arccos z.re / π) else β (Real.arccos (-z.re) / π)

/-- The arccosine divided by `π` lies in the unit interval. -/
private theorem arccos_div_mem (x : ℝ) : Real.arccos x / π ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg x) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi x)⟩

/-- A complex number of norm one has squared parts adding up to one. -/
private theorem re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  linarith [sq z.re, sq z.im]

/-- The unit complex number at angle `s π` has the cosine and the sine of that angle as parts. -/
private theorem exp_upper (s : ℝ) :
    (Complex.exp (((s * π : ℝ) : ℂ) * Complex.I)).re = Real.cos (s * π) ∧
      (Complex.exp (((s * π : ℝ) : ℂ) * Complex.I)).im = Real.sin (s * π) :=
  ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

omit [TopologicalSpace N] in
/-- The first path runs on the upper half. -/
theorem pairMap_upper (γ β : ℝ → N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pairMap γ β (Complex.exp (((s * π : ℝ) : ℂ) * Complex.I)) = γ s := by
  have h0 : 0 ≤ s * π := mul_nonneg hs.1 Real.pi_pos.le
  have h1 : s * π ≤ π := mul_le_of_le_one_left Real.pi_pos.le hs.2
  rw [pairMap, (exp_upper s).1, (exp_upper s).2,
    if_pos (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1), Real.arccos_cos h0 h1,
    mul_div_assoc, div_self Real.pi_ne_zero, mul_one]

omit [TopologicalSpace N] in
/-- The second path runs on the lower half. -/
theorem pairMap_lower {γ β : ℝ → N} (h₁ : γ 1 = β 0) (h₀ : β 1 = γ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pairMap γ β (Complex.exp (((π + s * π : ℝ) : ℂ) * Complex.I)) = β s := by
  have hb0 : 0 ≤ s * π := mul_nonneg hs.1 Real.pi_pos.le
  have hb1 : s * π ≤ π := mul_le_of_le_one_left Real.pi_pos.le hs.2
  rw [pairMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm π,
    Real.cos_add_pi, Real.sin_add_pi, neg_neg, Real.arccos_cos hb0 hb1]
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [Real.pi_ne_zero, h₁]
  rcases hs.2.eq_or_lt with rfl | hs1
  · simp [h₀]
  have : 0 < Real.sin (s * π) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hs0 Real.pi_pos)
    (mul_lt_of_lt_one_left Real.pi_pos hs1)
  rw [if_neg (by linarith), mul_div_assoc, div_self Real.pi_ne_zero, mul_one]

omit [TopologicalSpace N] in
/-- Every value is one of the two paths. -/
theorem exists_pairMap_eq (γ β : ℝ → N) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      (pairMap γ β z = γ s ∧ z = Complex.exp (((s * π : ℝ) : ℂ) * Complex.I)) ∨
        (pairMap γ β z = β s ∧ z = Complex.exp (((π + s * π : ℝ) : ℂ) * Complex.I)) := by
  have hzz := re_sq_add_im_sq hz
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz.le
  obtain ⟨hre0, hre1⟩ := abs_le.1 hre
  by_cases him : 0 ≤ z.im
  · refine ⟨_, arccos_div_mem z.re, Or.inl ⟨by rw [pairMap, if_pos him], ?_⟩⟩
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre0 hre1]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, eq_comm, Real.sqrt_eq_iff_eq_sq
        (by nlinarith) him]
      linarith
  · refine ⟨_, arccos_div_mem (-z.re), Or.inr ⟨by rw [pairMap, if_neg him], ?_⟩⟩
    rw [div_mul_cancel₀ _ Real.pi_ne_zero, add_comm π]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_add_pi,
        Real.cos_arccos (by linarith) (by linarith), neg_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_add_pi, Real.sin_arccos, neg_sq, eq_comm,
        neg_eq_iff_eq_neg, Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith)]
      linarith [neg_sq z.im]

/-- A null pair is a disc on the circle of the two paths. -/
theorem isNullPair_iff_pairMap {A : Set N} {γ β : ℝ → N} (h₁ : γ 1 = β 0)
    (h₀ : β 1 = γ 0) : IsNullPair A γ β ↔
      ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
        EqOn F (pairMap γ β) (sphere 0 1) := by
  refine exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h z hz => ?_, fun h s hs => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩ :=
      exists_pairMap_eq γ β (mem_sphere_zero_iff_norm.1 hz)
    · rw [he, (h s hs).1]
    · rw [he, (h s hs).2]
  · rw [h (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)),
      pairMap_upper γ β hs]
  · rw [h (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)),
      pairMap_lower h₁ h₀ hs]

/-- Pairs of paths homotopic in a set have null images together. -/
theorem isNullPair_iff_of_homotopy {C A : Set N} {φ : N → N} (hφ : ContinuousOn φ C)
    (hφA : MapsTo φ C A) {Γ B : ℝ × ℝ → N}
    (hΓ : ContinuousOn Γ (Icc 0 1 ×ˢ Icc 0 1)) (hB : ContinuousOn B (Icc 0 1 ×ˢ Icc 0 1))
    (hΓC : MapsTo Γ (Icc 0 1 ×ˢ Icc 0 1) C) (hBC : MapsTo B (Icc 0 1 ×ˢ Icc 0 1) C)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, Γ (s, 1) = B (s, 0))
    (h₀ : ∀ s ∈ Icc (0 : ℝ) 1, B (s, 1) = Γ (s, 0)) :
    IsNullPair A (fun r => φ (Γ (0, r))) (fun r => φ (B (0, r))) ↔
      IsNullPair A (fun r => φ (Γ (1, r))) (fun r => φ (B (1, r))) := by
  let H : ℝ × ℂ → N := fun p =>
    pairMap (fun r => φ (Γ (p.1, r))) (fun r => φ (B (p.1, r))) p.2
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1, ∀ x : ℝ,
      (p.1, Real.arccos x / π) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp x => ⟨hp.1, arccos_div_mem x⟩
  have hr : Continuous fun p : ℝ × ℂ => (p.1, Real.arccos p.2.re / π) :=
    continuous_fst.prodMk
      ((Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_snd)).div_const _)
  have hl : Continuous fun p : ℝ × ℂ => (p.1, Real.arccos (-p.2.re) / π) :=
    continuous_fst.prodMk
      ((Real.continuous_arccos.comp
        (Complex.continuous_re.comp continuous_snd).neg).div_const _)
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ sphere 0 1) := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have him : 0 = p.2.im := frontier_le_subset_eq continuous_const
        (Complex.continuous_im.comp continuous_snd) hp.2
      have hsq := re_sq_add_im_sq (mem_sphere_zero_iff_norm.1 hp.1.2)
      rw [← him] at hsq
      rcases sq_eq_one_iff.1 (show p.2.re ^ 2 = 1 by linarith) with h | h
      · simp only [h, Real.arccos_one, Real.arccos_neg_one, zero_div,
          div_self Real.pi_ne_zero, h₀ p.1 hp.1.1]
      · simp only [h, Real.arccos_neg_one, neg_neg, Real.arccos_one, zero_div,
          div_self Real.pi_ne_zero, h₁ p.1 hp.1.1]
    · exact (hφ.comp (hΓ.comp hr.continuousOn fun p hp => hmem p hp _)
        fun p hp => hΓC (hmem p hp _)).mono inter_subset_left
    · exact (hφ.comp (hB.comp hl.continuousOn fun p hp => hmem p hp _)
        fun p hp => hBC (hmem p hp _)).mono inter_subset_left
  have hHA : MapsTo H (Icc 0 1 ×ˢ sphere 0 1) A := fun p hp => by
    show (if _ then _ else _) ∈ A
    split_ifs
    exacts [hφA (hΓC (hmem p hp _)), hφA (hBC (hmem p hp _))]
  have hend : ∀ s ∈ Icc (0 : ℝ) 1,
      (IsNullPair A (fun r => φ (Γ (s, r))) (fun r => φ (B (s, r))) ↔
        ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
          EqOn F (fun z => H (s, z)) (sphere 0 1)) := fun s hs =>
    isNullPair_iff_pairMap (congrArg φ (h₁ s hs)) (congrArg φ (h₀ s hs))
  rw [hend 0 (by simp), hend 1 (by simp)]
  have hflip : MapsTo (fun p : ℝ × ℂ => (1 - p.1, p.2)) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1)
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  exact ⟨fun hd => Manifold3.Sweep.SpansIn.of_homotopy hd hHc hHA (fun _ _ => rfl)
      (fun _ _ => rfl),
    fun hd => Manifold3.Sweep.SpansIn.of_homotopy (H := fun p : ℝ × ℂ => H (1 - p.1, p.2)) hd
      (hHc.comp (by fun_prop) hflip) (hHA.comp hflip) (fun _ _ => by simp) fun _ _ => by simp⟩

/-- Angles less than a turn apart with the same point of the circle are equal. -/
theorem eq_of_exp_mul_I_eq {x y : ℝ} (hxy : |x - y| < 2 * π)
    (h : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I)) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h' : x - y = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa [sub_eq_zero] using h'
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [h', abs_mul, abs_of_pos Real.two_pi_pos] at hxy
    nlinarith [Real.two_pi_pos]

/-- Thin strips about the circle lie in any neighbourhood of it. -/
theorem eventually_circle_prod_subset {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (h : sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ O) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), sphere (0 : ℂ) 1 ×ˢ Icc (-T) T ⊆ O := by
  obtain ⟨U, I, -, hI, hU, h0, hUI⟩ :=
    generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1) isCompact_singleton hO h
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI 0 (h0 rfl)
  filter_upwards [Ioo_mem_nhdsGT hr] with T hT
  exact (Set.prod_mono hU fun t ht => hrI (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, hT.2], by linarith [ht.2, hT.2]⟩)).trans hUI

/-- An arc shortened at its ends and closed by an arc between the new ends is homotopic to the
arc closed by the pieces cut off and that arc. -/
theorem exists_shrink {c α : ℝ → N} (hc : Continuous c) (hα : Continuous α) {l t₀ t₁ m : ℝ}
    (hl : l ≤ t₀) (h01 : t₀ ≤ t₁) (hm : t₁ ≤ m) (hα₀ : α 0 = c t₁) (hα₁ : α 1 = c t₀) :
    ∃ δ : ℝ → N, Continuous δ ∧ δ 0 = c m ∧ δ 1 = c l ∧
      MapsTo δ (Icc 0 1) (c '' (Icc l t₀ ∪ Icc t₁ m) ∪ α '' Icc 0 1) ∧
      ∀ (C A : Set N) (φ : N → N), c '' Icc l m ⊆ C → α '' Icc 0 1 ⊆ C → ContinuousOn φ C →
        MapsTo φ C A →
        (IsNullPair A (fun r => φ (c ((1 - r) * t₀ + r * t₁))) (fun r => φ (α r)) ↔
          IsNullPair A (fun r => φ (c (l + r * (m - l)))) fun r => φ (δ r)) := by
  let cl : ℝ → ℝ := fun s => max 0 (min s 1)
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclp : Continuous fun p : ℝ × ℝ => cl p.1 := by fun_prop
  let Γ : ℝ × ℝ → N := fun p =>
    c ((1 - p.2) * (t₀ - cl p.1 * (t₀ - l)) + p.2 * (t₁ + cl p.1 * (m - t₁)))
  let B : ℝ × ℝ → N := fun p =>
    if p.2 ≤ cl p.1 / 3 then c (t₁ + 3 * (cl p.1 / 3 - p.2) * (m - t₁))
    else if p.2 ≤ 1 - cl p.1 / 3 then α ((p.2 - cl p.1 / 3) / (1 - 2 * (cl p.1 / 3)))
    else c (t₀ - 3 * (p.2 - (1 - cl p.1 / 3)) * (t₀ - l))
  have hden : ∀ s, 1 - 2 * (cl s / 3) ≠ 0 := fun s => by linarith [(hcl s).2]
  have hΓc : Continuous Γ := hc.comp (by fun_prop)
  have hBc : Continuous B := by
    refine Continuous.if_le (hc.comp (by fun_prop)) ?_ continuous_snd
      (hclp.div_const 3) fun p hp => ?_
    · refine Continuous.if_le (hα.comp (Continuous.div (by fun_prop) (by fun_prop)
        fun p => hden _)) (hc.comp (by fun_prop)) continuous_snd
        (continuous_const.sub (hclp.div_const 3)) fun p hp => ?_
      rw [show (p.2 - cl p.1 / 3) / (1 - 2 * (cl p.1 / 3)) = 1 from
        (div_eq_one_iff_eq (hden _)).2 (by linarith), hα₁, hp]
      simp
    · rw [if_pos (by linarith [(hcl p.1).2]), hp]
      simp [hα₀]
  have hBmem : ∀ s, ∀ r ∈ Icc (0 : ℝ) 1,
      B (s, r) ∈ c '' (Icc l t₀ ∪ Icc t₁ m) ∪ α '' Icc 0 1 := by
    intro s r hr
    simp only [B]
    obtain ⟨hs₀, hs₁⟩ := hcl s
    split_ifs with h₁ h₂
    · refine Or.inl (mem_image_of_mem _ (Or.inr ⟨?_, ?_⟩))
      · nlinarith
      · nlinarith [mul_nonneg (show 0 ≤ 1 - 3 * (cl s / 3 - r) by linarith [hr.1])
          (sub_nonneg.2 hm)]
    · refine Or.inr (mem_image_of_mem _ ⟨div_nonneg (by linarith) (by linarith), ?_⟩)
      rw [div_le_one (by linarith)]
      linarith
    · refine Or.inl (mem_image_of_mem _ (Or.inl ⟨?_, ?_⟩))
      · nlinarith [mul_nonneg (show 0 ≤ 1 - 3 * (r - (1 - cl s / 3)) by linarith [hr.2])
          (sub_nonneg.2 hl)]
      · nlinarith [not_le.1 h₂]
  have hB₀ : ∀ s, B (s, 0) = Γ (s, 1) := fun s => by
    simp only [B, Γ]
    rw [if_pos (by linarith [(hcl s).1])]
    congr 1
    ring
  have hB₁ : ∀ s, B (s, 1) = Γ (s, 0) := fun s => by
    simp only [B, Γ]
    rw [if_neg (by linarith [(hcl s).2])]
    split_ifs with h
    · rw [show cl s = 0 by linarith [(hcl s).1]]
      simp [hα₁]
    · congr 1
      ring
  have hΓ1 : ∀ r, Γ (1, r) = c (l + r * (m - l)) := fun r => by
    simp only [Γ, cl]
    norm_num
    congr 1
    ring
  have hΓ0 : ∀ r, Γ (0, r) = c ((1 - r) * t₀ + r * t₁) := fun r => by
    simp [Γ, cl]
  have hB0 : ∀ r ∈ Icc (0 : ℝ) 1, B (0, r) = α r := fun r hr => by
    simp only [B, cl]
    norm_num
    split_ifs with h₁ h₂
    · simp [le_antisymm h₁ hr.1, hα₀]
    · rfl
    · exact absurd hr.2 h₂
  refine ⟨fun r => B (1, r), hBc.comp (continuous_const.prodMk continuous_id),
    by simp only [hB₀, hΓ1]; simp, by simp only [hB₁, hΓ1]; simp, fun r hr => hBmem 1 r hr,
    fun C A φ hcC hαC hφ hφA => ?_⟩
  have hΓC : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Γ p ∈ C := fun p hp => by
    obtain ⟨hs₀, hs₁⟩ := hcl p.1
    have h1 : t₀ - cl p.1 * (t₀ - l) ∈ Icc l m :=
      ⟨by nlinarith, by nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hl)]⟩
    have h2 : t₁ + cl p.1 * (m - t₁) ∈ Icc l m :=
      ⟨by nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hm)], by nlinarith⟩
    exact hcC (mem_image_of_mem _ ((convex_Icc l m) h1 h2 (sub_nonneg.2 hp.2.2) hp.2.1
      (sub_add_cancel _ _)))
  have hBC : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, B p ∈ C := fun p hp => by
    rcases hBmem p.1 p.2 hp.2 with ⟨t, ht, he⟩ | h
    · exact hcC ⟨t, ht.elim (fun h => ⟨h.1, h.2.trans (h01.trans hm)⟩)
        fun h => ⟨(hl.trans h01).trans h.1, h.2⟩, he⟩
    · exact hαC h
  refine Iff.trans ?_ ((isNullPair_iff_of_homotopy hφ hφA hΓc.continuousOn hBc.continuousOn
    hΓC hBC (fun s _ => (hB₀ s).symm) fun s _ => hB₁ s).trans ?_)
  · exact ⟨fun h => h.congr (fun r _ => by simp only [hΓ0]) fun r hr => by simp only [hB0 r hr],
      fun h => h.congr (fun r _ => by simp only [hΓ0]) fun r hr => by simp only [hB0 r hr]⟩
  · simp only [hΓ1]

/-- A path in a strip about the rim of a disc with ends on the rim can be replaced by any path of
the rim with the same ends, when the strip and the disc are mapped into the set. -/
theorem isNullPair_iff_of_strip (e : OpenPartialHomeomorph (ℂ × ℝ) N) {T : ℝ}
    (hs : sphere (0 : ℂ) 1 ×ˢ Icc (-T) T ⊆ e.source)
    (hd : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e.source) {C A : Set N} {φ : N → N}
    (hsC : e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T) ⊆ C)
    (hdC : e '' (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)}) ⊆ C) (hφ : ContinuousOn φ C)
    (hφA : MapsTo φ C A) {γ δ β : ℝ → N} (hγ : ContinuousOn γ (Icc 0 1))
    (hγC : MapsTo γ (Icc 0 1) C) (hδ : ContinuousOn δ (Icc 0 1))
    (hδs : MapsTo δ (Icc 0 1) (e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T)))
    (hβ : ContinuousOn β (Icc 0 1))
    (hβd : MapsTo β (Icc 0 1) (e '' (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)})))
    (h₀ : β 0 = δ 0) (h₁ : β 1 = δ 1) (hγ₁ : γ 1 = δ 0) (hγ₀ : δ 1 = γ 0) :
    IsNullPair A (fun r => φ (γ r)) (fun r => φ (δ r)) ↔
      IsNullPair A (fun r => φ (γ r)) fun r => φ (β r) := by
  let d : ℝ → ℂ × ℝ := fun r => e.symm (δ r)
  let b : ℝ → ℂ × ℝ := fun r => e.symm (β r)
  have hd' : ∀ r ∈ Icc (0 : ℝ) 1,
      δ r ∈ e.target ∧ d r ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T ∧ e (d r) = δ r := fun r hr => by
    obtain ⟨p, hp, hpe⟩ := hδs hr
    simp only [d, ← hpe, e.left_inv (hs hp)]
    exact ⟨e.map_source (hs hp), hp, trivial⟩
  have hb : ∀ r ∈ Icc (0 : ℝ) 1,
      β r ∈ e.target ∧ b r ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ∧ e (b r) = β r := fun r hr => by
    obtain ⟨p, hp, hpe⟩ := hβd hr
    have hps : p ∈ e.source := hd ⟨sphere_subset_closedBall hp.1, hp.2⟩
    simp only [b, ← hpe, e.left_inv hps]
    exact ⟨e.map_source hps, hp, trivial⟩
  let Q : ℝ × ℝ → ℂ × ℝ := fun p =>
    ((1 - max 0 (2 * p.1 - 1)) • (d p.2).1 + max 0 (2 * p.1 - 1) • (b p.2).1,
      max 0 (1 - 2 * p.1) * (d p.2).2)
  have hQ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q p ∈ e.source ∧ e (Q p) ∈ C := by
    intro p hp
    obtain ⟨-, ⟨hdn, hdT⟩, -⟩ := hd' p.2 hp.2
    rcases le_total p.1 (1 / 2) with h | h
    · have e1 : max 0 (2 * p.1 - 1) = 0 := max_eq_left (by linarith)
      have hle : max 0 (1 - 2 * p.1) ≤ 1 := max_le zero_le_one (by linarith [hp.1.1])
      have hmem : Q p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T := by
        refine ⟨?_, abs_le.1 ?_⟩
        · simpa [Q, e1] using hdn
        · show |max 0 (1 - 2 * p.1) * (d p.2).2| ≤ T
          rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (abs_le.2 hdT)
      exact ⟨hs hmem, hsC (mem_image_of_mem _ hmem)⟩
    · have e2 : max 0 (1 - 2 * p.1) = 0 := max_eq_left (by linarith)
      have hmem : Q p ∈ closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} := by
        refine ⟨convex_closedBall (0 : ℂ) 1 (sphere_subset_closedBall hdn)
          (sphere_subset_closedBall (hb p.2 hp.2).2.1.1) ?_ (le_max_left _ _)
          (sub_add_cancel _ _), ?_⟩
        · exact sub_nonneg.2 (max_le zero_le_one (by linarith [hp.1.2]))
        · simp [Q, e2]
      exact ⟨hd hmem, hdC (mem_image_of_mem _ hmem)⟩
  have hQc : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1) := by
    have hsnd : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun p hp => hp.2
    have h1 := ((e.continuousOn_symm.comp hδ fun r hr => (hd' r hr).1).comp continuousOn_snd hsnd)
    have h2 := ((e.continuousOn_symm.comp hβ fun r hr => (hb r hr).1).comp continuousOn_snd hsnd)
    have hμ : Continuous fun p : ℝ × ℝ => max 0 (2 * p.1 - 1) := by fun_prop
    have hν : Continuous fun p : ℝ × ℝ => max 0 (1 - 2 * p.1) := by fun_prop
    exact (((continuous_const.sub hμ).continuousOn.smul h1.fst).add
      (hμ.continuousOn.smul h2.fst)).prodMk (hν.continuousOn.mul h1.snd)
  have hend : ∀ r ∈ Icc (0 : ℝ) 1, β r = δ r → ∀ s, e (Q (s, r)) = δ r := by
    intro r hr he s
    have hbd : b r = d r := congrArg e.symm he
    have h2 : (d r).2 = 0 := hbd ▸ (hb r hr).2.1.2
    rw [← (hd' r hr).2.2]
    refine congrArg e (Prod.ext ?_ ?_)
    · show _ • (d r).1 + _ • (b r).1 = _
      rw [hbd, ← add_smul, sub_add_cancel, one_smul]
    · show _ * (d r).2 = (d r).2
      rw [h2, mul_zero]
  have hQ0 : EqOn (fun r => φ (e (Q (0, r)))) (fun r => φ (δ r)) (Icc 0 1) := fun r hr => by
    simp only
    rw [← (hd' r hr).2.2]
    norm_num [Q]
  have hQ1 : EqOn (fun r => φ (e (Q (1, r)))) (fun r => φ (β r)) (Icc 0 1) := fun r hr => by
    simp only
    rw [← (hb r hr).2.2]
    have h2 : (b r).2 = 0 := (hb r hr).2.1.2
    congr 2
    refine Prod.ext (by norm_num [Q]) ?_
    rw [h2]
    norm_num [Q]
  have := isNullPair_iff_of_homotopy hφ hφA (Γ := fun p => γ p.2) (B := fun p => e (Q p))
    (hγ.comp continuousOn_snd fun p hp => hp.2)
    (e.continuousOn.comp hQc fun p hp => (hQ p hp).1) (fun p hp => hγC hp.2)
    (fun p hp => (hQ p hp).2) (fun s _ => by rw [hend 0 (by simp) h₀ s, hγ₁])
    fun s _ => by rw [hend 1 (by simp) h₁ s, hγ₀]
  exact ⟨fun h => (this.1 (h.congr (fun _ _ => rfl) hQ0.symm)).congr (fun _ _ => rfl) hQ1,
    fun h => (this.2 (h.congr (fun _ _ => rfl) hQ1.symm)).congr (fun _ _ => rfl) hQ0⟩

omit [TopologicalSpace N] in
/-- Two injective arcs meeting at their common ends only make an injective map of the circle. -/
theorem injOn_pairMap {γ β : ℝ → N} (hγ : InjOn γ (Icc 0 1)) (hβ : InjOn β (Icc 0 1))
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
      γ r = β r' → r = 0 ∧ r' = 1 ∨ r = 1 ∧ r' = 0) :
    InjOn (pairMap γ β) (sphere 0 1) := by
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, γ r = β r' →
      Complex.exp (((r * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((π + r' * π : ℝ) : ℂ) * Complex.I) := by
    intro r hr r' hr' he
    rcases h r hr r' hr' he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [add_mul, Complex.exp_add]
    · simp
  intro z hz z' hz' he
  obtain ⟨r, hr, ⟨hu, hzr⟩ | ⟨hu, hzr⟩⟩ :=
      exists_pairMap_eq γ β (mem_sphere_zero_iff_norm.1 hz) <;>
    obtain ⟨r', hr', ⟨hu', hzr'⟩ | ⟨hu', hzr'⟩⟩ :=
      exists_pairMap_eq γ β (mem_sphere_zero_iff_norm.1 hz')
  · rw [hzr, hzr', hγ hr hr' (hu.symm.trans (he.trans hu'))]
  · rw [hzr, hzr', key r hr r' hr' (hu.symm.trans (he.trans hu'))]
  · rw [hzr, hzr', key r' hr' r hr (hu'.symm.trans (he.symm.trans hu))]
  · rw [hzr, hzr', hβ hr hr' (hu.symm.trans (he.trans hu'))]

/-- Two paths from the end of each to the start of the other make a continuous map of the
circle. -/
theorem continuousOn_pairMap {γ β : ℝ → N} (hγ : Continuous γ) (hβ : Continuous β)
    (h₁ : γ 1 = β 0) (h₀ : β 1 = γ 0) : ContinuousOn (pairMap γ β) (sphere 0 1) := by
  refine ContinuousOn.if (fun z hz => ?_)
    ((hγ.comp ((Real.continuous_arccos.comp Complex.continuous_re).div_const _)).continuousOn)
    ((hβ.comp ((Real.continuous_arccos.comp Complex.continuous_re.neg).div_const _)).continuousOn)
  have him : 0 = z.im := frontier_le_subset_eq continuous_const Complex.continuous_im hz.2
  have hsq := re_sq_add_im_sq (mem_sphere_zero_iff_norm.1 hz.1)
  rw [← him] at hsq
  rcases sq_eq_one_iff.1 (show z.re ^ 2 = 1 by linarith) with h | h
  · simp only [h, Real.arccos_one, Real.arccos_neg_one, zero_div, div_self Real.pi_ne_zero, h₀]
  · simp only [h, Real.arccos_neg_one, neg_neg, Real.arccos_one, zero_div,
      div_self Real.pi_ne_zero, h₁]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {h k : N → ℝ}

namespace DiscSystem.Return

variable {D : DiscSystem h} {a : Band k}

omit [T2Space N] in
/-- The core curve of a band is injective on angles of less than a turn. -/
theorem _root_.WaldhausenSphere.Band.injOn_curve (a : Band k) {l m : ℝ} (hlm : m < l + 2 * π) :
    InjOn a.curve (Icc l m) := fun x hx y hy hxy =>
  eq_of_exp_mul_I_eq (abs_sub_lt_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩)
    (a.injOn (Band.norm_mem (Complex.norm_exp_ofReal_mul_I x))
      (Band.norm_mem (Complex.norm_exp_ofReal_mul_I y)) hxy)

/-- Thin ends of a return lie in a strip about the rim, and the rest of the arc meets the circle
of the strip at a low height on its side in its two ends only. -/
theorem exists_arc
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (R : D.Return a) {W : Set N} (hW : IsOpen W) (hrim : D.rim R.index ⊆ W) :
    ∃ (T t₀ t₁ : ℝ) (α : ℝ → N), 0 < T ∧ R.first < t₀ ∧ t₀ < t₁ ∧ t₁ < R.last ∧
      sphere (0 : ℂ) 1 ×ˢ Icc (-T) T ⊆ (D.chart R.index).source ∧
      D.chart R.index '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T) ⊆ W ∩ {x | k x = 0} ∧
      D.chart R.index '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T) ∩ D.rims ⊆ D.rim R.index ∧
      a.curve '' (Icc R.first t₀ ∪ Icc t₁ R.last) ⊆
        D.chart R.index '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T) ∧
      (∃ t ∈ Icc t₀ t₁, a.curve t ∉ D.chart R.index '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T)) ∧
      Continuous α ∧ α 0 = a.curve t₁ ∧ α 1 = a.curve t₀ ∧ InjOn α (Icc 0 1) ∧
      (∀ r, α r ∈ D.chart R.index '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T) \ D.rims) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ r, a.curve t = α r → t = t₀ ∨ t = t₁ := by
  set j := R.index
  set e := D.chart j
  set c := a.curve
  have hsrc : ∀ {z : ℂ}, ‖z‖ = 1 → (z, (0 : ℝ)) ∈ e.source := fun hz =>
    D.disc_subset_source hz.le
  have hcrim : ∀ {x}, x ∈ D.rim j → x ∈ e.target ∧ ‖(e.symm x).1‖ = 1 ∧ (e.symm x).2 = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_sphere_zero_iff_norm.1 hz
    exact ⟨e.map_source (hsrc hz'), by rw [e.left_inv (hsrc hz')]; exact hz',
      by rw [e.left_inv (hsrc hz')]⟩
  set V := interior {y | k y = 0 ↔ h y = 0}
  have hV : D.rim j ⊆ V := fun x hx =>
    mem_interior_iff_mem_nhds.2 ((hkh x (mem_iUnion.2 ⟨j, hx⟩)).mono fun y hy => hy.2)
  have hone : ∀ {x}, x ∈ e.target → x ∈ V → k x = 0 → ‖(e.symm x).1‖ = 1 := by
    intro x hx hxV hkx
    have hh : h x = 0 := (interior_subset hxV : _).1 hkx
    rw [← e.right_inv hx] at hh
    exact ((D.isMeridianChart j).eq_zero_iff _ (e.map_target hx)).1 hh
  -- the middle of the arc and the strip
  obtain ⟨hfl, hlf⟩ := R.first_lt_last, R.last_lt
  set tm := (R.first + R.last) / 2 with htm
  have hmid : c tm ∉ D.rim j := fun hm =>
    R.notMem_rims tm ⟨by linarith, by linarith⟩ (mem_iUnion.2 ⟨j, hm⟩)
  have hev := eventually_circle_prod_subset (O := e.source ∩ e ⁻¹' (W ∩ V ∩ {c tm}ᶜ))
    (e.isOpen_inter_preimage ((hW.inter isOpen_interior).inter isOpen_compl_singleton))
    (by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      have hx : e (z, 0) ∈ D.rim j := mem_image_of_mem _ hz
      exact ⟨hsrc (mem_sphere_zero_iff_norm.1 hz), ⟨hrim hx, hV hx⟩,
        fun he => hmid (he ▸ hx)⟩)
  obtain ⟨T, ⟨hTO, hTh⟩, hT0 : 0 < T⟩ :=
    ((hev.and (Ioo_mem_nhdsGT (D.height_pos j))).and self_mem_nhdsWithin).exists
  set L := e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T)
  have hL : ∀ {w : ℂ} {t : ℝ}, ‖w‖ = 1 → |t| ≤ T → e (w, t) ∈ L := fun hw ht =>
    mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 hw, abs_le.1 ht⟩
  have hLs : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T, p ∈ slab (D.height j) := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hp.1]; linarith [D.height_pos j]),
      by linarith [hp.2.1, hTh.2], by linarith [hp.2.2, hTh.2]⟩
  have hLrims : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T, e p ∈ D.rims → p.2 = 0 := by
    intro p hp hx
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 hx
    have hz' : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) :=
      ⟨mem_closedBall_zero_iff.2 (by
        rw [mem_sphere_zero_iff_norm.1 hz]; linarith [D.height_pos i]),
        by linarith [D.height_pos i], by linarith [D.height_pos i]⟩
    obtain ⟨-, rfl⟩ := D.chart_eq hz' (hLs p hp) he
    rfl
  have hLS : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T, k (e p) = 0 := fun p hp =>
    (interior_subset (hTO hp).2.1.2 : _).2
      (((D.isMeridianChart j).eq_zero_iff p (hTO hp).1).2 (mem_sphere_zero_iff_norm.1 hp.1))
  have hLc : ∀ {x}, x ∈ L → x ∈ e.target ∧ ‖(e.symm x).1‖ = 1 ∧ |(e.symm x).2| ≤ T := by
    rintro _ ⟨p, hp, rfl⟩
    rw [e.left_inv (hTO hp).1]
    exact ⟨e.map_source (hTO hp).1, mem_sphere_zero_iff_norm.1 hp.1, abs_le.2 hp.2⟩
  -- the side
  set η := R.side / |R.side| with hη
  have hside0 : 0 < |R.side| := abs_pos.2 R.side_ne_zero
  have hηη : η * η = 1 := by
    rw [hη, div_mul_div_comm, ← abs_mul, abs_mul_self, div_self]
    exact mul_self_ne_zero.2 R.side_ne_zero
  have hηpos : ∀ x, 0 < R.side * x → 0 < η * x := fun x hx => by
    rw [hη, div_mul_eq_mul_div]
    exact div_pos hx hside0
  let f : ℝ → ℝ := fun t => η * (e.symm (c t)).2
  -- short ends of the arc lie in the strip
  set P := e '' (e.source ∩ univ ×ˢ Ioo (-T) T) ∩ V
  have hP : IsOpen P :=
    (e.isOpen_image_source_inter (isOpen_univ.prod isOpen_Ioo)).inter isOpen_interior
  have hPL : ∀ {t}, c t ∈ P → c t ∈ e.target ∧ c t ∈ L := by
    rintro t ⟨⟨p, ⟨hps, -, hpT⟩, hpe⟩, htV⟩
    have ht : c t ∈ e.target := hpe ▸ e.map_source hps
    have h1 := hone ht htV (a.curve_eq_zero t)
    rw [← hpe, e.left_inv hps] at h1
    exact ⟨ht, hpe ▸ hL h1 (abs_le.2 ⟨hpT.1.le, hpT.2.le⟩)⟩
  have hrimP : D.rim j ⊆ P := fun x hx =>
    ⟨⟨e.symm x, ⟨e.map_target (hcrim hx).1, mem_univ _, by
      rw [(hcrim hx).2.2]; exact ⟨by linarith, hT0⟩⟩, e.right_inv (hcrim hx).1⟩, hV hx⟩
  obtain ⟨ta, hta, hta'⟩ : ∃ ta, ta ∈ Ioo R.first tm ∧
      ∀ t ∈ Ioc R.first ta, c t ∈ P ∧ 0 < f t := by
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (((a.continuous_curve.tendsto R.first).eventually
        (hP.mem_nhds (hrimP R.first_mem))).filter_mono nhdsWithin_le_nhds |>.and R.eventually_first)
    refine ⟨min b ((R.first + tm) / 2), ⟨lt_min hb (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩, fun t ht => ?_⟩
    have := hbs ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact ⟨this.1, hηpos _ this.2⟩
  obtain ⟨tb, htb, htb'⟩ : ∃ tb, tb ∈ Ioo tm R.last ∧
      ∀ t ∈ Ico tb R.last, c t ∈ P ∧ 0 < f t := by
    obtain ⟨b, hb, hbs⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
      (((a.continuous_curve.tendsto R.last).eventually
        (hP.mem_nhds (hrimP R.last_mem))).filter_mono nhdsWithin_le_nhds |>.and R.eventually_last)
    refine ⟨max b ((R.last + tm) / 2),
      ⟨(show tm < (R.last + tm) / 2 by linarith).trans_le (le_max_right _ _),
        max_lt hb (by linarith)⟩, fun t ht => ?_⟩
    have := hbs ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    exact ⟨this.1, hηpos _ this.2⟩
  have hPa : ∀ t ∈ Icc R.first ta, c t ∈ P := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    exacts [h ▸ hrimP R.first_mem, (hta' t ⟨h, ht.2⟩).1]
  have hPb : ∀ t ∈ Icc tb R.last, c t ∈ P := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    exacts [h ▸ hrimP R.last_mem, (htb' t ⟨ht.1, h⟩).1]
  have hfc : ∀ I : Set ℝ, (∀ t ∈ I, c t ∈ P) → ContinuousOn f I := fun I hI =>
    continuousOn_const.mul (continuous_snd.comp_continuousOn
      (e.continuousOn_symm.comp a.continuous_curve.continuousOn fun t ht => (hPL (hI t ht)).1))
  -- the height of the circle
  have hK : IsClosed (c '' Icc ta tb) :=
    (isCompact_Icc.image a.continuous_curve).isClosed
  have hev' := eventually_circle_prod_subset (O := e.source ∩ e ⁻¹' (c '' Icc ta tb)ᶜ)
    (e.isOpen_inter_preimage hK.isOpen_compl)
    (by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      refine ⟨hsrc (mem_sphere_zero_iff_norm.1 hz), fun ⟨t, ht, hte⟩ => R.notMem_rims t
        ⟨hta.1.trans_le ht.1, ht.2.trans_lt htb.2⟩ ?_⟩
      exact mem_iUnion.2 ⟨j, z, hz, hte.symm⟩)
  have hfa : 0 < f ta := (hta' ta ⟨hta.1, le_rfl⟩).2
  have hfb : 0 < f tb := (htb' tb ⟨le_rfl, htb.2⟩).2
  obtain ⟨τ, ⟨hτK, hτlt⟩, hτ0 : 0 < τ⟩ := ((hev'.and
    (Ioo_mem_nhdsGT (lt_min hT0 (lt_min hfa hfb)))).and self_mem_nhdsWithin).exists
  obtain ⟨hτT, hτa, hτb⟩ : τ < T ∧ τ < f ta ∧ τ < f tb := by
    simpa [lt_min_iff] using hτlt.2
  have hf0 : ∀ {t}, c t ∈ D.rim j → f t = 0 := fun ht => by simp [f, (hcrim ht).2.2]
  -- last and first meeting with the circle
  obtain ⟨t₀, ⟨ht₀, hft₀⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    ((hfc _ hPa).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left).exists_isGreatest (s := Icc R.first ta ∩ f ⁻¹' Iic τ)
    ⟨R.first, ⟨le_rfl, hta.1.le⟩, (hf0 R.first_mem).le.trans hτ0.le⟩
  have hτ₀ : f t₀ = τ := by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₀.2
      ((hfc _ hPa).mono (Icc_subset_Icc ht₀.1 le_rfl)) ⟨hft₀, hτa.le⟩
    rwa [le_antisymm ht.1 (hmax ⟨⟨ht₀.1.trans ht.1, ht.2⟩, hte.le⟩)]
  obtain ⟨t₁, ⟨ht₁, hft₁⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    ((hfc _ hPb).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left).exists_isLeast (s := Icc tb R.last ∩ f ⁻¹' Iic τ)
    ⟨R.last, ⟨htb.2.le, le_rfl⟩, (hf0 R.last_mem).le.trans hτ0.le⟩
  have hτ₁ : f t₁ = τ := by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' ht₁.1
      ((hfc _ hPb).mono (Icc_subset_Icc le_rfl ht₁.2)) ⟨hft₁, hτb.le⟩
    rwa [← le_antisymm ht.2 (hmin ⟨⟨ht.1, ht.2.trans ht₁.2⟩, hte.le⟩)]
  have hlt₀ : R.first < t₀ := ht₀.1.lt_of_ne fun he => by
    rw [← he, hf0 R.first_mem] at hτ₀; linarith
  have hlt₁ : t₁ < R.last := ht₁.2.lt_of_ne fun he => by
    rw [he, hf0 R.last_mem] at hτ₁; linarith
  have h01 : t₀ < t₁ := by linarith [ht₀.2, hta.2, htb.1, ht₁.1]
  -- the arc of the circle
  set σ := η * τ with hσ
  have hσT : |σ| ≤ T := by
    rcases mul_self_eq_one_iff.1 hηη with h | h <;> simp [hσ, h, abs_of_pos hτ0, hτT.le]
  have hσ0 : σ ≠ 0 := mul_ne_zero (fun h => by rw [h] at hηη; simp at hηη) hτ0.ne'
  have hpt : ∀ {t}, c t ∈ P → f t = τ →
      c t = e (Complex.exp ((e.symm (c t)).1.arg * Complex.I), σ) := fun {t} htP hft => by
    obtain ⟨hte, htL⟩ := hPL htP
    have h2 : (e.symm (c t)).2 = σ := by
      have h2 : η * (e.symm (c t)).2 = τ := hft
      rw [hσ, ← h2, ← mul_assoc, hηη, one_mul]
    conv_lhs => rw [← e.right_inv hte]
    refine congrArg e (Prod.ext ?_ h2)
    have := Complex.norm_mul_exp_arg_mul_I (e.symm (c t)).1
    rwa [(hLc htL).2.1, Complex.ofReal_one, one_mul, eq_comm] at this
  have hinj : InjOn c (Icc R.first R.last) := a.injOn_curve R.last_lt
  set θ₀ := (e.symm (c t₀)).1.arg
  set θ₁ := (e.symm (c t₁)).1.arg
  have hc₀ : c t₀ = e (Complex.exp (θ₀ * Complex.I), σ) := hpt (hPa t₀ ht₀) hτ₀
  have hc₁ : c t₁ = e (Complex.exp (θ₁ * Complex.I), σ) := hpt (hPb t₁ ht₁) hτ₁
  have hθ : θ₀ ≠ θ₁ := fun he => h01.ne (hinj ⟨hlt₀.le, by linarith⟩ ⟨by linarith, hlt₁.le⟩
    (by rw [hc₀, hc₁, he]))
  have hθπ : |θ₀ - θ₁| < 2 * π := abs_sub_lt_iff.2
    ⟨by linarith [Complex.arg_le_pi (e.symm (c t₀)).1, Complex.neg_pi_lt_arg (e.symm (c t₁)).1],
      by linarith [Complex.arg_le_pi (e.symm (c t₁)).1, Complex.neg_pi_lt_arg (e.symm (c t₀)).1]⟩
  let q : ℝ → ℂ × ℝ := fun r => (Complex.exp (((θ₁ + r * (θ₀ - θ₁) : ℝ) : ℂ) * Complex.I), σ)
  have hq : ∀ r, q r ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-T) T := fun r =>
    ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), abs_le.1 hσT⟩
  let α : ℝ → N := fun r => e (q r)
  have hαc : Continuous α :=
    e.continuousOn.comp_continuous (by fun_prop) fun r => (hTO (hq r)).1
  have hα₀ : α 0 = c t₁ := by simp [α, q, hc₁]
  have hα₁ : α 1 = c t₀ := by simp [α, q, hc₀]
  have hαL : ∀ r, α r ∈ L := fun r => mem_image_of_mem _ (hq r)
  have hαinj : InjOn α (Icc 0 1) := fun x hx y hy hxy => by
    have h1 := congrArg Prod.fst (e.injOn (hTO (hq x)).1 (hTO (hq y)).1 hxy)
    have hxy1 : |x - y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    have h2 := eq_of_exp_mul_I_eq (by
      rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hxy1).trans_lt hθπ) h1
    exact mul_right_cancel₀ (sub_ne_zero.2 hθ) (add_left_cancel h2)
  have hmeet : ∀ t ∈ Icc t₀ t₁, ∀ r, c t = α r → t = t₀ ∨ t = t₁ := by
    intro t ht r hr
    have hft : f t = τ := by
      show η * (e.symm (c t)).2 = τ
      rw [hr, e.left_inv (hTO (hq r)).1]
      show η * (η * τ) = τ
      rw [← mul_assoc, hηη, one_mul]
    rcases le_or_gt t ta with h | h
    · exact Or.inl (le_antisymm (hmax ⟨⟨ht₀.1.trans ht.1, h⟩, hft.le⟩) ht.1)
    rcases le_or_gt tb t with h' | h'
    · exact Or.inr (le_antisymm ht.2 (hmin ⟨⟨h', ht.2.trans ht₁.2⟩, hft.le⟩))
    have hstrip : q r ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ := by
      refine ⟨(hq r).1, abs_le.1 ?_⟩
      rcases mul_self_eq_one_iff.1 hηη with h₂ | h₂ <;> simp [q, hσ, h₂, abs_of_pos hτ0]
    exact absurd ⟨t, ⟨h.le, h'.le⟩, hr⟩ (hτK hstrip).2
  refine ⟨T, t₀, t₁, α, hT0, hlt₀, h01, hlt₁, fun p hp => (hTO hp).1, ?_, ?_, ?_,
    ⟨tm, ⟨by linarith [ht₀.2, hta.2], by linarith [ht₁.1, htb.1]⟩, ?_⟩,
    hαc, hα₀, hα₁, hαinj, fun r => ⟨hαL r, fun hx => hσ0 (hLrims _ (hq r) hx)⟩, hmeet⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hTO hp).2.1.1, hLS p hp⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p.1, hp.1, congrArg e (Prod.ext rfl (hLrims p hp hx).symm)⟩
  · rintro _ ⟨t, ht | ht, rfl⟩
    · exact (hPL (hPa t ⟨ht.1, ht.2.trans ht₀.2⟩)).2
    · exact (hPL (hPb t ⟨ht₁.1.trans ht.1, ht.2⟩)).2
  · rintro ⟨p, hp, he⟩
    exact (hTO hp).2.2 he

/-- A return gives an embedded circle of the surface off the rims and a strip about its rim, in
whose union with the disc the circle is homotopic to the arc closed up along the rim. -/
theorem exists_circle
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (R : D.Return a) {W : Set N} (hW : IsOpen W) (hrim : D.rim R.index ⊆ W) :
    ∃ (u : ℂ → N) (L : Set N), ContinuousOn u (sphere 0 1) ∧ InjOn u (sphere 0 1) ∧
      MapsTo u (sphere 0 1) ({x | k x = 0} \ D.rims) ∧
      IsClosed L ∧ L ⊆ W ∩ {x | k x = 0} ∧ D.rim R.index ⊆ L ∧ L ∩ D.rims ⊆ D.rim R.index ∧
      R.path '' Icc 0 1 ⊆ u '' sphere 0 1 ∪ L ∧ (∃ z ∈ sphere (0 : ℂ) 1, u z ∉ L) ∧
      ∀ (A : Set N) (φ : N → N), ContinuousOn φ (u '' sphere 0 1 ∪ L ∪ D.disc R.index) →
        MapsTo φ (u '' sphere 0 1 ∪ L ∪ D.disc R.index) A →
        ∀ β : ℝ → N, ContinuousOn β (Icc 0 1) → MapsTo β (Icc 0 1) (D.rim R.index) →
          β 0 = R.path 1 → β 1 = R.path 0 →
          (IsNullPair A (φ ∘ R.path) (φ ∘ β) ↔
            ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) A ∧
              EqOn F (φ ∘ u) (sphere 0 1)) := by
  obtain ⟨T, t₀, t₁, α, hT, hlt₀, h01, hlt₁, hsrc, hLS, hLrims, hends, ⟨tm, htm, hmid⟩, hαc,
    hα₀, hα₁, hαinj, hα, hmeet⟩ := exists_arc hkh R hW hrim
  set j := R.index
  set e := D.chart j
  set L := e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-T) T)
  let γ : ℝ → N := fun r => a.curve ((1 - r) * t₀ + r * t₁)
  have hγc : Continuous γ := a.continuous_curve.comp (by fun_prop)
  have hγ₀ : α 1 = γ 0 := by simp [γ, hα₁]
  have hγ₁ : γ 1 = α 0 := by simp [γ, hα₀]
  have htI : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * t₀ + r * t₁ ∈ Icc t₀ t₁ := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hne : t₁ - t₀ ≠ 0 := by linarith
  let u : ℂ → N := pairMap γ α
  have hmidu : ∀ t ∈ Icc t₀ t₁, ∃ z ∈ sphere (0 : ℂ) 1, u z = a.curve t := by
    intro t ht
    have hr : (t - t₀) / (t₁ - t₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
    refine ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _),
      (pairMap_upper γ α hr).trans (congrArg a.curve ?_)⟩
    field_simp
    ring
  have hpath : a.curve '' Icc R.first R.last ⊆ u '' sphere 0 1 ∪ L := by
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t t₀ with h | h
    · exact Or.inr (hends (mem_image_of_mem _ (Or.inl ⟨ht.1, h.le⟩)))
    rcases lt_or_ge t₁ t with h' | h'
    · exact Or.inr (hends (mem_image_of_mem _ (Or.inr ⟨h'.le, ht.2⟩)))
    exact Or.inl (hmidu t ⟨h, h'⟩)
  have hpathI : ∀ r ∈ Icc (0 : ℝ) 1, R.first + r * (R.last - R.first) ∈ Icc R.first R.last :=
    fun r hr => ⟨by nlinarith [hr.1, R.first_lt_last], by nlinarith [hr.2, R.first_lt_last]⟩
  refine ⟨u, L, continuousOn_pairMap hγc hαc hγ₁ hγ₀, injOn_pairMap (fun r hr r' hr' he => ?_)
    hαinj (fun r hr r' hr' he => ?_), fun z hz => ?_,
    (((isCompact_sphere (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      (e.continuousOn.mono hsrc)).isClosed, hLS, ?_, hLrims, ?_, ?_,
    fun A φ hφ hφA β hβ hβr hβ₀ hβ₁ => ?_⟩
  · have := a.injOn_curve R.last_lt (Icc_subset_Icc hlt₀.le hlt₁.le (htI r hr))
      (Icc_subset_Icc hlt₀.le hlt₁.le (htI r' hr')) he
    exact mul_right_cancel₀ hne (by linarith)
  · rcases hmeet _ (htI r hr) r' he with h | h
    · refine Or.inl ⟨?_, hαinj hr' (by simp) ?_⟩
      · have : r * (t₁ - t₀) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hne
      · rw [← he, hα₁]; exact congrArg a.curve h
    · refine Or.inr ⟨?_, hαinj hr' (by simp) ?_⟩
      · have : (1 - r) * (t₁ - t₀) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right hne]
      · rw [← he, hα₀]; exact congrArg a.curve h
  · obtain ⟨r, hr, ⟨hu, -⟩ | ⟨hu, -⟩⟩ := exists_pairMap_eq γ α (mem_sphere_zero_iff_norm.1 hz)
    · rw [show u z = γ r from hu]
      exact ⟨a.curve_eq_zero _, R.notMem_rims _
        ⟨hlt₀.trans_le (htI r hr).1, (htI r hr).2.trans_lt hlt₁⟩⟩
    · rw [show u z = α r from hu]
      exact ⟨(hLS (hα r).1).2, (hα r).2⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ ⟨hz, by linarith, hT.le⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hpath (mem_image_of_mem _ (hpathI r hr))
  · obtain ⟨z, hz, hzu⟩ := hmidu tm htm
    exact ⟨z, hz, hzu ▸ hmid⟩
  -- the homotopy to the pair along the rim
  obtain ⟨δ, hδc, hδ₀, hδ₁, hδm, hδ⟩ :=
    exists_shrink a.continuous_curve hαc hlt₀.le h01.le hlt₁.le hα₀ hα₁
  have hαL : α '' Icc 0 1 ⊆ L := image_subset_iff.2 fun r _ => (hα r).1
  have hrimsub : MapsTo β (Icc 0 1) (e '' (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)})) := fun r hr => by
    obtain ⟨z, hz, he⟩ := hβr hr
    exact ⟨(z, 0), ⟨hz, rfl⟩, he⟩
  have hdC : e '' (closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)}) ⊆ D.disc j := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
    exact mem_image_of_mem _ hz
  refine Iff.trans ?_ ((isNullPair_iff_pairMap (A := A) (γ := fun r => φ (γ r)) (β := fun r => φ
    (α r))
    (congrArg φ hγ₁) (congrArg φ hγ₀)).trans
    (exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ => ?_))
  · refine Iff.trans ?_ (hδ _ A φ (hpath.trans subset_union_left)
      (fun x hx => Or.inl (Or.inr (hαL hx))) hφ hφA).symm
    refine Iff.symm (isNullPair_iff_of_strip e hsrc
      (fun p hp => (D.isMeridianChart j).disc_subset hp) (fun x hx => Or.inl (Or.inr hx))
      (hdC.trans subset_union_right) hφ hφA
      (a.continuous_curve.comp (by fun_prop)).continuousOn
      (fun r hr => Or.inl (hpath (mem_image_of_mem _ (hpathI r hr)))) hδc.continuousOn
      (fun r hr => (union_subset hends hαL) (hδm hr)) hβ hrimsub ?_ ?_ ?_ ?_)
    · rw [hβ₀, hδ₀]; simp [DiscSystem.Return.path]
    · rw [hβ₁, hδ₁]; simp [DiscSystem.Return.path]
    · rw [hδ₀]; simp
    · rw [hδ₁]; simp
  · have hu : EqOn (pairMap (fun r => φ (γ r)) fun r => φ (α r)) (φ ∘ u) (sphere 0 1) :=
      fun z _ => by simp only [u, pairMap, comp_apply, apply_ite φ]
    exact ⟨fun h => h.trans hu, fun h => h.trans hu.symm⟩

end DiscSystem.Return

end WaldhausenSphere

end
