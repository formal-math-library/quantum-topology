/-
Coordinates near a line which joins two sheets of a surface and touches a third one.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow

/-!
# A line which joins two sheets and touches a third one

Let a line in space run from one sheet of a surface to another one, and let it touch a third sheet
on the way, from one side.  Then it has a neighbourhood with coordinates in which the first two
sheets are parallel planes on this side of the line, and the third sheet is a plane that contains
the line and is perpendicular to them, near the middle between them.

## Main result

* `RefinedNotions.EmbeddedLocal.exists_teeWindow`: the neighbourhood.
-/

open Set Function Metric Topology Filter FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Crossing a set is a local condition. -/
theorem CrossesAt.congr {U U' W : Set (ℂ × ℝ)} {v p : ℂ × ℝ} (h : CrossesAt U v p) (hW : IsOpen W)
    (hp : p ∈ W) (hUU : ∀ q ∈ W, q ∈ U' ↔ q ∈ U) : CrossesAt U' v p := by
  obtain ⟨V, f, hV, hpV, hf, hU, hd⟩ := h
  exact ⟨V ∩ W, f, hV.inter hW, ⟨hpV, hp⟩, hf.mono inter_subset_left,
    fun q hq => (hUU q hq.2).trans (hU q hq.1), hd⟩

/-- **The neighbourhood of a line which joins two sheets and touches a third one.**  The curve
`G (x, 0)`, where `G` is an embedding of the space, runs from one sheet of the surface `U` to
another one, for `x` between `a` and `c`.  For `x` between `s` and `t` there is a third sheet beside
it, a graph at the distance `h₀ x`, and near `x₁` the curve lies on this sheet.  Then there is a
window `F` in which the two sheets are the planes `re z = 1` and `re z = 2`, where `0 < im z`, and
the third one is the plane `im z = 0`, where `re z` is near `3 / 2`. -/
theorem exists_teeWindow {Ω U : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℂ × ℝ} (hG : IsWindow univ G)
    (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) {a s x₁ t c ε : ℝ} {h₀ : ℝ → ℝ} (has : a < s)
    (hs : s < x₁) (ht : x₁ < t) (htc : t < c) (hGΩ : ∀ x ∈ Icc a c, G ((x : ℂ), (0 : ℝ)) ∈ Ω)
    (ha : G ((a : ℂ), (0 : ℝ)) ∈ U) (hc : G ((c : ℂ), (0 : ℝ)) ∈ U)
    (ha' : CrossesAt U (fderiv ℝ G ((a : ℂ), (0 : ℝ)) (1, 0)) (G ((a : ℂ), (0 : ℝ))))
    (hc' : CrossesAt U (fderiv ℝ G ((c : ℂ), (0 : ℝ)) (1, 0)) (G ((c : ℂ), (0 : ℝ))))
    (hoff : ∀ x ∈ Ioc a s ∪ Ico t c, G ((x : ℂ), (0 : ℝ)) ∉ U) (hε : 0 < ε)
    (hbox : ∀ q : ℂ × ℝ, q.1.re ∈ Icc s t → |q.1.im| < ε → |q.2| < ε →
      (G q ∈ U ↔ h₀ q.1.re + q.1.im = 0)) (h0 : ∀ x ∈ Icc s t, 0 ≤ h₀ x)
    (hx : ∀ᶠ x in 𝓝 x₁, h₀ x = 0) :
    ∃ (F : ℂ × ℝ → ℂ × ℝ) (h : ℝ → ℝ) (δ κ : ℝ), IsWindow Ω F ∧ 0 < δ ∧ 0 < κ ∧ ContDiff ℝ ∞ h ∧
      (∀ x, 0 < deriv h x) ∧ h 1 = a ∧ h (3 / 2) = x₁ ∧ h 2 = c ∧
      (∀ x : ℝ, F (x, 0) = G (h x, 0)) ∧
      (∀ x b : ℝ, h x ∈ Icc s t → |b| ≤ 1 →
        F (x + b * Complex.I, 0) = G (h x + (δ * b : ℝ) * Complex.I, 0)) ∧
      (∀ q : ℂ × ℝ, 0 < q.1.im → q.1.im ≤ 1 → |q.2| ≤ 1 → (F q ∈ U ↔ q.1.re = 1 ∨ q.1.re = 2)) ∧
      ∀ q : ℂ × ℝ, |q.1.re - 3 / 2| ≤ κ → |q.1.im| ≤ 1 → |q.2| ≤ 1 → (F q ∈ U ↔ q.1.im = 0) := by
  have hs0 : ∀ x : ℝ, swapAxes (0, x) = ((x : ℂ), (0 : ℝ)) := fun x => by simp [swapAxes_apply]
  set H : ℂ × ℝ → ℂ × ℝ := G ∘ swapAxes with hH
  have hHw : IsWindow univ H := hG.comp_of_inverse swapAxes.contDiff swapAxes.contDiff
    swapAxes_swapAxes swapAxes_swapAxes
  have hH0 : ∀ x : ℝ, H (0, x) = G ((x : ℂ), (0 : ℝ)) := fun x => congrArg G (hs0 x)
  have hHc := hHw.contDiff.continuous
  have hcross : ∀ x : ℝ, CrossesAt U (fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0)) (G ((x : ℂ), (0 : ℝ))) →
      CrossesAt (H ⁻¹' U) (0, 1) (0, x) := fun x hx => by
    refine CrossesAt.preimage hHw.contDiff ?_
    have h1 : fderiv ℝ H (0, x) (0, 1) = fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0) := by
      rw [hH, fderiv_comp _ (hG.contDiff.differentiable (by simp) _) swapAxes.differentiableAt,
        swapAxes.fderiv, hs0]
      simp [swapAxes_apply]
    rwa [h1, hH0]
  have hD : IsOpen (H ⁻¹' Ω) := hΩ.preimage hHc
  have hline : Continuous fun x : ℝ => ((0 : ℂ), x) := Continuous.prodMk_right 0
  -- the line is prolonged beyond its ends
  have hac : a < c := by linarith
  have hnear : ∀ x ∈ Icc a c, CrossesAt (H ⁻¹' U) (0, 1) (0, x) →
      ∀ᶠ y in 𝓝[≠] x, ((0 : ℂ), y) ∈ H ⁻¹' Ω ∧ ((0 : ℂ), y) ∉ H ⁻¹' U := fun x hx hxU => by
    have h1 : H (0, x) ∈ Ω := (hH0 x).symm ▸ hGΩ x hx
    filter_upwards [nhdsWithin_le_nhds (hline.continuousAt.eventually (hD.mem_nhds h1)),
      hxU.eventually_notMem] with y h2 h3 using ⟨h2, h3⟩
  obtain ⟨a₁, ha₁, ha₂⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (nhdsWithin_mono a (fun x (hx : x < a) => hx.ne)
      (hnear a (left_mem_Icc.2 hac.le) (hcross a ha')))
  obtain ⟨c₁, hc₁, hc₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (nhdsWithin_mono c (fun x (hx : c < x) => hx.ne')
      (hnear c (right_mem_Icc.2 hac.le) (hcross c hc')))
  have hxΩ : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' Ω := fun x hx => by
    rcases lt_or_ge x a with h1 | h1
    · exact (ha₂ ⟨hx.1, h1⟩).1
    rcases lt_or_ge c x with h2 | h2
    · exact (hc₂ ⟨h2, hx.2⟩).1
    · rw [mem_preimage, hH0]
      exact hGΩ x ⟨h1, h2⟩
  -- the surface without the sheet in the box
  set B : Set (ℂ × ℝ) := {q | q.2 ∈ Icc s t ∧ |q.1.im| < ε ∧ |q.1.re| < ε} with hB
  have hB0 : ∀ x : ℝ, ((0 : ℂ), x) ∈ B ↔ x ∈ Icc s t := fun x => by simp [hB, hε]
  have hpts : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' U \ B ↔ x = a ∨ x = c := fun x hx => by
    rw [Set.mem_sdiff, hB0, mem_preimage, hH0]
    refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
    · rcases lt_trichotomy x a with h3 | h3 | h3
      · exact absurd (by rwa [mem_preimage, hH0]) (ha₂ ⟨hx.1, h3⟩).2
      · exact Or.inl h3
      rcases lt_trichotomy x c with h4 | h4 | h4
      · refine absurd h1 (hoff x ?_)
        rw [mem_Icc, not_and_or, not_le, not_le] at h2
        exact h2.imp (fun h => ⟨h3, h.le⟩) fun h => ⟨h.le, h4⟩
      · exact Or.inr h4
      · exact absurd (by rwa [mem_preimage, hH0]) (hc₂ ⟨h4, hx.2⟩).2
    · rintro (rfl | rfl)
      · exact ⟨ha, fun h => h.1.not_gt has⟩
      · exact ⟨hc, fun h => h.2.not_gt htc⟩
  have hout : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∉ H ⁻¹' U \ B →
      ∀ᶠ q in 𝓝 ((0 : ℂ), x), q ∉ H ⁻¹' U \ B := fun x hx hxU => by
    by_cases h1 : ((0 : ℂ), x) ∈ H ⁻¹' U
    · have h2 : x ∈ Icc s t := by
        by_contra h2
        exact hxU ⟨h1, fun h => h2 ((hB0 x).1 h)⟩
      rw [mem_preimage, hH0] at h1
      have h3 : x ∈ Ioo s t := ⟨h2.1.lt_of_ne fun h => hoff s (Or.inl ⟨has, le_rfl⟩) (h ▸ h1),
        h2.2.lt_of_ne fun h => hoff t (Or.inr ⟨le_rfl, htc⟩) (h ▸ h1)⟩
      have h4 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((0 : ℂ), x), q.2 ∈ Ioo s t ∧ |q.1.im| < ε ∧ |q.1.re| < ε :=
        (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds h3)).and
          (((Complex.continuous_im.comp continuous_fst).abs.continuousAt.eventually
            (gt_mem_nhds (by simpa using hε))).and
          ((Complex.continuous_re.comp continuous_fst).abs.continuousAt.eventually
            (gt_mem_nhds (by simpa using hε))))
      filter_upwards [h4] with q hq h5
      exact h5.2 ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    · filter_upwards [(hU.preimage hHc).mem_nhds (show _ ∈ H ⁻¹' (Ω \ U) from ⟨hxΩ x hx, h1⟩)]
        with q hq h5 using hq.2 h5.1
  have hon : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' U \ B →
      CrossesAt (H ⁻¹' U \ B) (0, 1) (0, x) := fun x hx hxU => by
    rcases (hpts x hx).1 hxU with rfl | rfl
    · refine (hcross x ha').congr (isOpen_Iio.preimage continuous_snd) has fun q hq => ?_
      exact and_iff_left fun h => h.1.1.not_gt hq
    · refine (hcross x hc').congr (isOpen_Ioi.preimage continuous_snd) htc fun q hq => ?_
      exact and_iff_left fun h => h.1.2.not_gt hq
  -- the heights
  obtain ⟨h, hh, hh', hhI, hha, hhs, hhx, hht, hhc⟩ : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ y, 0 < deriv h y) ∧ (∀ y, h y ∈ Icc a₁ c₁) ∧ h 1 = a ∧ h (4 / 3) = s ∧ h (3 / 2) = x₁ ∧
        h (5 / 3) = t ∧ h 2 = c := by
    let x : ℕ → ℝ := fun i => match i with
      | 0 => a₁ | 1 => a | 2 => (a + s) / 2 | 3 => s | 4 => x₁ | 5 => t | 6 => (t + c) / 2 | 7 => c
      | _ => c₁
    obtain ⟨g, hg, hg', hgI, hgi⟩ := exists_interpolation (m := 7) (x := x) fun i hi => by
      interval_cases i
      exacts [ha₁, left_lt_add_div_two.2 has, add_div_two_lt_right.2 has, hs, ht,
        left_lt_add_div_two.2 htc, add_div_two_lt_right.2 htc, hc₁]
    have h1 : ∀ y, HasDerivAt (fun y => g (6 * y - 5)) (deriv g (6 * y - 5) * 6) y := fun y => by
      have h2 : HasDerivAt (fun y : ℝ => 6 * y - 5) 6 y := by
        simpa using ((hasDerivAt_id y).const_mul 6).sub_const 5
      exact (hg.differentiable (by simp) _).hasDerivAt.comp y h2
    have h3 : ∀ (i : ℕ) (y : ℝ), 1 ≤ i → i ≤ 7 → 6 * y - 5 = i → g (6 * y - 5) = x i :=
      fun i y h1 h2 h3 => h3 ▸ hgi i h1 h2
    refine ⟨fun y => g (6 * y - 5), hg.comp (by fun_prop), fun y => ?_,
      fun y => Ioo_subset_Icc_self (hgI _), h3 1 _ ?_ ?_ ?_, h3 3 _ ?_ ?_ ?_, h3 4 _ ?_ ?_ ?_,
      h3 5 _ ?_ ?_ ?_, h3 7 _ ?_ ?_ ?_⟩
    · rw [(h1 y).deriv]
      exact mul_pos (hg' _) (by norm_num)
    all_goals norm_num
  have hS : ∀ x ∈ Icc a₁ c₁, ((0 : ℂ), x) ∈ H ⁻¹' U \ B ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ h i = x := by
    refine fun x hx => (hpts x hx).trans ⟨?_, fun ⟨i, h1, h2, h3⟩ => ?_⟩
    · rintro (rfl | rfl)
      exacts [⟨1, le_rfl, one_le_two, by simpa using hha⟩,
        ⟨2, one_le_two, le_rfl, by simpa using hhc⟩]
    · interval_cases i
      · exact Or.inl (h3.symm.trans (by simpa using hha))
      · exact Or.inr (h3.symm.trans (by simpa using hhc))
  obtain ⟨δ, f, hδ, hf, hfS, hf0, hfδ, hfT⟩ := exists_axisWindow hh hh' hhI hD hxΩ hout hon hS
  -- how wide the sheet in the box is
  obtain ⟨κ, hκ, hκh⟩ : ∃ κ > 0, ∀ y : ℝ, |y - 3 / 2| ≤ κ → |y - 3 / 2| ≤ 1 / 6 ∧ h y ∈ Icc s t ∧
      h₀ (h y) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (h (3 / 2)), x ∈ Icc s t ∧ h₀ x = 0 := by
      rw [hhx]
      exact Filter.Eventually.and (Icc_mem_nhds hs ht) hx
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (hh.continuous.continuousAt.eventually h1)
    refine ⟨min (r / 2) (1 / 6), by positivity, fun y hy => ?_⟩
    obtain ⟨h3, h4⟩ := le_min_iff.1 hy
    exact ⟨h4, h2 (by rw [Real.dist_eq]; linarith)⟩
  -- the planes are made smaller
  obtain ⟨ρ, hρ, hρ1, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ δ * ρ < ε := by
    refine ⟨min 1 (ε / (2 * δ)), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right 1 (ε / (2 * δ))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let S : ℂ × ℝ → ℂ × ℝ := fun q => (ρ • (swapAxes q).1, (swapAxes q).2)
  have hSf : ∀ q : ℂ × ℝ, |q.1.im| ≤ 1 → |q.2| ≤ 1 →
      H (f (S q)) = G ((f (S q)).2 + (δ * ρ * q.1.im : ℝ) * Complex.I, δ * ρ * q.2) ∧
        (f (S q)).1.im = δ * ρ * q.1.im ∧ (f (S q)).1.re = δ * ρ * q.2 := fun q h1 h2 => by
    have h3 : ‖(S q).1‖ ≤ 2 := by
      have h4 : ‖(q.2 : ℂ) + q.1.im * Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
        linarith)
      rw [norm_smul, Real.norm_of_nonneg hρ.le, swapAxes_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans h4
    have h4 : (f (S q)).1.im = δ * ρ * q.1.im := by
      rw [hfδ _ h3]
      simp [S, swapAxes_apply, mul_assoc]
    have h5 : (f (S q)).1.re = δ * ρ * q.2 := by
      rw [hfδ _ h3]
      simp [S, swapAxes_apply, mul_assoc]
    refine ⟨?_, h4, h5⟩
    show G (swapAxes (f (S q))) = _
    rw [swapAxes_apply, h4, h5]
  have hbox' : ∀ q : ℂ × ℝ, |q.1.im| ≤ 1 → |q.2| ≤ 1 → (f (S q)).2 ∈ Icc s t →
      (H (f (S q)) ∈ U ↔ h₀ (f (S q)).2 + δ * ρ * q.1.im = 0) := fun q h1 h2 h3 => by
    have h4 : ∀ x : ℝ, |x| ≤ 1 → |δ * ρ * x| < ε := fun x hx => by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hx).trans_lt hρε
    rw [(hSf q h1 h2).1, hbox _ (by simpa using h3) (by simpa using h4 _ h1) (h4 _ h2)]
    simp
  have hflat : ∀ q : ℂ × ℝ, |q.1.re - 3 / 2| ≤ 1 / 6 → (f (S q)).2 = h q.1.re := fun q hq => by
    have h1 : (S q).2 = q.1.re := by simp [S, swapAxes_apply]
    rw [← h1]
    refine hfT _ fun i h2 h3 h4 => absurd h4 ?_
    rw [h1, not_lt, le_abs]
    obtain ⟨h5, h6⟩ := abs_le.1 hq
    interval_cases i
    · left; push_cast; linarith
    · right; push_cast; linarith
  refine ⟨H ∘ f ∘ S, h, δ * ρ, κ, ?_, by positivity, hκ, hh, hh', hha, hhx, hhc, fun x => ?_,
    fun x b hx hb => ?_, fun q h1 h2 h3 => ?_, fun q h1 h2 h3 => ?_⟩
  · refine (ComparisonTheorems.WehrliEmbedded.isWindow_comp hf hD hHw.contDiff.contDiffOn
      hHw.injective.injOn (fun x _ => hHw.bijective_fderiv x) fun q hq => hq).comp_of_inverse
        (f := S) (g := fun q => swapAxes (ρ⁻¹ • q.1, q.2)) ?_ ?_ (fun q => ?_) fun q => ?_
    · exact (swapAxes.contDiff.fst.const_smul ρ).prodMk swapAxes.contDiff.snd
    · exact swapAxes.contDiff.comp ((contDiff_fst.const_smul _).prodMk contDiff_snd)
    · simp only [S, inv_smul_smul₀ hρ.ne']
      exact swapAxes_swapAxes q
    · simp only [S, swapAxes_swapAxes, smul_inv_smul₀ hρ.ne']
  · have h1 : S ((x : ℂ), (0 : ℝ)) = (0, x) := by simp [S, swapAxes_apply]
    rw [comp_apply, comp_apply, h1, hf0, hH0]
  · have h1 := (hSf (x + b * Complex.I, 0) (by simpa using hb) (by simp)).1
    have hm := strictMono_of_deriv_pos hh'
    rw [← hhs, ← hht, mem_Icc, hm.le_iff_le, hm.le_iff_le] at hx
    have h2 : |x - 3 / 2| ≤ 1 / 6 := abs_le.2 (by constructor <;> linarith [hx.1, hx.2])
    rw [hflat _ (by simpa using h2)] at h1
    simpa using h1
  · have h4 : |q.1.im| ≤ 1 := by rwa [abs_of_pos h1]
    have h5 : H (f (S q)) ∈ U ↔ f (S q) ∈ H ⁻¹' U \ B := by
      refine ⟨fun h6 => ⟨h6, fun h7 => ?_⟩, fun h6 => h6.1⟩
      have h8 := (hbox' q h4 h3 h7.1).1 h6
      have h9 := h0 _ h7.1
      have : 0 < δ * ρ * q.1.im := by positivity
      linarith
    refine h5.trans ((hfS _).trans ?_)
    have h6 : (S q).2 = q.1.re := by simp [S, swapAxes_apply]
    rw [h6]
    constructor
    · rintro ⟨i, h7, h8, h9⟩
      interval_cases i
      exacts [Or.inl (by simpa using h9), Or.inr (by simpa using h9)]
    · rintro (h7 | h7)
      exacts [⟨1, le_rfl, one_le_two, by simpa using h7⟩,
        ⟨2, one_le_two, le_rfl, by simpa using h7⟩]
  · obtain ⟨h4, h5, h6⟩ := hκh _ h1
    have h7 := hflat q h4
    have h8 := hbox' q h2 h3 (h7 ▸ h5)
    rw [h7, h6, zero_add] at h8
    refine h8.trans ?_
    simp [hδ.ne', hρ.ne']

end RefinedNotions.EmbeddedLocal
