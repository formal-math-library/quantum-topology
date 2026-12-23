/-
Changes of parameter of the interval which make two given end coordinates even.
-/
import Canon.Lemmas.Clasper.ArcReparam
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Even ends of the interval

Given coordinates near the two ends of `[0, 1]`, vanishing there and increasing inwards, some
diffeomorphism of the interval fixing the ends makes both of them linear near the ends.

## Main results

* `Manifold.exists_evenEnds`
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Manifold

/-- A coordinate at `0` extended to the line, with bounds on a smaller interval. -/
private theorem exists_endFun {u : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hu : ContDiffOn ℝ ∞ u (Icc 0 η)) (h0 : u 0 = 0) (hpos : 0 < derivWithin u (Icc 0 η) 0) :
    ∃ (g : ℝ → ℝ) (δ : ℝ) (k : ℝ), ContDiff ℝ ∞ g ∧ 0 < δ ∧ δ ≤ η ∧ δ ≤ 1 / 4 ∧ 0 < k ∧
      g 0 = 0 ∧ EqOn g u (Icc 0 δ) ∧ (∀ s ∈ Icc 0 δ, 0 < deriv g s) ∧
      ∀ s ∈ Icc 0 δ, g s ≤ k * s := by
  obtain ⟨g, hg, hgu⟩ := Clasper.exists_contDiff_eqOn_Icc hη hu
  have hmem : (0 : ℝ) ∈ Icc 0 η := left_mem_Icc.2 hη.le
  have hg0 : g 0 = 0 := (hgu hmem).trans h0
  have hd0 : 0 < deriv g 0 := by
    rw [← ((hg.differentiable (by simp) 0).derivWithin (uniqueDiffOn_Icc hη 0 hmem)),
      derivWithin_congr hgu (hgu hmem)]
    exact hpos
  have hc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_const_lt hd0)
  set δ := min (min η (1 / 4)) (r / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hη (by norm_num)) (by linarith)
  have hδpos : ∀ s ∈ Icc 0 δ, 0 < deriv g s := fun s hs => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [min_le_right (min η (1 / 4)) (r / 2), hs.2])
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ)).image hc |>.bddAbove
  refine ⟨g, δ, max B 1, hg, hδ, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), lt_of_lt_of_le one_pos (le_max_right _ _), hg0,
    fun s hs => hgu ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩, hδpos,
    fun s hs => ?_⟩
  have := (convex_Icc (0 : ℝ) δ).image_sub_le_mul_sub_of_deriv_le hg.continuous.continuousOn
    (hg.differentiable (by simp)).differentiableOn (C := max B 1)
    (fun x hx => (hB (mem_image_of_mem _ (interior_subset hx))).trans (le_max_left _ _))
    0 (left_mem_Icc.2 hδ.le) s hs hs.1
  simpa [hg0] using this

/-- The cut-off at `0` of width `δ`. -/
private def endCut (δ s : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * s / δ - 1)

private theorem endCut_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ δ / 2) : endCut δ s = 1 := by
  rw [endCut, Real.smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one hδ]
  linarith

private theorem endCut_of_ge {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) : endCut δ s = 0 := by
  rw [endCut, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]
  linarith

private theorem antitone_endCut {δ : ℝ} (hδ : 0 < δ) : Antitone (endCut δ) := fun s t hst =>
  sub_le_sub_left (Real.smoothTransition.monotone (by gcongr)) _

/-- The correction of the parameter at `0`. -/
private def endShift (δ k : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  endCut δ s * (s - g s / k)

private theorem endShift_eq_zero {δ k s : ℝ} (g : ℝ → ℝ) (hδ : 0 < δ) (hs : δ ≤ s) :
    endShift δ k g s = 0 := by
  rw [endShift, endCut_of_ge hδ hs, zero_mul]

private theorem contDiff_endShift (δ k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (endShift δ k g) := by
  unfold endShift endCut
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))).mul
    (contDiff_id.sub (hg.div_const k))

private theorem deriv_endShift_lt_one {δ k : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hδ : 0 < δ)
    (hk : 0 < k) (hpos : ∀ s ∈ Icc 0 δ, 0 < deriv g s) (hle : ∀ s ∈ Icc 0 δ, g s ≤ k * s)
    {s : ℝ} (hs : 0 ≤ s) : deriv (endShift δ k g) s < 1 := by
  rcases lt_or_ge δ s with h | h
  · have heq : endShift δ k g =ᶠ[𝓝 s] fun _ => 0 :=
      (eventually_gt_nhds h).mono fun t ht => endShift_eq_zero g hδ ht.le
    rw [heq.deriv_eq, deriv_const]
    exact one_pos
  · have hcut : ContDiff ℝ ∞ (endCut δ) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
    have h1 : HasDerivAt (endShift δ k g)
        (deriv (endCut δ) s * (s - g s / k) + endCut δ s * (1 - deriv g s / k)) s :=
      ((hcut.differentiable (by simp) s).hasDerivAt).mul ((hasDerivAt_id s).sub
        (((hg.differentiable (by simp) s).hasDerivAt).div_const k))
    rw [h1.deriv]
    have hd : deriv (endCut δ) s ≤ 0 := (antitone_endCut hδ).deriv_nonpos
    have hsub : 0 ≤ s - g s / k := by
      rw [sub_nonneg, div_le_iff₀ hk]
      linarith [hle s ⟨hs, h⟩]
    have hg' : 0 < deriv g s / k := div_pos (hpos s ⟨hs, h⟩) hk
    have hb : 0 ≤ endCut δ s ∧ endCut δ s ≤ 1 :=
      ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    rcases hb.1.eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith
    · nlinarith [mul_pos h0 hg']

/-- **Even ends.** Two coordinates near the ends of `[0, 1]`, zero at their ends and increasing
inwards, become linear near the ends after one change of parameter fixing the ends. -/
theorem exists_evenEnds {u₀ u₁ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (Icc 0 η)) (h₀ : u₀ 0 = 0)
    (hp₀ : 0 < derivWithin u₀ (Icc 0 η) 0) (hu₁ : ContDiffOn ℝ ∞ u₁ (Icc 0 η)) (h₁ : u₁ 0 = 0)
    (hp₁ : 0 < derivWithin u₁ (Icc 0 η) 0) :
    ∃ (φ : ℝ → ℝ) (δ k : ℝ), ContDiffOn ℝ ∞ φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧ InjOn φ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) s) ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < k ∧
      ∀ s ∈ Icc 0 δ, φ s ∈ Icc 0 η ∧ u₀ (φ s) = k * s ∧
        1 - φ (1 - s) ∈ Icc 0 η ∧ u₁ (1 - φ (1 - s)) = k * s := by
  obtain ⟨g, δ₀, k₀, hg, hδ₀, hδη, hδ4, hk₀, hg0, hgu, hgd, hgle⟩ :=
    exists_endFun hη hu₀ h₀ hp₀
  obtain ⟨g', δ₁, k₁, hg', hδ₁, hδη', hδ4', hk₁, hg0', hgu', hgd', hgle'⟩ :=
    exists_endFun hη hu₁ h₁ hp₁
  set k := max k₀ k₁
  have hk : 0 < k := hk₀.trans_le (le_max_left _ _)
  have hle : ∀ s ∈ Icc 0 δ₀, g s ≤ k * s := fun s hs =>
    (hgle s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1)
  have hle' : ∀ s ∈ Icc 0 δ₁, g' s ≤ k * s := fun s hs =>
    (hgle' s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1)
  set E₀ := endShift δ₀ k g
  set E₁ := endShift δ₁ k g'
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_endShift δ₀ k hg
  have hE₁ : ContDiff ℝ ∞ E₁ := contDiff_endShift δ₁ k hg'
  set ψ : ℝ → ℝ := fun s => s - E₀ s + E₁ (1 - s) with hψdef
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_id.sub hE₀).add (hE₁.comp (contDiff_const.sub contDiff_id))
  have hψd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ψ s := fun s hs => by
    have d0 : HasDerivAt E₀ (deriv E₀ s) s := (hE₀.differentiable (by simp) s).hasDerivAt
    have d1 : HasDerivAt E₁ (deriv E₁ (1 - s)) (1 - s) :=
      (hE₁.differentiable (by simp) _).hasDerivAt
    have d2 : HasDerivAt ψ (1 - deriv E₀ s + deriv E₁ (1 - s) * (-1)) s :=
      ((hasDerivAt_id s).sub d0).add (d1.comp s ((hasDerivAt_id s).const_sub 1))
    rw [d2.deriv]
    have b0 : deriv E₀ s < 1 := deriv_endShift_lt_one hg hδ₀ hk hgd hle hs.1
    have b1 : deriv E₁ (1 - s) < 1 :=
      deriv_endShift_lt_one hg' hδ₁ hk hgd' hle' (by linarith [hs.2])
    rcases le_or_gt s (1 / 2) with h | h
    · have : E₁ =ᶠ[𝓝 (1 - s)] fun _ => 0 :=
        (eventually_gt_nhds (show δ₁ < 1 - s by linarith)).mono fun t ht =>
          endShift_eq_zero g' hδ₁ ht.le
      rw [this.deriv_eq, deriv_const]
      linarith
    · have : E₀ =ᶠ[𝓝 s] fun _ => 0 :=
        (eventually_gt_nhds (show δ₀ < s by linarith)).mono fun t ht =>
          endShift_eq_zero g hδ₀ ht.le
      rw [this.deriv_eq, deriv_const]
      linarith
  have hψ0 : ψ 0 = 0 := by
    show 0 - endShift δ₀ k g 0 + endShift δ₁ k g' (1 - 0) = 0
    rw [endShift_eq_zero g' hδ₁ (by linarith), endShift, hg0]
    simp
  have hψ1 : ψ 1 = 1 := by
    show 1 - endShift δ₀ k g 1 + endShift δ₁ k g' (1 - 1) = 1
    rw [endShift_eq_zero g hδ₀ (by linarith), endShift, sub_self, hg0']
    simp
  have hmono : StrictMonoOn ψ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hψ.continuous.continuousOn
      fun s hs => hψd s (interior_subset hs)
  have himg : ψ '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      constructor
      · rw [← hψ0]
        exact hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
      · rw [← hψ1]
        exact hmono.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
    · have := intermediate_value_Icc (zero_le_one (α := ℝ)) hψ.continuous.continuousOn
      rwa [hψ0, hψ1] at this
  set φ : ℝ → ℝ := invFunOn ψ (Icc 0 1)
  have hφψ : ∀ t ∈ Icc (0 : ℝ) 1, φ (ψ t) = t := fun t ht =>
    hmono.injOn.leftInvOn_invFunOn ht
  have hψφ : ∀ s ∈ Icc (0 : ℝ) 1, ψ (φ s) = s := fun s hs =>
    invFunOn_eq (show s ∈ ψ '' Icc 0 1 by rw [himg]; exact hs)
  have hφmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs =>
    invFunOn_mem (show s ∈ ψ '' Icc 0 1 by rw [himg]; exact hs)
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have := Jordan.continuousOn_invFunOn isCompact_Icc hψ.continuous.continuousOn hmono.injOn
    rwa [himg] at this
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, (fderivWithin ℝ ψ (Icc 0 1) t).IsInvertible := fun t ht => by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv ψ t) (hψd t ht).ne'), ?_⟩
    rw [(hψ.differentiable (by simp) t).fderivWithin (hu t ht)]
    ext
    simp
  have hφs : ContDiffOn ℝ ∞ φ (Icc 0 1) :=
    contDiffOn_of_comp_left hu hu hψ.contDiffOn hinv hφmaps hφc
      (contDiffOn_id.congr fun s hs => hψφ s hs)
  have hφd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) s := fun s hs => by
    have h1 : HasDerivWithinAt (ψ ∘ φ) (deriv ψ (φ s) * derivWithin φ (Icc 0 1) s) (Icc 0 1) s :=
      (hψ.differentiable (by simp) _).hasDerivAt.comp_hasDerivWithinAt s
        ((hφs.differentiableOn (by simp)) s hs).hasDerivWithinAt
    have h2 : HasDerivWithinAt (ψ ∘ φ) 1 (Icc 0 1) s :=
      (hasDerivWithinAt_id s _).congr (fun t ht => hψφ t ht) (hψφ s hs)
    have h3 := (hu s hs).eq_deriv _ h1 h2
    exact pos_of_mul_pos_right (by rw [h3]; exact one_pos) (hψd _ (hφmaps hs)).le
  -- near the ends
  have hnear : ∀ (d : ℝ), 0 < d → d ≤ δ₀ / 2 → d ≤ δ₁ / 2 → ∀ t ∈ Icc 0 d,
      ψ t = g t / k ∧ 1 - ψ (1 - t) = g' t / k := fun d _ hd0 hd1 t ht => by
    constructor
    · show t - endShift δ₀ k g t + endShift δ₁ k g' (1 - t) = _
      rw [endShift_eq_zero g' hδ₁ (by linarith [ht.2]), endShift,
        endCut_of_le hδ₀ (ht.2.trans hd0)]
      ring
    · show 1 - (1 - t - endShift δ₀ k g (1 - t) + endShift δ₁ k g' (1 - (1 - t))) = _
      rw [endShift_eq_zero g hδ₀ (by linarith [ht.2]), sub_sub_cancel, endShift,
        endCut_of_le hδ₁ (ht.2.trans hd1)]
      ring
  set d := min (δ₀ / 2) (δ₁ / 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hd1 : d ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hlow : 0 < ψ d := hψ0 ▸ hmono (left_mem_Icc.2 zero_le_one) ⟨hd0.le, hd1⟩ hd0
  have hhigh : 0 < 1 - ψ (1 - d) := by
    have := hmono ⟨sub_nonneg.2 hd1, by linarith⟩ (right_mem_Icc.2 zero_le_one)
      (show 1 - d < 1 by linarith)
    rw [hψ1] at this
    linarith
  refine ⟨φ, min (min (ψ d) (1 - ψ (1 - d))) 1, k, hφs, hφmaps, ?_, ?_, ?_, ?_, hφd,
    lt_min (lt_min hlow hhigh) one_pos, min_le_right _ _, hk, fun s hs => ?_⟩
  · have := hφψ 0 (left_mem_Icc.2 zero_le_one)
    rwa [hψ0] at this
  · have := hφψ 1 (right_mem_Icc.2 zero_le_one)
    rwa [hψ1] at this
  · exact fun t ht => ⟨ψ t, himg ▸ mem_image_of_mem ψ ht, hφψ t ht⟩
  · exact fun s hs t ht h => by rw [← hψφ s hs, ← hψφ t ht, h]
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hsI' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have hs0 : φ s ≤ d := by
    by_contra h
    have := hmono ⟨hd0.le, hd1⟩ (hφmaps hsI) (not_le.1 h)
    rw [hψφ s hsI] at this
    linarith [hs.2, min_le_left (min (ψ d) (1 - ψ (1 - d))) 1, min_le_left (ψ d) (1 - ψ (1 - d))]
  have hs1 : 1 - φ (1 - s) ≤ d := by
    by_contra h
    have := hmono (hφmaps hsI') ⟨sub_nonneg.2 hd1, by linarith⟩
      (show φ (1 - s) < 1 - d by linarith [not_le.1 h])
    rw [hψφ _ hsI'] at this
    linarith [hs.2, min_le_left (min (ψ d) (1 - ψ (1 - d))) 1, min_le_right (ψ d) (1 - ψ (1 - d))]
  have ht : φ s ∈ Icc 0 d := ⟨(hφmaps hsI).1, hs0⟩
  have ht' : 1 - φ (1 - s) ∈ Icc 0 d := ⟨sub_nonneg.2 (hφmaps hsI').2, hs1⟩
  have e0 := (hnear d hd0 (min_le_left _ _) (min_le_right _ _) _ ht).1
  have e1 := (hnear d hd0 (min_le_left _ _) (min_le_right _ _) _ ht').2
  rw [hψφ s hsI] at e0
  rw [sub_sub_cancel, hψφ _ hsI', sub_sub_cancel] at e1
  have hd' : d ≤ δ₀ ∧ d ≤ δ₁ :=
    ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)⟩
  refine ⟨⟨ht.1, ht.2.trans (hd'.1.trans hδη)⟩, ?_, ⟨ht'.1, ht'.2.trans (hd'.2.trans hδη')⟩, ?_⟩
  · rw [← hgu ⟨ht.1, ht.2.trans hd'.1⟩]
    linarith [(eq_div_iff hk.ne').1 e0]
  · rw [← hgu' ⟨ht'.1, ht'.2.trans hd'.2⟩]
    linarith [(eq_div_iff hk.ne').1 e1]

end Manifold

end
