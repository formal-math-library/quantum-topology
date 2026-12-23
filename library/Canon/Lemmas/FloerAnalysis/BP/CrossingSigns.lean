/-
Crossing charts from two functions that change sign across the circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Quarters by signs

Let two continuous functions near a crossing vanish exactly on the lower and on the upper circles
and take all four pairs of signs arbitrarily near it.  Then some crossing chart has the quarters
of given pairs of signs, and the point measure of a function on the regions is the mean of its
four values by signs.

## Main results

* `FloerAnalysis.BP.exists_chart_of_signs`: the chart.
* `FloerAnalysis.BP.pointMeasureAt_eq_of_signs`: the point measure.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- A continuous function on the disc that vanishes exactly on a line through the centre and
takes both signs has the sign of the coordinate across the line or the opposite one. -/
theorem exists_sign_across {g : ℂ → ℝ} (hg : ContinuousOn g (ball 0 1)) (L : ℂ →L[ℝ] ℝ)
    (hzero : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 ↔ L z = 0)
    (hpos : ∃ z ∈ ball (0 : ℂ) 1, 0 < g z) (hneg : ∃ z ∈ ball (0 : ℂ) 1, g z < 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ ball (0 : ℂ) 1, L z ≠ 0 → 0 < ε * L z * g z := by
  have hside : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * L z},
      ∀ w ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * L z}, 0 < g z * g w := by
    intro s z hz w hw
    refine CornerChart.mul_pos_of_isPreconnected
      ((convex_ball (0 : ℂ) 1).inter
        (convex_halfSpace_gt (s • L).toLinearMap.isLinear 0)).isPreconnected
      (hg.mono inter_subset_left) (fun u hu h0 => ?_) hz hw
    have hL := (hzero u hu.1).1 h0
    have hu' : 0 < s * L u := hu.2
    simp [hL] at hu'
  obtain ⟨a, ha, hga⟩ := hpos
  obtain ⟨b, hb, hgb⟩ := hneg
  have haL : L a ≠ 0 := fun h => hga.ne' ((hzero a ha).2 h)
  have hbL : L b ≠ 0 := fun h => hgb.ne ((hzero b hb).2 h)
  rcases lt_or_gt_of_ne haL with hla | hla <;> rcases lt_or_gt_of_ne hbL with hlb | hlb
  · nlinarith [hside (-1) a ⟨ha, by simpa using hla⟩ b ⟨hb, by simpa using hlb⟩]
  · refine ⟨-1, Or.inr rfl, fun z hz hz0 => ?_⟩
    rcases lt_or_gt_of_ne hz0 with h | h
    · nlinarith [hside (-1) a ⟨ha, by simpa using hla⟩ z ⟨hz, by simpa using h⟩]
    · nlinarith [hside 1 b ⟨hb, by simpa using hlb⟩ z ⟨hz, by simpa using h⟩]
  · refine ⟨1, Or.inl rfl, fun z hz hz0 => ?_⟩
    rcases lt_or_gt_of_ne hz0 with h | h
    · nlinarith [hside (-1) b ⟨hb, by simpa using hlb⟩ z ⟨hz, by simpa using h⟩]
    · nlinarith [hside 1 a ⟨ha, by simpa using hla⟩ z ⟨hz, by simpa using h⟩]
  · nlinarith [hside 1 a ⟨ha, by simpa using hla⟩ b ⟨hb, by simpa using hlb⟩]

variable (D : PointedDiagram)

/-- **A crossing chart with given quarters.**  Its quarter `j` lies where the function of the
upper circles has the sign of the real part there and that of the lower circles the sign of the
imaginary part. -/
theorem exists_chart_of_signs {p : D.Surface} (hp : p ∈ circleSet D.lower ∩ circleSet D.upper)
    {U : Set D.Surface} (hU : U ∈ 𝓝 p) {sa sb : D.Surface → ℝ} (hca : ContinuousOn sa U)
    (hcb : ContinuousOn sb U) (hza : ∀ x ∈ U, x ∈ circleSet D.lower ↔ sa x = 0)
    (hzb : ∀ x ∈ U, x ∈ circleSet D.upper ↔ sb x = 0)
    (hnear : ∀ j : ZMod 4, ∃ᶠ x in 𝓝 p,
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb x ∧ 0 < (-1 : ℝ) ^ (j.val / 2) * sa x) :
    ∃ c, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p c ∧
      ∀ j, cornerSet c j ⊆ {x ∈ U | 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb x ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * sa x} := by
  obtain ⟨e, ht, hps, he0, hsU, hax⟩ := exists_crossing_chart D hp hU
  have hsymm : MapsTo e.symm (ball 0 1) U := fun z hz => hsU (e.map_target (ht ▸ hz))
  have hax' : ∀ z ∈ ball (0 : ℂ) 1,
      (sa (e.symm z) = 0 ↔ z.im = 0) ∧ (sb (e.symm z) = 0 ↔ z.re = 0) := fun z hz => by
    have hzt : z ∈ e.target := ht ▸ hz
    have h := hax _ (e.map_target hzt)
    rw [e.right_inv hzt] at h
    exact ⟨(hza _ (hsymm hz)).symm.trans h.1, (hzb _ (hsymm hz)).symm.trans h.2⟩
  have hsample : ∀ j : ZMod 4, ∃ z ∈ ball (0 : ℂ) 1,
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb (e.symm z) ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * sa (e.symm z) := by
    intro j
    obtain ⟨x, hx, hxs⟩ := ((hnear j).and_eventually (e.open_source.mem_nhds hps)).exists
    exact ⟨e x, ht ▸ e.map_source hxs, by rwa [e.left_inv hxs]⟩
  have hcont : ContinuousOn e.symm (ball 0 1) := ht ▸ e.continuousOn_symm
  obtain ⟨z₀, hz₀, hb₀, ha₀⟩ := hsample 0
  obtain ⟨z₂, hz₂, hb₂, ha₂⟩ := hsample 2
  simp [show (2 : ZMod 4).val = 2 from rfl] at ha₀ hb₀ ha₂ hb₂
  obtain ⟨εa, hεa, hsa⟩ := exists_sign_across (hca.comp hcont hsymm) Complex.imCLM
    (fun z hz => (hax' z hz).1) ⟨z₀, hz₀, ha₀⟩ ⟨z₂, hz₂, ha₂⟩
  obtain ⟨εb, hεb, hsb⟩ := exists_sign_across (hcb.comp hcont hsymm) Complex.reCLM
    (fun z hz => (hax' z hz).2) ⟨z₀, hz₀, hb₀⟩ ⟨z₂, hz₂, hb₂⟩
  have hb1 : εb * εb = 1 := by rcases hεb with rfl | rfl <;> norm_num
  have ha1 : εa * εa = 1 := by rcases hεa with rfl | rfl <;> norm_num
  let r : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ⟨εb * z.re, εa * z.im⟩
      invFun := fun z => ⟨εb * z.re, εa * z.im⟩
      left_inv := fun z => by apply Complex.ext <;> simp [← mul_assoc, hb1, ha1]
      right_inv := fun z => by apply Complex.ext <;> simp [← mul_assoc, hb1, ha1]
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.mul Complex.continuous_re).prodMk
          (continuous_const.mul Complex.continuous_im))
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.mul Complex.continuous_re).prodMk
          (continuous_const.mul Complex.continuous_im)) }
  have hr : ∀ z, ‖r.symm z‖ = ‖z‖ := fun z => by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    show √(εb * z.re * (εb * z.re) + εa * z.im * (εa * z.im)) = _
    rw [mul_mul_mul_comm, mul_mul_mul_comm εa, hb1, ha1, one_mul, one_mul]
  set e' := e.transHomeomorph r with he'
  have ht' : e'.target = ball 0 1 := by
    ext z
    simp [he', ht, hr]
  refine ⟨_, CornerChart.isCrossingChart_onUniv (Ψ := e') ht' (by simpa [he'] using hps)
    (show r (e p) = 0 by rw [he0]; exact Complex.ext (mul_zero _) (mul_zero _)) (fun x hx => ?_), ?_⟩
  · obtain ⟨h1, h2⟩ := hax x (by simpa [he'] using hx)
    rcases hεa with rfl | rfl <;> rcases hεb with rfl | rfl <;> simp [he', r, h1, h2]
  · rintro j x ⟨z, hz, rfl⟩
    have hzr : r.symm z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hr]
      exact ((mem_sector_iff j z).1 hz).1
    have hval : ((CornerChart.onUniv e').symm z : D.Surface) = e.symm (r.symm z) := rfl
    simp only [hval]
    have h1 : (r.symm z).re = εb * z.re := rfl
    have h2 : (r.symm z).im = εa * z.im := rfl
    have hb0 : εb * z.re ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one hb1) (re_ne_zero_of_mem_sector hz)
    have ha0 : εa * z.im ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one ha1) (im_ne_zero_of_mem_sector hz)
    have kb := hsb _ hzr (by rw [Complex.reCLM_apply, h1]; exact hb0)
    have ka := hsa _ hzr (by rw [Complex.imCLM_apply, h2]; exact ha0)
    rw [Complex.reCLM_apply, h1, ← mul_assoc, hb1, one_mul] at kb
    rw [Complex.imCLM_apply, h2, ← mul_assoc, ha1, one_mul] at ka
    obtain ⟨-, hre, him⟩ := (mem_sector_iff j z).1 hz
    have key : ∀ {s u g : ℝ}, 0 < s * u → 0 < u * g → 0 < s * g := fun {s u g} h h' => by
      rcases mul_pos_iff.1 h with ⟨hs, hu⟩ | ⟨hs, hu⟩
      · exact mul_pos hs (pos_of_mul_pos_right (by linarith) hu.le)
      · rcases mul_pos_iff.1 h' with ⟨h'', -⟩ | ⟨-, hg⟩
        · linarith
        · exact mul_pos_of_neg_of_neg hs hg
    exact ⟨hsymm hzr, key hre kb, key him ka⟩

/-- **The point measure by signs.** -/
theorem pointMeasureAt_eq_of_signs {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p)
    {sa sb : D.Surface → ℝ} (hca : ContinuousOn sa U) (hcb : ContinuousOn sb U)
    (hza : ∀ x ∈ U, x ∈ circleSet D.lower ↔ sa x = 0)
    (hzb : ∀ x ∈ U, x ∈ circleSet D.upper ↔ sb x = 0)
    (hnear : ∀ j : ZMod 4, ∃ᶠ x in 𝓝 p,
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb x ∧ 0 < (-1 : ℝ) ^ (j.val / 2) * sa x)
    {f : D.Surface → ℤ} (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ᶠ y in 𝓝 x, f y = f x) {v : ZMod 4 → ℤ}
    (hv : ∀ j, ∀ x ∈ U, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb x →
      0 < (-1 : ℝ) ^ (j.val / 2) * sa x → f x = v j) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p = (∑ j, (v j : ℚ)) / 4 := by
  obtain ⟨c, hc, hsub⟩ := exists_chart_of_signs D hp hU hca hcb hza hzb hnear
  rw [pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) (eq_on_regions hf)
    hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2, h3⟩ := hsub j ⟨_, CornerChart.middle_mem_sector j, rfl⟩
  rw [show f (quadrantPoint c j) = v j from hv j _ h1 h2 h3]

end FloerAnalysis.BP
