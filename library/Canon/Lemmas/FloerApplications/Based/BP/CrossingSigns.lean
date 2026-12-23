/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.BP.CrossingSigns

/-!
# CrossingSigns on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.BP.CrossingSigns`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

open Set Filter Metric Topology Manifold3 HeegaardFloer

noncomputable section

namespace FarFloer.Based.BP

open FloerAnalysis FloerAnalysis.BP

variable (D : BasedDiagram)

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
    (show r (e p) = 0 by rw [he0]; exact Complex.ext (mul_zero _) (mul_zero _)) (fun x hx => ?_),
    ?_⟩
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

end FarFloer.Based.BP

