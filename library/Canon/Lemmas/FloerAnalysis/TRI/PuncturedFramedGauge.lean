/-
The gauge of a framed strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies

/-!
# The gauge of a framed strip

The gauge of a tamed family on the strip looks at the points of the edges of the same height, so
it has no meaning next to a puncture, and in the coordinate at a puncture one takes the gauge of
the family of that chart.  The two differ by a factor that commutes with `i`, and switching the
parameter of this factor off away from the puncture gives one field `G` on the punctured strip
with `G i = K G` that fixes the real vectors of the edges and is the gauge of a chart in each end.

## Main definitions

* `FloerAnalysis.Punctured.edgeCorrection`, `FloerAnalysis.Punctured.gaugeSwitch`,
  `FloerAnalysis.Punctured.framedGauge`.

## Main results

* `FloerAnalysis.Punctured.IsFramedStrip.framedGauge_props`: the field.
* `FloerAnalysis.Punctured.IsFramedStrip.isScaledGauge_framedGauge`: it and its inverse change
  frames of sections.
-/

open Complex Set Filter HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge TR

variable {d : ℕ} {C : Finset ℝ}

/-- The part of the gauge of a family that corrects the interior gauge at the edges. -/
def edgeCorrection (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  tripleMap (mulI d, (triple J q).2)

/-- The factor that takes the correction of the strip chart to that of the chart at `c i`, with
its parameter switched off away from the puncture. -/
def gaugeSwitch (C : Finset ℝ) (c : ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (edgeCorrection (mainFamily C K) (punctureCut hole c x, x)) *
    edgeCorrection (cornerFamily c K) (punctureCut hole c x, holoMap (cornerMap c) x)

/-- The gauge of a framed strip. -/
def framedGauge (C : Finset ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  interiorMap (K (1, x)) * edgeCorrection (mainFamily C K) (1, x) *
    (1 + ∑ c ∈ C, (gaugeSwitch C c K x - 1))

/-- The gauge is the interior gauge times the correction. -/
theorem interiorMap_mul_edgeCorrection (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (q : ℝ × ℝ × ℝ) : interiorMap (J q) * edgeCorrection J q = familyGauge J q := by
  simp [edgeCorrection, familyGauge, tripleMap, triple, interiorMap_mulI]

/-- The correction of a tamed family is invertible, commutes with `i` and is smooth. -/
theorem edgeCorrection_props {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) :
    (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsUnit (edgeCorrection J q) ∧ Commute (edgeCorrection J q) (mulI d)) ∧
      ContDiffOn ℝ ∞ (edgeCorrection J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hm := mul_cutoff_mem hq.1 q.2.1
    simp only [edgeCorrection, tripleMap, triple, interiorMap_mulI, one_mul]
    refine ⟨(hJ.isUnit_correction₀ hq.1 q.2.2 q.2.1).mul (hJ.isUnit_correction₁ hq.1 q.2.2 q.2.1),
      Commute.mul_left ?_ ?_⟩
    · exact ContinuousLinearMap.ext fun v => correction_I (hJ.sq _ hm.1 0 h0 q.2.2)
        (hJ.isUnit_interior hm.1 h0 q.2.2) v
    · exact ContinuousLinearMap.ext fun v => correction_I (hJ.sq _ hm.2 1 h1 q.2.2)
        (hJ.isUnit_interior hm.2 h1 q.2.2) v
  · exact ContDiffAt.comp_contDiffWithinAt
      (f := fun q => (mulI d, (triple J q).2)) (g := tripleMap) q
      (contDiffAt_tripleMap (hJ.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).1 h0 q.2.2)
        (hJ.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).2 h1 q.2.2))
      (contDiffWithinAt_const.prodMk (contDiffOn_triple hJs q hq).snd)

/-- A family that starts at `i` has no correction at the parameter zero. -/
theorem edgeCorrection_start {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ x, J (0, x) = mulI d) (x : ℝ × ℝ) : edgeCorrection J (0, x) = 1 := by
  simp [edgeCorrection, tripleMap, triple, edgePoint, h, interiorMap_mulI, correction_mulI]

/-- On an edge the correction is that of the structure there. -/
theorem edgeCorrection_edge {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ x, J (0, x) = mulI d) (τ : ℝ) {x : ℝ × ℝ} (hx : x.1 = 0 ∨ x.1 = 1) :
    edgeCorrection J (τ, x) = correction (J (τ, x)) := by
  obtain ⟨e0, e3, e2, e1⟩ := cutoff_edges
  obtain ⟨s, t⟩ := x
  rcases hx with rfl | rfl <;>
    simp [edgeCorrection, tripleMap, triple, edgePoint, h, interiorMap_mulI, correction_mulI,
      e0, e1, e2, e3]

variable {c : ℝ}

/-- The coordinate of a point near a puncture: it stays in the strip, keeps edges and is undone. -/
theorem cornerMap_near (hC : IsSpaced C) (hc : c ∈ C) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    (holoMap (cornerMap c) x).1 ∈ Icc (0 : ℝ) 1 ∧
      Real.exp (2 * π * (holoMap (cornerMap c) x).2) =
        cornerSize c (equivRealProdCLM.symm x) ∧
      (x.1 = 0 ∨ x.1 = 1 →
        (holoMap (cornerMap c) x).1 = 0 ∨ (holoMap (cornerMap c) x).1 = 1) ∧
      holoMap (cornerInv c) (holoMap (cornerMap c) x) = x ∧
      (cornerSize c (equivRealProdCLM.symm x) ≤ 5 / 64 →
        endCut keep (holoMap (cornerMap c) x) = 1 ∧
          cornerPoint c (holoMap (cornerMap c) x) = x) := by
  set z := equivRealProdCLM.symm x with hz
  have hre : z.re = x.1 := by simp [hz, equivRealProdCLM_symm_apply]
  have hre' : z.re ∈ Icc (0 : ℝ) 1 := hre ▸ hx.1.1
  have hm : (holoMap (cornerMap c) x).1 ∈ Icc (0 : ℝ) 1 := by
    simpa [holoMap, ← hz, equivRealProdCLM_apply] using re_cornerMap_mem (c := c) hre'
  have hexp : Real.exp (2 * π * (holoMap (cornerMap c) x).2) = cornerSize c z := by
    have hne : 0 < ‖cornerExp c z - 1‖ := norm_pos_iff.2 fun h => hx.2 c hc (by
      simp [cornerSize, ← hz, h])
    have e : (holoMap (cornerMap c) x).2 = (cornerMap c z).im := by
      simp [holoMap, ← hz, equivRealProdCLM_apply]
    rw [e, im_cornerMap, cornerSize, normSq_eq_norm_sq,
      show 2 * π * (Real.log ‖cornerExp c z - 1‖ / π) =
        Real.log ‖cornerExp c z - 1‖ + Real.log ‖cornerExp c z - 1‖ by field_simp; ring,
      Real.exp_add, Real.exp_log hne, sq]
  have hp : x + (0, -c) ∈ triangleStrip := by
    refine ⟨⟨by simpa using hx.1.1, trivial⟩, fun e => hx.2 c hc ?_⟩
    rw [mem_singleton_iff, Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.fst_zero, Prod.snd_zero] at e1 e2
    have hx2 : x.2 = c := by linarith
    simp [cornerSize, cornerExp, equivRealProdCLM_symm_apply, e1, hx2]
  have hinv : holoMap (cornerInv c) (holoMap (cornerMap c) x) = x := by
    rw [holoMap_cornerInv_eq, ← cornerCoordAt_eq, cornerCoordAt, cornerInv_cornerCoord hp,
      add_assoc]
    simp
  refine ⟨hm, hexp, fun he => ?_, hinv, fun hs => ?_⟩
  · simpa [holoMap, ← hz, equivRealProdCLM_apply] using
      re_cornerMap_eq_zero_or_one (c := c) (z := z) (by rw [hre]; exact he)
  · refine ⟨(endCut_keep_eq _).1 (hexp.trans_le hs), ?_⟩
    rw [(cornerPoint_mem hC hc hm).2.2.2 (hexp.trans_le (hs.trans (by norm_num))), hinv]

/-- The cutoff of a switch takes values in the unit interval. -/
theorem holeCut_mem (c : ℝ) (x : ℝ × ℝ) : punctureCut hole c x ∈ Icc (0 : ℝ) 1 :=
  profile_mem_Icc _ _ _

/-- Far from a puncture its switch is off. -/
theorem holeCut_eq_zero {x : ℝ × ℝ} (h : 1 / 64 ≤ cornerSize c (equivRealProdCLM.symm x)) :
    punctureCut hole c x = 0 :=
  profile_of_ge (by norm_num) h

namespace IsFramedStrip

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
  (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C)

include hK

/-- A switch that is off is the identity. -/
theorem gaugeSwitch_eq_one {x : ℝ × ℝ} (h : punctureCut hole c x = 0) :
    gaugeSwitch C c K x = 1 := by
  rw [gaugeSwitch, h, edgeCorrection_start (fun y => by simp [mainFamily, hK.start]),
    edgeCorrection_start (fun y => by simp [cornerFamily, hK.start]), Ring.inverse_one, one_mul]

include hC

/-- The product of the switches is the one that is on. -/
theorem switches_eq {x : ℝ × ℝ} :
    (1 + ∑ c ∈ C, (gaugeSwitch C c K x - 1) = 1 ∧ ∀ c ∈ C, gaugeSwitch C c K x = 1) ∨
      ∃ c ∈ C, punctureCut hole c x ≠ 0 ∧
        1 + ∑ e ∈ C, (gaugeSwitch C e K x - 1) = gaugeSwitch C c K x := by
  by_cases h : ∃ c ∈ C, punctureCut hole c x ≠ 0
  · obtain ⟨c, hc, hne⟩ := h
    refine Or.inr ⟨c, hc, hne, ?_⟩
    have hlt : cornerSize c (equivRealProdCLM.symm x) < 1 / 12 :=
      lt_of_lt_of_le (not_le.1 fun hge => hne (holeCut_eq_zero hge)) (by norm_num)
    rw [Finset.sum_eq_single_of_mem c hc fun e he hec => sub_eq_zero.2
      (hK.gaugeSwitch_eq_one (holeCut_eq_zero
        (le_trans (by norm_num) (hC.le_cornerSize hc he (Ne.symm hec) hlt)))), add_sub_cancel]
  · push Not at h
    refine Or.inl ⟨?_, fun c hc => hK.gaugeSwitch_eq_one (h c hc)⟩
    rw [Finset.sum_eq_zero fun c hc => sub_eq_zero.2 (hK.gaugeSwitch_eq_one (h c hc)), add_zero]

/-- A switch is invertible, commutes with `i` and is smooth. -/
theorem gaugeSwitch_props (hc : c ∈ C) :
    (∀ x ∈ puncturedStrip C, IsUnit (gaugeSwitch C c K x) ∧
      Commute (gaugeSwitch C c K x) (mulI d)) ∧
      ContDiffOn ℝ ∞ (gaugeSwitch C c K) (puncturedStrip C) := by
  obtain ⟨hMt, hMs, -⟩ := hK.mainFamily_props hC
  obtain ⟨hCt, hCs, -⟩ := hK.cornerFamily_props hC ⟨c, hc⟩
  obtain ⟨hMu, hMc⟩ := edgeCorrection_props hMt hMs
  obtain ⟨hCu, hCc⟩ := edgeCorrection_props hCt hCs
  have hm₁ : MapsTo (fun x => (punctureCut hole c x, x)) (puncturedStrip C)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx =>
    ⟨holeCut_mem c x, hx.1.1, trivial⟩
  have hm₂ : MapsTo (fun x => (punctureCut hole c x, holoMap (cornerMap c) x)) (puncturedStrip C)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx =>
    ⟨holeCut_mem c x, (cornerMap_near hC hc hx).1, trivial⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hu₁, hi₁⟩ := hMu _ (hm₁ hx)
    obtain ⟨hu₂, hi₂⟩ := hCu _ (hm₂ hx)
    exact ⟨hu₁.ringInverse.mul hu₂,
      Commute.mul_left (IndexBridge.mul_ringInverse_of_intertwines hu₁ hi₁.eq).symm hi₂⟩
  · have hn : ContDiffOn ℝ ∞ (punctureCut hole c) (puncturedStrip C) :=
      (contDiff_punctureCut (contDiff_profile _ _) c).contDiffOn
    exact (IndexBridge.contDiffOn_ringInverse
      (hMc.comp (hn.prodMk contDiffOn_id) hm₁) fun x hx => (hMu _ (hm₁ hx)).1).clm_comp
        (hCc.comp (hn.prodMk (contDiffOn_cornerMap hc)) hm₂)

/-- Close to a puncture the gauge is that of its chart. -/
theorem framedGauge_near {x : ℝ × ℝ} (hc : c ∈ C) (hx : x ∈ puncturedStrip C)
    (h : cornerSize c (equivRealProdCLM.symm x) < 1 / 256) :
    framedGauge C K x = familyGauge (cornerFamily c K) (1, holoMap (cornerMap c) x) := by
  have hn : punctureCut hole c x = 1 := profile_of_le (by norm_num) (h.le.trans (by norm_num))
  obtain ⟨-, -, -, -, hdeep⟩ := cornerMap_near hC hc hx
  obtain ⟨hk, hp⟩ := hdeep (h.le.trans (by norm_num))
  obtain ⟨hu, -⟩ := (edgeCorrection_props (hK.mainFamily_props hC).1
    (hK.mainFamily_props hC).2.1).1 (1, x) ⟨right_mem_Icc.2 zero_le_one, hx.1.1, trivial⟩
  have hK1 : cornerFamily c K (1, holoMap (cornerMap c) x) = K (1, x) := by
    simp [cornerFamily, hk, hp]
  rcases hK.switches_eq hC (x := x) with ⟨e, he⟩ | ⟨e, he, hne, heq⟩
  · rw [framedGauge, e, mul_one, ← interiorMap_mul_edgeCorrection, hK1]
    have h1 := he c hc
    rw [gaugeSwitch, hn] at h1
    have h2 := congrArg (edgeCorrection (mainFamily C K) (1, x) * ·) h1
    simp only [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, mul_one] at h2
    rw [h2]
  · obtain rfl : e = c := by
      by_contra hec
      exact hne (holeCut_eq_zero (le_trans (by norm_num)
        (hC.le_cornerSize hc he (Ne.symm hec) (h.trans (by norm_num)))))
    rw [framedGauge, heq, gaugeSwitch, hn, mul_assoc,
      ← mul_assoc (edgeCorrection (mainFamily C K) (1, x)), Ring.mul_inverse_cancel _ hu, one_mul,
      ← interiorMap_mul_edgeCorrection, hK1]

omit hC in
/-- Away from the punctures the gauge is that of the strip chart. -/
theorem framedGauge_away {x : ℝ × ℝ}
    (h : ∀ c ∈ C, 1 / 64 ≤ cornerSize c (equivRealProdCLM.symm x)) :
    framedGauge C K x = familyGauge (mainFamily C K) (1, x) := by
  rw [framedGauge, Finset.sum_eq_zero fun c hc => sub_eq_zero.2
    (hK.gaugeSwitch_eq_one (holeCut_eq_zero (h c hc))), add_zero, mul_one,
    ← interiorMap_mul_edgeCorrection]
  congr 2
  rw [mainFamily, mainCut_core₀ fun c hc => le_trans (by norm_num) (h c hc), mul_one]

/-- **The gauge of a framed strip** is invertible, carries `i` to the structure, is smooth up to
the edges and fixes the real vectors there. -/
theorem framedGauge_props :
    (∀ x ∈ puncturedStrip C, IsUnit (framedGauge C K x) ∧
      framedGauge C K x * mulI d = K (1, x) * framedGauge C K x) ∧
      ContDiffOn ℝ ∞ (framedGauge C K) (puncturedStrip C) ∧
      ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v, (∀ k, (v k).im = 0) →
        framedGauge C K x v = v := by
  obtain ⟨hMt, hMs, -⟩ := hK.mainFamily_props hC
  obtain ⟨hMu, hMc⟩ := edgeCorrection_props hMt hMs
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun x hx => ?_, ?_, fun x hx he v hv => ?_⟩
  · obtain ⟨b, hb, -⟩ := hK.tamed 1 h1 x hx
    have hsq := hK.sq 1 h1 x hx
    have hiu := isUnit_interiorMap hsq hb
    have hii : interiorMap (K (1, x)) * mulI d = K (1, x) * interiorMap (K (1, x)) :=
      ContinuousLinearMap.ext fun v => interiorMap_I hsq v
    obtain ⟨hmu, hmi⟩ := hMu (1, x) ⟨h1, hx.1.1, trivial⟩
    have hD : IsUnit (1 + ∑ c ∈ C, (gaugeSwitch C c K x - 1)) ∧
        Commute (1 + ∑ c ∈ C, (gaugeSwitch C c K x - 1)) (mulI d) := by
      rcases hK.switches_eq hC (x := x) with ⟨e, -⟩ | ⟨c, hc, -, e⟩ <;> rw [e]
      exacts [⟨isUnit_one, Commute.one_left _⟩, (hK.gaugeSwitch_props hC hc).1 x hx]
    refine ⟨(hiu.mul hmu).mul hD.1, ?_⟩
    rw [framedGauge, mul_assoc _ _ (mulI d), hD.2.eq, ← mul_assoc _ (mulI d),
      mul_assoc _ _ (mulI d),
      hmi.eq, ← mul_assoc _ (mulI d), hii]
    simp only [mul_assoc]
  · have hint : ContDiff ℝ ∞ (interiorMap (d := d)) :=
      (contDiff_const.sub (contDiff_id.clm_comp contDiff_const)).const_smul (2⁻¹ : ℝ)
    exact ((hint.comp_contDiffOn (hK.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x hx => ⟨h1, hx⟩)).clm_comp
      (hMc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x hx => ⟨h1, hx.1.1, trivial⟩)).clm_comp
      (contDiffOn_const.add (ContDiffOn.sum fun c hc =>
        (hK.gaugeSwitch_props hC hc).2.sub contDiffOn_const))
  · by_cases hn : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm x) < 1 / 256
    · obtain ⟨c, hc, hlt⟩ := hn
      obtain ⟨hm, -, hedge, -, -⟩ := cornerMap_near hC hc hx
      obtain ⟨hCt, -, -⟩ := hK.cornerFamily_props hC ⟨c, hc⟩
      rw [hK.framedGauge_near hC hc hx hlt]
      set y := holoMap (cornerMap c) x
      obtain ⟨hz, ho⟩ := hCt.familyGauge_real h1 y.2 hv
      rcases hedge he with e | e <;> rw [show y = (y.1, y.2) from rfl, e]
      exacts [hz, ho]
    · push Not at hn
      have hD : ∀ c ∈ C, gaugeSwitch C c K x = 1 := fun c hc => by
        by_cases h0 : punctureCut hole c x = 0
        · exact hK.gaugeSwitch_eq_one h0
        obtain ⟨hm, hexp, hedge, -, hdeep⟩ := cornerMap_near hC hc hx
        obtain ⟨hk, hp⟩ := hdeep ((not_le.1 fun hge => h0 (holeCut_eq_zero hge)).le.trans
          (by norm_num))
        obtain ⟨hu, -⟩ := hMu (punctureCut hole c x, x) ⟨holeCut_mem c x, hx.1.1, trivial⟩
        rw [gaugeSwitch, edgeCorrection_edge (fun y => by simp [cornerFamily, hK.start]) _
          (hedge he), show cornerFamily c K (punctureCut hole c x, holoMap (cornerMap c) x) =
            mainFamily C K (punctureCut hole c x, x) by
              simp [cornerFamily, mainFamily, hk, hp, mainCut_core₀ hn],
          ← edgeCorrection_edge (fun y => by simp [mainFamily, hK.start]) _ he]
        exact Ring.inverse_mul_cancel _ hu
      rw [framedGauge, Finset.sum_eq_zero fun c hc => sub_eq_zero.2 (hD c hc), add_zero, mul_one,
        show interiorMap (K (1, x)) = interiorMap (mainFamily C K (1, x)) by
          simp [mainFamily, mainCut_core₀ hn], interiorMap_mul_edgeCorrection]
      obtain ⟨hz, ho⟩ := hMt.familyGauge_real h1 x.2 hv
      obtain ⟨s, t⟩ := x
      rcases he with rfl | rfl
      exacts [hz, ho]

omit hK hC in
/-- A field on the punctured strip that is a bounded field of a chart in each end is bounded with
its scaled derivative. -/
theorem exists_scaled_bound {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : ContDiffOn ℝ ∞ F (puncturedStrip C))
    {Fm : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Fc : C → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {M : ℝ}
    (hFm : ContDiffOn ℝ ∞ Fm (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hFc : ∀ c, ContDiffOn ℝ ∞ (Fc c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hMm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Fm q‖ ≤ M ∧
      ‖fderivWithin ℝ Fm (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ M)
    (hMc : ∀ c, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Fc c q‖ ≤ M ∧
      ‖fderivWithin ℝ (Fc c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ M)
    (haway : ∀ x ∈ puncturedStrip C,
      (∀ c ∈ C, 1 / 64 ≤ cornerSize c (equivRealProdCLM.symm x)) → F x = Fm (1, x))
    (hnear : ∀ (c : C), ∀ x ∈ puncturedStrip C,
      cornerSize c (equivRealProdCLM.symm x) < 1 / 256 →
        F x = Fc c (1, holoMap (cornerMap c) x)) :
    ∃ N, ∀ x ∈ openStrip, ‖F x‖ ≤ N ∧ scale C x * ‖fderiv ℝ F x‖ ≤ N := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  set A : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩
    {x | ∀ c ∈ C, 1 / 512 ≤ cornerSize c (equivRealProdCLM.symm x)} with hA
  have hAc : IsCompact A := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun c _ =>
      isClosed_le continuous_const (contDiff_cornerSize c).continuous
  have hAs : A ⊆ puncturedStrip C := fun x hx =>
    ⟨⟨hx.1.1, trivial⟩, fun c hc => ne_of_gt (lt_of_lt_of_le (by norm_num) (hx.2 c hc))⟩
  obtain ⟨N₁, hN₁⟩ := hAc.exists_bound_of_continuousOn (hF.continuousOn.mono hAs)
  obtain ⟨N₂, hN₂⟩ := hAc.exists_bound_of_continuousOn
    ((hF.continuousOn_fderivWithin (uniqueDiffOn_puncturedStrip C) (by simp)).mono hAs)
  refine ⟨max (max N₁ N₂) (2 * M), fun x hx => ?_⟩
  have hxi : x ∈ interior strip := interior_strip_eq_openStrip ▸ hx
  have hxp : x ∈ puncturedStrip C := interior_strip_subset hxi
  obtain ⟨hs0, hs1, -⟩ := scale_spec C x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMm (1, x) ⟨h1, hxp.1.1, trivial⟩).1
  have hderiv : ∀ (G : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) → ∀ y ∈ interior strip,
      ‖fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (1, y)‖ ≤ M →
      ∃ L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasFDerivAt (fun z : ℝ × ℝ => G (1, z)) L y ∧ ‖L‖ ≤ M := by
    intro G hG y hy hb
    have hy' := interior_subset hy
    have hd := ((hG.comp (f := fun z : ℝ × ℝ => (1, z.1, z.2))
      (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => ⟨h1, hz.1, trivial⟩).differentiableOn (by simp) y hy').hasFDerivWithinAt
    refine ⟨_, hd.hasFDerivAt (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset), ?_⟩
    change ‖fderivWithin ℝ (fun z : ℝ × ℝ => G (1, z.1, z.2)) (Icc (0 : ℝ) 1 ×ˢ univ) y‖ ≤ M
    rw [fderivWithin_slice hG h1 hy']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)).trans hb)
  by_cases hxA : x ∈ A
  · refine ⟨(hN₁ x hxA).trans (le_max_of_le_left (le_max_left _ _)), ?_⟩
    rw [← fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hxi)
      interior_strip_subset : puncturedStrip C ∈ 𝓝 x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans
      ((hN₂ x hxA).trans (le_max_of_le_left (le_max_right _ _)))
  by_cases hn : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm x) < 1 / 512
  · obtain ⟨c, hc, hlt⟩ := hn
    have hlt' : cornerSize c (equivRealProdCLM.symm x) < 1 / 256 := hlt.trans (by norm_num)
    have hy : holoMap (cornerMap c) x ∈ interior strip := mem_interior_strip_iff.2 (by
      simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact mapsTo_cornerMap (mem_interior_strip_iff.1 hxi))
    obtain ⟨hv, hd⟩ := hMc ⟨c, hc⟩ (1, holoMap (cornerMap c) x)
      ⟨h1, (interior_subset hy).1, trivial⟩
    refine ⟨?_, ?_⟩
    · rw [hnear ⟨c, hc⟩ x hxp hlt']
      exact hv.trans (le_max_of_le_right (by linarith))
    obtain ⟨L, hL, hLn⟩ := hderiv _ (hFc ⟨c, hc⟩) _ hy hd
    have hcomp := hL.comp x (hasFDerivAt_holoMap
      (hasDerivAt_cornerMap (c := c) (mem_interior_strip_iff.1 hxi)))
    have hev : F =ᶠ[𝓝 x] (fun z => Fc ⟨c, hc⟩ (1, z)) ∘ holoMap (cornerMap c) := by
      filter_upwards [isOpen_interior.mem_nhds hxi,
        (isOpen_lt (contDiff_cornerSize c).continuous continuous_const).mem_nhds hlt'] with z hz hz'
      exact hnear ⟨c, hc⟩ z (interior_strip_subset hz) hz'
    rw [(hcomp.congr_of_eventuallyEq hev).fderiv]
    calc scale C x * ‖L.comp (planeMul (cornerDeriv c (equivRealProdCLM.symm x)))‖
        ≤ scale C x * (M * (2 * ‖cornerDeriv c (equivRealProdCLM.symm x)‖)) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hLn (norm_planeMul_le _) (norm_nonneg _) hM0)) hs0.le
      _ = 2 * M * (scale C x * ‖cornerDeriv c (equivRealProdCLM.symm x)‖) := by ring
      _ ≤ 2 * M * 1 := mul_le_mul_of_nonneg_left (scale_mul_norm_cornerDeriv_le hc x)
          (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _
  push Not at hn
  have hbig : R < |x.2| := not_le.1 fun hle => hxA ⟨⟨hxp.1.1, abs_le.1 hle⟩, hn⟩
  have hfar : ∀ z : ℝ × ℝ, R < |z.2| →
      ∀ c ∈ C, 1 / 64 ≤ cornerSize c (equivRealProdCLM.symm z) := fun z hz c hc =>
    not_lt.1 fun h => hz.not_ge (abs_le_of_cornerSize_lt (hR c hc) (h.trans (by norm_num)))
  obtain ⟨hv, hd⟩ := hMm (1, x) ⟨h1, hxp.1.1, trivial⟩
  refine ⟨?_, ?_⟩
  · rw [haway x hxp (hfar x hbig)]
    exact hv.trans (le_max_of_le_right (by linarith))
  obtain ⟨L, hL, hLn⟩ := hderiv _ hFm x hxi hd
  have hev : F =ᶠ[𝓝 x] fun z => Fm (1, z) := by
    filter_upwards [isOpen_interior.mem_nhds hxi,
      (isOpen_lt continuous_const continuous_snd.abs).mem_nhds hbig] with z hz hz'
    exact haway z (interior_strip_subset hz) (hfar z hz')
  rw [(hL.congr_of_eventuallyEq hev).fderiv]
  calc scale C x * ‖L‖ ≤ 1 * M :=
      mul_le_mul hs1 hLn (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ ≤ max (max N₁ N₂) (2 * M) := le_max_of_le_right (by linarith)

/-- **The gauge and its inverse change frames of sections.** -/
theorem isScaledGauge_framedGauge :
    IsScaledGauge C (framedGauge C K) ∧
      IsScaledGauge C fun x => Ring.inverse (framedGauge C K x) := by
  obtain ⟨hGu, hGs, hGe⟩ := hK.framedGauge_props hC
  obtain ⟨hMt, hMs, Jp, Jm, hp, hm, hlim, hdlim⟩ := hK.mainFamily_props hC
  obtain ⟨⟨g, dg⟩, g', dg'⟩ :=
    hasEndLimits_gauge hMt hMs hp.tamed hp.smooth hm.tamed hm.smooth hlim hdlim
  obtain ⟨a₁, ha₁⟩ := g.exists_bound
  obtain ⟨a₂, ha₂⟩ := dg.exists_bound
  obtain ⟨a₃, ha₃⟩ := g'.exists_bound
  obtain ⟨a₄, ha₄⟩ := dg'.exists_bound
  have hcb : ∀ c : C, ∃ b, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (‖familyGauge (cornerFamily c K) q‖ ≤ b ∧
        ‖fderivWithin ℝ (familyGauge (cornerFamily c K))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ b) ∧
      ‖Ring.inverse (familyGauge (cornerFamily c K) q)‖ ≤ b ∧
      ‖fderivWithin ℝ (fun q => Ring.inverse (familyGauge (cornerFamily c K) q))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ b := fun c => by
    obtain ⟨hCt, hCs, Jl, hl, hlim', hdlim'⟩ := hK.cornerFamily_props hC c
    obtain ⟨⟨g, dg⟩, g', dg'⟩ :=
      hasEndLimits_gauge hCt hCs hK.isTamedFamily_mulI contDiffOn_const hl.tamed hl.smooth hlim'
        hdlim'
    obtain ⟨b₁, hb₁⟩ := g.exists_bound
    obtain ⟨b₂, hb₂⟩ := dg.exists_bound
    obtain ⟨b₃, hb₃⟩ := g'.exists_bound
    obtain ⟨b₄, hb₄⟩ := dg'.exists_bound
    exact ⟨max (max b₁ b₂) (max b₃ b₄), fun q hq =>
      ⟨⟨(hb₁ q hq).trans (le_max_of_le_left (le_max_left _ _)),
        (hb₂ q hq).trans (le_max_of_le_left (le_max_right _ _))⟩,
        (hb₃ q hq).trans (le_max_of_le_right (le_max_left _ _)),
        (hb₄ q hq).trans (le_max_of_le_right (le_max_right _ _))⟩⟩
  choose bc hbc using hcb
  set M := max (max (max a₁ a₂) (max a₃ a₄)) (∑ c : C, |bc c|) with hMdef
  have hle : ∀ c, bc c ≤ M := fun c => (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun c => |bc c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).trans (le_max_right _ _))
  refine ⟨⟨hGs, exists_scaled_bound hGs (M := M) (Fc := fun c => familyGauge (cornerFamily c K))
      (contDiffOn_familyGauge (n := ⊤) hMt hMs) ?_ ?_ ?_ ?_ ?_,
      fun x hx he v hv => by rw [hGe x hx he v hv]; exact hv⟩,
    ⟨IndexBridge.contDiffOn_ringInverse hGs fun x hx => (hGu x hx).1,
      exists_scaled_bound (IndexBridge.contDiffOn_ringInverse hGs fun x hx => (hGu x hx).1)
        (M := M) (Fc := fun c q => Ring.inverse (familyGauge (cornerFamily c K) q))
        (contDiffOn_inverse_familyGauge (n := ⊤) hMt hMs) ?_ ?_ ?_ ?_ ?_,
      fun x hx he v hv => ?_⟩⟩
  · exact fun c => contDiffOn_familyGauge (n := ⊤) (hK.cornerFamily_props hC c).1
      (hK.cornerFamily_props hC c).2.1
  · exact fun q hq => ⟨(ha₁ q hq).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))),
      (ha₂ q hq).trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))⟩
  · exact fun c q hq => ⟨(hbc c q hq).1.1.trans (hle c), (hbc c q hq).1.2.trans (hle c)⟩
  · exact fun x _ h => hK.framedGauge_away h
  · exact fun c x hx h => hK.framedGauge_near hC c.2 hx h
  · exact fun c => contDiffOn_inverse_familyGauge (n := ⊤) (hK.cornerFamily_props hC c).1
      (hK.cornerFamily_props hC c).2.1
  · exact fun q hq => ⟨(ha₃ q hq).trans (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))),
      (ha₄ q hq).trans (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))⟩
  · exact fun c q hq => ⟨(hbc c q hq).2.1.trans (hle c), (hbc c q hq).2.2.trans (hle c)⟩
  · exact fun x _ h => congrArg Ring.inverse (hK.framedGauge_away h)
  · exact fun c x hx h => congrArg Ring.inverse (hK.framedGauge_near hC c.2 hx h)
  · have h := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu x hx).1) v
    rw [mul_apply_eq_comp, hGe x hx he v hv] at h
    rw [show Ring.inverse (framedGauge C K x) v = v from h]
    exact hv

end IsFramedStrip

end FloerAnalysis.Punctured
