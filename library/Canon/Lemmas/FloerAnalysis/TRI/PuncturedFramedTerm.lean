/-
The term of order zero of a framed strip in its gauge.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedGauge

/-!
# The gauged term of a framed strip

In the gauge of a framed strip the operator `∂_s + K ∂_t + B` is `∂_s + i ∂_t + T`.  In the chart
of the strip and in the coordinate at a puncture `T` is, deep in each end, the gauged term of the
family of that chart, so it tends there to the gauged term of the static end.

## Main definitions

* `FloerAnalysis.Punctured.framedTerm`: the gauged term.
* `FloerAnalysis.Punctured.endTerm`: the gauged terms of a static end along the parameter.

## Main results

* `FloerAnalysis.Punctured.IsTurnedEnd.endTerm_props`: they join `i φ` to the limit through
  operators bounded below.
* `FloerAnalysis.Punctured.IsFramedStrip.mainTerm_framedTerm_limits`,
  `FloerAnalysis.Punctured.IsFramedStrip.cornerTerm_framedTerm_limits`: the limits in the charts.
-/

open Complex Set Filter HeegaardFloer
open scoped Real ContDiff Topology ENNReal ComplexConjugate

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge TR

variable {d : ℕ} {C : Finset ℝ} {c : ℝ}

/-- The term of order zero of a framed strip in its gauge. -/
def framedTerm (C : Finset ℝ) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Ring.inverse (framedGauge C K x)).comp
    (fderivWithin ℝ (framedGauge C K) (puncturedStrip C) x (1, 0) +
      (K (1, x)).comp (fderivWithin ℝ (framedGauge C K) (puncturedStrip C) x (0, 1)) +
      (B x).comp (framedGauge C K x))

/-- The gauged term of a static end with the term `i φ`, along the parameter and the abscissa. -/
def endTerm (Jl : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (φ : Fin d → ℝ) (τ s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  gaugeTerm (fun q => Jl (q.1, q.2.1)) (fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) (τ, s, 0)

/-- For the structure `i` the factor of a change of coordinate is multiplication by the
conjugate. -/
theorem cornerFactor_mulI (κ : ℂ) (v : Fin d → ℂ) :
    cornerFactor (mulI d) κ v = conj κ • v := by
  funext k
  apply Complex.ext <;> simp [cornerFactor_apply]; ring

/-- **The gauged terms of a turned end** are continuous, start at `i φ` and have operators
bounded below. -/
theorem IsTurnedEnd.endTerm_props {l : Filter ℝ} {φ : Fin d → ℝ}
    {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Jl : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTurnedEnd l φ F A Jl) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * π) :
    ContinuousOn (fun z : ℝ × ℝ => endTerm Jl φ z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, endTerm Jl φ 0 s = CR.diagTerm (fun k _ => φ k) (0, 0)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ M, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d)
        (fun _ => CR.realSubspace d) p,
      ‖ξ‖ ≤ M * ‖CR.crOperator (fun x => endTerm Jl φ τ x.1) ξ‖ := by
  have hG := contDiffOn_familyGauge (n := ⊤) h.tamed h.smooth
  have hz : MapsTo (fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) (Icc 0 1 ×ˢ Icc 0 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => ⟨hz.1, hz.2, trivial⟩
  have hzc : Continuous fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hd := hG.continuousOn_fderivWithin uniqueDiffOn_domain (by simp)
  refine ⟨?_, fun s hs => ?_, fun τ hτ => ?_⟩
  · exact ((contDiffOn_inverse_familyGauge (n := ⊤) h.tamed h.smooth).continuousOn.clm_comp
      (((hd.clm_apply continuousOn_const).add
        (h.smooth.continuousOn.clm_comp (hd.clm_apply continuousOn_const))).add
          (continuousOn_const.clm_comp hG.continuousOn))).comp hzc.continuousOn hz
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hsl := fderivWithin_slice hG h0 (x := (s, 0)) ⟨hs, trivial⟩
    have hone : EqOn (fun y : ℝ × ℝ => familyGauge (fun q => Jl (q.1, q.2.1)) (0, y.1, y.2))
        (fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) (Icc 0 1 ×ˢ univ) :=
      fun y hy => h.tamed.familyGauge_start hy.1 y.2
    rw [fderivWithin_congr hone (hone ⟨hs, trivial⟩), fderivWithin_fun_const] at hsl
    have hd0 : ∀ v : ℝ × ℝ, fderivWithin ℝ (familyGauge fun q => Jl (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (0, s, 0) (0, v) = 0 := fun v => by
      have := DFunLike.congr_fun hsl v
      simpa using this.symm
    refine ContinuousLinearMap.ext fun v => ?_
    simp [endTerm, gaugeTerm, h.tamed.familyGauge_start hs 0, hd0]
  · exact exists_norm_le_gaugeTerm_static (p := p) h.tamed h.smooth
      (C' := fun _ => CR.diagTerm (fun k _ => φ k) (0, 0)) continuousOn_const hτ
      (exists_norm_le_linOperator_end hp hp' hφ h.tamed h.smooth hτ (h.turned τ hτ))

/-- A limit at the parameter one is one at every parameter, for a map that ignores it. -/
theorem tendsto_slice_end {W : Type*} [NormedAddCommGroup W] {F : ℝ × ℝ × ℝ → W}
    {f : ℝ × ℝ → W} {g : ℝ × ℝ → W} {l : Filter ℝ} {U : Set ℝ} (hU : U ∈ l) {τ s : ℝ}
    (hF : Tendsto F (endFilter 1 s l) (𝓝 (g (1, s))))
    (h : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, f x = F (1, x)) :
    Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (endFilter τ s l) (𝓝 (g (1, s))) := by
  have h1 : Tendsto (fun q : ℝ × ℝ × ℝ => ((1 : ℝ), q.2)) (endFilter τ s l) (endFilter 1 s l) :=
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ =>
      right_mem_Icc.2 zero_le_one⟩).prodMk tendsto_snd
  exact (hF.comp h1).congr' ((eventually_end hU).mono fun q hq => (h q.2 ⟨hq.2.1, hq.2.2⟩).symm)

namespace IsFramedStrip

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
  (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C)

include hK hC

/-- The gauged term is continuous on the punctured strip. -/
theorem continuousOn_framedTerm : ContinuousOn (framedTerm C K B) (puncturedStrip C) := by
  obtain ⟨hGu, hGs, -⟩ := hK.framedGauge_props hC
  have hd := hGs.continuousOn_fderivWithin (uniqueDiffOn_puncturedStrip C) (by simp)
  have hK1 : ContinuousOn (fun x => K (1, x)) (puncturedStrip C) :=
    hK.contDiffOn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨right_mem_Icc.2 zero_le_one, hx⟩
  exact (IndexBridge.contDiffOn_ringInverse hGs fun x hx => (hGu x hx).1).continuousOn.clm_comp
    (((hd.clm_apply continuousOn_const).add (hK1.clm_comp (hd.clm_apply continuousOn_const))).add
      (hK.continuousOn_term.clm_comp hGs.continuousOn))

/-- Away from the punctures the gauged term is that of the strip chart. -/
theorem framedTerm_away {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C)
    (h : ∀ c ∈ C, 1 / 64 < cornerSize c (equivRealProdCLM.symm x)) :
    framedTerm C K B x =
      gaugeTerm (mainFamily C K) (fun q => mainTerm C B q.2) (1, x) := by
  obtain ⟨hMt, hMs, -⟩ := hK.mainFamily_props hC
  have hG := contDiffOn_familyGauge (n := ⊤) hMt hMs
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd := ((hG.comp (f := fun z : ℝ × ℝ => (1, z.1, z.2))
    (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z hz => ⟨h1, hz.1, trivial⟩).differentiableOn (by simp) x hx.1).hasFDerivWithinAt
  have hev : framedGauge C K =ᶠ[𝓝[puncturedStrip C] x]
      fun z => familyGauge (mainFamily C K) (1, z) := by
    have hev' : ∀ᶠ z in 𝓝 x, ∀ c ∈ C, 1 / 64 < cornerSize c (equivRealProdCLM.symm z) :=
      C.eventually_all.2 fun c hc =>
        (isOpen_lt continuous_const (contDiff_cornerSize c).continuous).mem_nhds (h c hc)
    filter_upwards [nhdsWithin_le_nhds hev'] with z hz
    exact hK.framedGauge_away fun c hc => (hz c hc).le
  have hx' := hK.framedGauge_away (x := x) fun c hc => (h c hc).le
  have hder : fderivWithin ℝ (framedGauge C K) (puncturedStrip C) x =
      (fderivWithin ℝ (familyGauge (mainFamily C K))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (1, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    rw [((hd.mono puncturedStrip_subset).congr_of_eventuallyEq hev hx').fderivWithin
      (uniqueDiffOn_puncturedStrip C x hx)]
    exact fderivWithin_slice hG h1 hx.1
  have hone : mainCut core₀ C x = 1 :=
    mainCut_core₀ fun c hc => le_trans (by norm_num) (h c hc).le
  have hB : mainTerm C B x = B x := ContinuousLinearMap.ext fun v => by simp [mainTerm, hone]
  simp [framedTerm, gaugeTerm, hx', hder, hB, mainFamily, hone]

/-- Deep at a puncture the gauged term, read in the coordinate there, is that of the corner
chart. -/
theorem framedTerm_near (c : C) (χ : Fin d → ℝ) {y : ℝ × ℝ} (hy : y.1 ∈ Icc (0 : ℝ) 1)
    (he : Real.exp (2 * π * y.2) < 1 / 256) :
    cornerPullTerm c (fun _ => mulI d) (framedTerm C K B) y =
      gaugeTerm (cornerFamily c K) (fun q => cornerTerm c K B χ q.2) (1, y) := by
  obtain ⟨hCt, hCs, -⟩ := hK.cornerFamily_props hC c
  obtain ⟨hGu, hGs, -⟩ := hK.framedGauge_props hC
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hneg : ∀ t : ℝ, Real.exp (2 * π * t) < 1 / 256 → t < 0 := fun t ht => by
    have h := ht.trans (by norm_num : (1 / 256 : ℝ) < 1)
    rw [Real.exp_lt_one_iff] at h
    nlinarith [Real.pi_pos]
  set T := holoMap (cornerInv (c : ℝ))
  set x := T y with hxdef
  set k : ℂ := (cornerDeriv c (equivRealProdCLM.symm x))⁻¹ with hk
  obtain ⟨-, -, -, -, -, hT⟩ := cornerInv_below (c : ℝ) hy (hneg _ he)
  have hxm : x ∈ puncturedStrip C := cornerInv_mem_puncturedStrip hC c.2 hy (he.trans (by norm_num))
  set O : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ {z | Real.exp (2 * π * z.2) < 1 / 256}
  have hOo : IsOpen {z : ℝ × ℝ | Real.exp (2 * π * z.2) < 1 / 256} :=
    isOpen_lt (by fun_prop) continuous_const
  have hpull : ∀ z ∈ O, framedGauge C K (T z) = familyGauge (cornerFamily c K) (1, z) := by
    intro z hz
    obtain ⟨-, hinv, hsz, -⟩ := cornerInv_below (c : ℝ) hz.1.1 (hneg _ hz.2)
    rw [hK.framedGauge_near hC c.2
      (cornerInv_mem_puncturedStrip hC c.2 hz.1.1 (lt_trans hz.2 (by norm_num)))
      (hsz.trans_lt hz.2), hinv]
  have hyO : y ∈ O := ⟨⟨hy, trivial⟩, he⟩
  have hG := contDiffOn_familyGauge (n := ⊤) hCt hCs
  have hd := ((hG.comp (f := fun z : ℝ × ℝ => (1, z.1, z.2))
    (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z hz => ⟨h1, hz.1, trivial⟩).differentiableOn (by simp) y hyO.1).hasFDerivWithinAt
  have hcomp := ((hGs.differentiableOn (by simp) x hxm).hasFDerivWithinAt).comp y
    hT.hasFDerivWithinAt (s := O) (fun z hz =>
      cornerInv_mem_puncturedStrip hC c.2 hz.1.1 (lt_trans hz.2 (by norm_num)))
  have hL : (fderivWithin ℝ (familyGauge (cornerFamily c K))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (1, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) =
      (fderivWithin ℝ (framedGauge C K) (puncturedStrip C) x).comp (planeMul k) := by
    rw [← fderivWithin_slice hG h1 hyO.1]
    exact (uniqueDiffOn_stripSet.inter hOo y hyO).eq
      ((hd.mono inter_subset_left).congr hpull (hpull y hyO)) hcomp
  have hdeep : Real.exp (2 * π * y.2) ≤ 5 / 64 := he.le.trans (by norm_num)
  have hterm : cornerTerm c K B χ y = cornerPullTerm c K B y := by
    rw [cornerTerm, (endCut_keep_eq y).1 hdeep, sub_self,
      foldHeight_props.2.2 y (hdeep.trans (by norm_num))]
    ext v : 1
    simp
  have hfam : cornerFamily c K (1, y) = K (1, x) := by
    rw [cornerFamily, (endCut_keep_eq y).1 hdeep, mul_one,
      (cornerPoint_mem hC c.2 hy).2.2.2 (hdeep.trans (by norm_num))]
  have hg : familyGauge (cornerFamily c K) (1, y) = framedGauge C K x := (hpull y hyO).symm
  have e1 : planeMul k (1, 0) = k.re • ((1 : ℝ), (0 : ℝ)) + k.im • ((0 : ℝ), (1 : ℝ)) := by simp
  have e2 : planeMul k (0, 1) = (-k.im) • ((1 : ℝ), (0 : ℝ)) + k.re • ((0 : ℝ), (1 : ℝ)) := by simp
  have hd1 := DFunLike.congr_fun hL ((1 : ℝ), (0 : ℝ))
  have hd2 := DFunLike.congr_fun hL ((0 : ℝ), (1 : ℝ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, e1, e2, map_add,
    map_smul] at hd1 hd2
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨hu, hi⟩ := hGu x hxm
  set g := Ring.inverse (framedGauge C K x) with hg'
  have hcomm : ∀ w, Complex.I • g w = g (K (1, x) w) := fun w =>
    DFunLike.congr_fun (IndexBridge.mul_ringInverse_of_intertwines hu hi) w
  have hsq := hK.sq 1 h1 x hxm
  simp only [cornerPullTerm, gaugeTerm, hterm, hfam, hg, hd1, hd2, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply]
  rw [show holoMap (cornerInv (c : ℝ)) y = x from rfl, ← hk]
  simp only [framedTerm, ← hg', cornerFactor_apply, ContinuousLinearMap.comp_apply,
    add_apply, mulI_apply]
  rw [hcomm]
  simp only [map_add, map_sub, map_smul, map_neg, hsq]
  module

/-- The limits of the gauged term in the chart of the strip. -/
theorem mainTerm_framedTerm_limits :
    ∃ Jp Jm, IsTurnedEnd atTop φp K B Jp ∧ IsTurnedEnd atBot φm K B Jm ∧
      HasEndLimits (fun q : ℝ × ℝ × ℝ => mainTerm C (framedTerm C K B) q.2)
        (fun a => endTerm Jp φp 1 a.2) (fun a => endTerm Jm φm 1 a.2) := by
  obtain ⟨hMt, hMs, Jp, Jm, hp, hm, hlim, hdlim⟩ := hK.mainFamily_props hC
  have hT := hasEndLimits_gaugeTerm hMt hMs hp.tamed hp.smooth hm.tamed hm.smooth hlim hdlim
    (hK.mainTerm_props hC)
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  have heq : ∀ U : Set ℝ, (∀ t ∈ U, R < |t|) → ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
      mainTerm C (framedTerm C K B) x =
        gaugeTerm (mainFamily C K) (fun q => mainTerm C B q.2) (1, x) := fun U hU x hx => by
    have hbig : ∀ c ∈ C, 1 / 64 < cornerSize c (equivRealProdCLM.symm x) := fun c hc =>
      lt_of_lt_of_le (by norm_num : (1 / 64 : ℝ) < 1 / 4)
        (not_lt.1 fun h => (hU _ hx.2).not_ge (abs_le_of_cornerSize_lt (hR c hc) h))
    have hxm : x ∈ puncturedStrip C :=
      ⟨⟨hx.1, trivial⟩, fun c hc => ne_of_gt (lt_trans (by norm_num) (hbig c hc))⟩
    rw [← hK.framedTerm_away hC hxm hbig, mainTerm,
      mainCut_core₀ fun c hc => le_trans (by norm_num) (hbig c hc).le]
    exact one_smul ℝ _
  refine ⟨Jp, Jm, hp, hm, ⟨(continuousOn_mainTerm hC (hK.continuousOn_framedTerm hC)).comp
    continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s hs => ?_, fun τ _ s hs => ?_⟩⟩
  · exact tendsto_slice_end (g := fun a => endTerm Jp φp a.1 a.2) (Ioi_mem_atTop R)
      (hT.top 1 (right_mem_Icc.2 zero_le_one) s hs)
      (heq _ fun t ht => lt_of_lt_of_le ht (le_abs_self t))
  · exact tendsto_slice_end (g := fun a => endTerm Jm φm a.1 a.2) (Iio_mem_atBot (-R))
      (hT.bot 1 (right_mem_Icc.2 zero_le_one) s hs)
      (heq _ fun t ht => lt_of_lt_of_le (lt_neg.1 ht) (neg_le_abs t))

/-- The limits of the gauged term in the chart at a puncture. -/
theorem cornerTerm_framedTerm_limits (c : C) (χ : Fin d → ℝ) :
    ∃ Jl, IsTurnedEnd atBot (ψ c) (cornerPull c K) (cornerPullTerm c K B) Jl ∧
      HasEndLimits
        (fun q : ℝ × ℝ × ℝ => cornerTerm c (fun _ => mulI d) (framedTerm C K B) χ q.2)
        (fun _ => CR.diagTerm (fun k _ => χ k) (0, 0)) (fun a => endTerm Jl (ψ c) 1 a.2) := by
  obtain ⟨hCt, hCs, Jl, hl, hlim, hdlim⟩ := hK.cornerFamily_props hC c
  have hT := hasEndLimits_gaugeTerm hCt hCs hK.isTamedFamily_mulI contDiffOn_const hl.tamed
    hl.smooth hlim hdlim (hK.cornerTerm_props hC c χ)
  obtain ⟨R, hR⟩ := exists_depth (ε := 1 / 512) (by norm_num)
  refine ⟨Jl, hl, ⟨(continuousOn_cornerTerm hC c.2 continuousOn_const
    (hK.continuousOn_framedTerm hC) χ).comp continuous_snd.continuousOn fun q hq => hq.2,
    fun τ _ s _ => ?_, fun τ _ s hs => ?_⟩⟩
  · refine tendsto_const_nhds.congr' ((eventually_end (Ioi_mem_atTop 0)).mono fun q hq => ?_)
    show _ = cornerTerm c (fun _ => mulI d) (framedTerm C K B) χ q.2
    rw [cornerTerm, (endCut_keep_eq q.2).2 (le_of_lt hq.2.2), sub_zero]
    ext v : 1
    simp
  · refine tendsto_slice_end (g := fun a => endTerm Jl (ψ c) a.1 a.2) (Iio_mem_atBot R)
      (hT.bot 1 (right_mem_Icc.2 zero_le_one) s hs) fun x hx => ?_
    have he := hR _ hx.2
    rw [← hK.framedTerm_near hC c χ hx.1 (he.trans_lt (by norm_num)), cornerTerm,
      (endCut_keep_eq x).1 (he.trans (by norm_num)), sub_self,
      foldHeight_props.2.2 x (he.trans (by norm_num))]
    ext v : 1
    simp

end IsFramedStrip

end FloerAnalysis.Punctured
