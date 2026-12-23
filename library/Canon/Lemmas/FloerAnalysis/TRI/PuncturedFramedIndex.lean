/-
The index of a framed strip.
-/
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EndsHomotopy
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedTerm
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIndex
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedLinearisation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedModelIndex

/-!
# The index of a framed strip

In the gauge of a framed strip the operator `∂_s + K ∂_t + B` of the punctured strip is the
Cauchy–Riemann operator with the gauged term.  Its charts have the indices of the turning angles at
the ends.  By excision against the two models, one of nonnegative index and one of index at most
`-d` for each puncture, the index is `∑ ⌊φ₊ / π⌋ - ∑ ⌊φ₋ / π⌋ - ∑_c ∑ ⌊ψ_c / π⌋ - d` times the
number of punctures.

## Main results

* `FloerAnalysis.Punctured.IsFramedStrip.isFredholm_index`: the index of a framed strip.
-/

open Complex Set Filter MeasureTheory HeegaardFloer
open scoped Real ContDiff Topology ENNReal ComplexConjugate
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge TR

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A path of constant terms `i φ` of a chart end has operators bounded below. -/
theorem constantPath_props (hp : 2 < p) (hp' : p ≠ ⊤) {φ : Fin d → ℝ}
    (hφ : ∀ k, ∀ n : ℤ, φ k ≠ n * π) :
    ContinuousOn (fun _ : ℝ × ℝ => CR.diagTerm (fun k _ => φ k) (0, 0))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (fun _ _ : ℝ => CR.diagTerm (fun k _ => φ k) (0, 0)) 0 s =
        CR.diagTerm (fun k _ => φ k) (0, 0)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ M, ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d)
        (fun _ => CR.realSubspace d) p, ‖ξ‖ ≤ M * ‖CR.crOperator
          (fun x => (fun _ _ : ℝ => CR.diagTerm (fun k _ => φ k) (0, 0)) τ x.1) ξ‖ :=
  ⟨continuousOn_const, fun _ _ => rfl, fun _ _ => CR.exists_norm_le_crOperator_const hp hp' φ hφ⟩

/-- **The index of a chart** whose term tends at both ends to the endpoints of paths of terms with
operators bounded below. -/
theorem isFredholm_index_stripOperator (hp : 2 < p) (hp' : p ≠ ⊤)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b : Fin d → ℝ}
    {P M : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : HasEndLimits (fun q : ℝ × ℝ × ℝ => S q.2) (fun z => P 1 z.2) (fun z => M 1 z.2))
    (ha : ∀ k, ∀ n : ℤ, a k ≠ n * π) (hb : ∀ k, ∀ n : ℤ, b k ≠ n * π)
    (hP : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, P 0 s = CR.diagTerm (fun k _ => b k) (0, 0)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ M', ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d)
        (fun _ => CR.realSubspace d) p, ‖ξ‖ ≤ M' * ‖CR.crOperator (fun x => P τ x.1) ξ‖)
    (hM : ContinuousOn (fun z : ℝ × ℝ => M z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, M 0 s = CR.diagTerm (fun k _ => a k) (0, 0)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ M', ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d)
        (fun _ => CR.realSubspace d) p, ‖ξ‖ ≤ M' * ‖CR.crOperator (fun x => M τ x.1) ξ‖) :
    IsFredholm (stripOperator (p := p) S) ∧
      (stripOperator (p := p) S).toLinearMap.index = ∑ k, ⌊b k / π⌋ - ∑ k, ⌊a k / π⌋ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨K, hK⟩ := h.exists_bound
  exact CR.isFredholm_index_eq_of_ends_homotopy hp hp'
    (h.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨h1, hx.1, hx.2⟩)
    ⟨K, fun x hx => hK (1, x) ⟨h1, hx.1, hx.2⟩⟩ hP.1 hM.1
    (fun ε hε => (h.uniform h1 hε).1) (fun ε hε => (h.uniform h1 hε).2) ha hb hP.2.1 hM.2.1
    hP.2.2 hM.2.2

/-- Multiples of the identity by imaginary numbers have the index zero in both kinds of chart of
the models. -/
theorem isFredholm_index_models (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C) {σ κ a : ℝ}
    (hκ : ∀ n : ℤ, κ ≠ n * π) (hσa : ∀ n : ℤ, σ * a ≠ n * π) :
    (IsFredholm (stripOperator (p := p) (modelMain d σ κ a C)) ∧
      (stripOperator (p := p) (modelMain d σ κ a C)).toLinearMap.index = 0) ∧
      IsFredholm (stripOperator (p := p) (modelCorner d σ κ a)) ∧
      (stripOperator (p := p) (modelCorner d σ κ a)).toLinearMap.index = 0 := by
  have hS := isChartCoeff_model (d := d) (σ := σ) (κ := κ) (a := a) hC
  obtain ⟨Rm, hRm⟩ := exists_modelMain_eq (d := d) hC σ κ a
  have key : ∀ {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : ℝ},
      ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ ε > 0, ∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
        ‖S x - CR.diagTerm (fun _ _ => φ) (0, 0)‖ ≤ ε) →
      (∀ n : ℤ, φ ≠ n * π) →
      IsFredholm (stripOperator (p := p) S) ∧
        (stripOperator (p := p) S).toLinearMap.index = 0 := by
    intro S φ hc hlim hφ
    have h := constantPath_props (d := d) hp hp' (φ := fun _ => φ) fun _ => hφ
    have hlimits : HasEndLimits (fun q : ℝ × ℝ × ℝ => S q.2)
        (fun _ => CR.diagTerm (fun _ _ => φ) (0, 0))
        (fun _ => CR.diagTerm (fun _ _ => φ) (0, 0)) := by
      refine ⟨hc.comp continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s _ => ?_,
        fun τ _ s _ => ?_⟩ <;> refine Metric.tendsto_nhds.2 fun ε hε => ?_ <;>
        obtain ⟨R, hR⟩ := hlim (ε / 2) (half_pos hε)
      · filter_upwards [eventually_end (Ici_mem_atTop R)] with q hq
        rw [dist_eq_norm]
        linarith [hR q.2 ⟨hq.2.1, trivial⟩ (le_trans hq.2.2 (le_abs_self _))]
      · filter_upwards [eventually_end (Iic_mem_atBot (-R))] with q hq
        rw [dist_eq_norm]
        linarith [hR q.2 ⟨hq.2.1, trivial⟩ (le_trans (le_neg.1 hq.2.2) (neg_le_abs _))]
    obtain ⟨hF, hi⟩ := isFredholm_index_stripOperator hp hp'
      (P := fun _ _ => CR.diagTerm (fun _ _ => φ) (0, 0))
      (M := fun _ _ => CR.diagTerm (fun _ _ => φ) (0, 0)) hlimits (fun _ => hφ) (fun _ => hφ) h h
    exact ⟨hF, hi.trans (sub_self _)⟩
  refine ⟨key hS.continuousOn_main (fun ε hε => ⟨Rm, fun x hx h => ?_⟩) hκ,
    key continuous_modelCorner.continuousOn (fun ε hε => ?_) hσa⟩
  · rw [hRm x hx h]
    simpa [CR.diagTerm] using hε.le
  · obtain ⟨R, hR⟩ := exists_modelCorner_sub_le (d := d) σ κ a hε
    exact ⟨R, fun x _ h => hR x h⟩

namespace IsFramedStrip

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
  (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C)

include hK hC

/-- **The scaled gauged term** and its terms in the charts. -/
theorem isChartCoeff_framedTerm (χ : Fin d → ℝ) :
    IsChartCoeff C (fun x => scale C x • framedTerm C K B x) (mainTerm C (framedTerm C K B))
      fun c => cornerTerm c (fun _ => mulI d) (framedTerm C K B) χ := by
  have hT := hK.continuousOn_framedTerm hC
  obtain ⟨Jp, Jm, -, -, hmain⟩ := hK.mainTerm_framedTerm_limits hC
  choose Jc hJc hcorner using fun c : C => hK.cornerTerm_framedTerm_limits hC c χ
  obtain ⟨M₀, hM₀⟩ := hmain.exists_bound
  choose M hM using fun c : C => (hcorner c).exists_bound
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpull : ∀ (c : C) {y : ℝ × ℝ}, Real.exp (2 * π * y.2) ≤ 5 / 64 → ∀ v,
      cornerTerm c (fun _ => mulI d) (framedTerm C K B) χ y v =
        conj (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) y)))⁻¹ •
          framedTerm C K B (holoMap (cornerInv c) y) v := by
    intro c y he v
    simp [cornerTerm, (endCut_keep_eq y).1 he, foldHeight_props.2.2 y (he.trans (by norm_num)),
      cornerPullTerm, cornerFactor_mulI]
  refine ⟨⟨?_, M₀ + ∑ c, |M c|, fun x hx => ?_⟩, continuousOn_mainTerm hC hT,
    ⟨M₀, fun x hx => hM₀ (1, x) ⟨h1, hx.1, hx.2⟩⟩,
    fun c => continuousOn_cornerTerm hC c.2 continuousOn_const hT χ,
    fun c => ⟨M c, fun x hx => hM c (1, x) ⟨h1, hx.1, hx.2⟩⟩, fun x _ hfar => ?_,
    fun c y hy he => ?_⟩
  · rw [interior_strip_eq_openStrip]
    exact continuousOn_scale.smul
      (hT.mono fun x hx => interior_strip_subset (interior_strip_eq_openStrip ▸ hx))
  · have hxs : x ∈ puncturedStrip C := interior_strip_subset hx
    obtain ⟨hs0, hs1, -⟩ := scale_spec C x
    have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (1, x) ⟨h1, hxs.1⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    by_cases hnear : ∃ c : C, cornerSize c (equivRealProdCLM.symm x) < 1 / 256
    · obtain ⟨c, hc⟩ := hnear
      obtain ⟨hy1, hye, -, hinv, -⟩ := cornerMap_near hC c.2 hxs
      set y := holoMap (cornerMap c) x
      have hne : cornerDeriv c (equivRealProdCLM.symm x) ≠ 0 := fun h => by
        have := deriv_cornerInv_holoMap_mul (c := c) hx
        rw [h, mul_zero] at this
        exact zero_ne_one this
      have hle : ‖framedTerm C K B x‖ ≤ ‖cornerDeriv c (equivRealProdCLM.symm x)‖ * M c := by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
          ((norm_nonneg _).trans (hM c (1, y) ⟨h1, hy1, trivial⟩))) fun v => ?_
        have hv := (cornerTerm c (fun _ => mulI d) (framedTerm C K B) χ y).le_of_opNorm_le
          (hM c (1, y) ⟨h1, hy1, trivial⟩) v
        rw [hpull c (by linarith) v, hinv, norm_smul, RCLike.norm_conj, norm_inv] at hv
        rw [mul_assoc, ← inv_mul_le_iff₀ (norm_pos_iff.2 hne)]
        exact hv
      calc scale C x * ‖framedTerm C K B x‖
          ≤ scale C x * (‖cornerDeriv c (equivRealProdCLM.symm x)‖ * M c) :=
            mul_le_mul_of_nonneg_left hle hs0.le
        _ ≤ |M c| := by
            rw [← mul_assoc]
            exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hs0.le (norm_nonneg _))).trans
              (mul_le_of_le_one_left (abs_nonneg _) (scale_mul_norm_cornerDeriv_le c.2 x))
        _ ≤ M₀ + ∑ c, |M c| := le_add_of_nonneg_of_le hM₀'
            (Finset.single_le_sum (f := fun c => |M c|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ c))
    · push Not at hnear
      have hx0 := hM₀ (1, x) ⟨h1, hxs.1⟩
      rw [mainTerm, mainCut_core₀ fun c hc => hnear ⟨c, hc⟩, one_smul] at hx0
      exact ((mul_le_of_le_one_left (norm_nonneg _) hs1).trans hx0).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => abs_nonneg _))
  · rw [mainTerm, mainCut_core₀ hfar, one_smul, smul_smul,
      mul_comm, (scale_spec C x).2.2, one_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    have hz := mem_interior_strip_iff.1 hy
    have hd : cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) y)) =
        (deriv (cornerInv c) (equivRealProdCLM.symm y))⁻¹ := by
      have h := deriv_cornerInv_mul (c := (c : ℝ)) hz
      rw [(hasDerivAt_cornerInv hz).deriv]
      rw [show equivRealProdCLM.symm (holoMap (cornerInv c) y) =
        cornerInv c (equivRealProdCLM.symm y) by rw [holoMap, ContinuousLinearEquiv.symm_apply_apply]]
      exact eq_inv_of_mul_eq_one_right h
    have hs : (unscale C (holoMap (cornerInv c) y) : ℂ) * scale C (holoMap (cornerInv c) y) = 1 := by
      rw [mul_comm]
      exact_mod_cast (scale_spec C _).2.2
    rw [hpull c he v, hd, inv_inv]
    simp only [smul_apply, ← Complex.coe_smul, smul_smul]
    rw [mul_assoc, hs, mul_one]

/-- **The index in the gauge.** -/
theorem isFredholm_index_framedTerm (hp : 2 < p) (hp' : p ≠ ⊤) (hφp : ∀ k, ∀ n : ℤ, φp k ≠ n * π)
    (hφm : ∀ k, ∀ n : ℤ, φm k ≠ n * π) (hψ : ∀ c k, ∀ n : ℤ, ψ c k ≠ n * π)
    (hS : IsPuncturedTerm fun x => scale C x • framedTerm C K B x) :
    IsFredholm (puncturedOperator (p := p) hS hC) ∧
      (puncturedOperator (p := p) hS hC).toLinearMap.index =
        ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ - ∑ c, ∑ k, ⌊ψ c k / π⌋ - (C.card * d : ℕ) := by
  have hq : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hp').2 hp
  obtain ⟨a, ha_def⟩ : ∃ a, a = π * (1 - 1 / p.toReal) := ⟨_, rfl⟩
  have hinv : 1 / p.toReal < 1 / 2 := one_div_lt_one_div_of_lt two_pos hq
  have hinv0 : 0 < 1 / p.toReal := by positivity
  have ha0 : 0 < a := by rw [ha_def]; nlinarith [Real.pi_pos]
  have haπ : a < π := by rw [ha_def]; nlinarith [Real.pi_pos]
  have hnot : ∀ {x : ℝ}, 0 < x → x < π → ∀ n : ℤ, x ≠ n * π := fun h0 h1 n h => by
    rw [h] at h0 h1
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (pos_iff_pos_of_mul_pos h0).2 Real.pi_pos
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (mul_lt_iff_lt_one_left Real.pi_pos).1 h1
    omega
  have hκ := hnot (x := π / 2) (by positivity) (by linarith [Real.pi_pos])
  have hfl : ⌊a / π⌋ = 0 ∧ ⌊-a / π⌋ = -1 := by
    have h0 : 0 < a / π := div_pos ha0 Real.pi_pos
    have h1 : a / π < 1 := (div_lt_one Real.pi_pos).2 haπ
    refine ⟨Int.floor_eq_zero_iff.2 ⟨h0.le, h1⟩, Int.floor_eq_iff.2 ?_⟩
    push_cast
    rw [neg_div]
    constructor <;> linarith
  obtain ⟨Jp, Jm, hJp, hJm, hmain⟩ := hK.mainTerm_framedTerm_limits hC
  obtain ⟨hF₀, hI₀⟩ := isFredholm_index_stripOperator hp hp' (P := endTerm Jp φp)
    (M := endTerm Jm φm) hmain hφm hφp (hJp.endTerm_props hp hp' hφp)
    (hJm.endTerm_props hp hp' hφm)
  -- the comparison with the model of value `σ a` at the punctures
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      IsFredholm (puncturedOperator (p := p) hS hC) ∧
      IsFredholm (puncturedOperator (p := p)
        (isPuncturedTerm_model (d := d) (σ := σ) (κ := π / 2) (a := a) hC) hC) ∧
      (puncturedOperator (p := p) hS hC).toLinearMap.index -
          (puncturedOperator (p := p)
            (isPuncturedTerm_model (d := d) (σ := σ) (κ := π / 2) (a := a) hC) hC).toLinearMap.index =
        (∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋) +
          ∑ c, ((d : ℤ) * ⌊σ * a / π⌋ - ∑ k, ⌊ψ c k / π⌋) := by
    intro σ hσ
    have hσa : ∀ n : ℤ, σ * a ≠ n * π := fun n h => by
      rcases hσ with rfl | rfl
      · exact hnot ha0 haπ n (by simpa using h)
      · exact hnot ha0 haπ (-n) (by push_cast; linarith)
    obtain ⟨⟨hm₀, hi₀⟩, hmc, hic⟩ := isFredholm_index_models (d := d) (p := p) hp hp' hC hκ hσa
    have hcorner : ∀ c : C, IsFredholm (stripOperator (p := p)
          (cornerTerm c (fun _ => mulI d) (framedTerm C K B) fun _ => σ * a)) ∧
        (stripOperator (p := p)
          (cornerTerm c (fun _ => mulI d) (framedTerm C K B) fun _ => σ * a)).toLinearMap.index =
          (d : ℤ) * ⌊σ * a / π⌋ - ∑ k, ⌊ψ c k / π⌋ := fun c => by
      obtain ⟨Jl, hJl, hlim⟩ := hK.cornerTerm_framedTerm_limits hC c fun _ => σ * a
      obtain ⟨hF, hI⟩ := isFredholm_index_stripOperator hp hp'
        (P := fun _ _ => CR.diagTerm (fun _ _ => σ * a) (0, 0)) (M := endTerm Jl (ψ c)) hlim
        (hψ c) (fun _ => hσa) (constantPath_props hp hp' fun _ => hσa)
        (hJl.endTerm_props hp hp' (hψ c))
      exact ⟨hF, by simpa using hI⟩
    obtain ⟨hF, hF', hdiff⟩ := isFredholm_index_puncturedOperator_sub hp hp' hC
      (isChartCoeff_model (d := d) (σ := σ) (κ := π / 2) (a := a) hC)
      (hK.isChartCoeff_framedTerm hC fun _ => σ * a) hm₀ (fun _ => hmc) hF₀
      (fun c => (hcorner c).1) fun c ε hε => by
        obtain ⟨R, hR⟩ := exists_modelCorner_sub_le (d := d) σ (π / 2) a hε
        refine ⟨max R 0, fun x _ hx => ?_⟩
        have h0 : (0 : ℝ) ≤ x.2 := (le_max_right R 0).trans hx
        have := hR x ((le_max_left R 0).trans (hx.trans (le_abs_self _)))
        have e : cornerTerm c (fun _ => mulI d) (framedTerm C K B) (fun _ => σ * a) x =
            CR.diagTerm (fun _ _ => σ * a) (0, 0) := by
          rw [cornerTerm, (endCut_keep_eq x).2 h0, sub_zero]
          ext v : 1
          simp
        rw [e, norm_sub_rev]
        simpa [CR.diagTerm] using this
    refine ⟨hF', hF, hdiff.trans ?_⟩
    simp [hI₀, hi₀, hic, (hcorner _).2]
  obtain ⟨hF, hFp, hp1⟩ := key 1 (Or.inl rfl)
  obtain ⟨-, hFm, hm1⟩ := key (-1) (Or.inr rfl)
  have hle := index_model_le (d := d) hp hp' hC hκ (a := a) (by
    rw [ha_def]; gcongr; linarith [show 2 / p.toReal = 2 * (1 / p.toReal) by ring]) hFp
  have hge := index_model_nonneg (d := d) hp hp' hC hκ ha0 hFm
  refine ⟨hF, ?_⟩
  simp [hfl.1, hfl.2, Finset.sum_sub_distrib] at hp1 hm1
  push_cast at hle
  simp only [Finset.univ_eq_attach, Nat.cast_mul] at hp1 hm1 ⊢
  linarith

/-- **The index of a framed strip.**  An operator that is `∂_s + K ∂_t + B` on sections of the
punctured strip is Fredholm, of the index of the turning angles less `d` for each puncture. -/
theorem isFredholm_index (hp : 2 < p) (hp' : p ≠ ⊤) (hφp : ∀ k, ∀ n : ℤ, φp k ≠ n * π)
    (hφm : ∀ k, ∀ n : ℤ, φm k ≠ n * π) (hψ : ∀ c k, ∀ n : ℤ, ψ c k ≠ n * π)
    {L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : ∀ ξ : PuncturedSections d hC p, L ξ =ᵐ[puncturedMeasure C] fun x =>
      ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
        K (1, x) ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
        scale C x • B x ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).1) :
    IsFredholm L ∧ L.toLinearMap.index =
      ∑ k, ⌊φp k / π⌋ - ∑ k, ⌊φm k / π⌋ - ∑ c, ∑ k, ⌊ψ c k / π⌋ - (C.card * d : ℕ) := by
  have hS := (hK.isChartCoeff_framedTerm hC fun _ => 0).term
  obtain ⟨hF, hI⟩ := hK.isFredholm_index_framedTerm hC hp hp' hφp hφm hψ hS
  obtain ⟨hGu, -, -⟩ := hK.framedGauge_props hC
  obtain ⟨hQ, hQ'⟩ := hK.isScaledGauge_framedGauge hC
  have hGinv : ∀ x ∈ puncturedStrip C, ∀ v,
      Ring.inverse (framedGauge C K x) (framedGauge C K x v) = v ∧
        framedGauge C K x (Ring.inverse (framedGauge C K x) v) = v := fun x hx v =>
    ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu x hx).1) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hGu x hx).1) v⟩
  obtain ⟨e, e', he, he'⟩ := exists_gaugeEquiv (p := p) (hC := hC) hQ hQ'
    fun x hx v => hGinv x (interior_strip_subset (interior_strip_eq_openStrip ▸ hx)) v
  have hcomm : (e' : _ →L[ℝ] _) ∘L puncturedOperator hS hC =
      L ∘L (e : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC p) := by
    refine ContinuousLinearMap.ext fun η => Lp.ext ?_
    filter_upwards [he' (puncturedOperator hS hC η), coeFn_puncturedOperator hS hC η,
      hL (e η), he η, ae_mem_interior C] with x h₁ h₂ h₃ h₄ hx
    have hxs : x ∈ puncturedStrip C := interior_strip_subset hx
    have hd : fderivWithin ℝ (framedGauge C K) (puncturedStrip C) x =
        fderiv ℝ (framedGauge C K) x :=
      fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hx) interior_strip_subset)
    refine h₁.trans (Eq.trans ?_ h₃.symm)
    rw [h₄]
    set η' := (η : Lp (TR.Jet d) p (puncturedMeasure C)) x
    rw [h₂]
    have hKG : ∀ v, framedGauge C K x (Complex.I • v) = K (1, x) (framedGauge C K x v) :=
      fun v => DFunLike.congr_fun (hGu x hxs).2 v
    simp only [gaugeField, CR.gaugeJet_apply, framedTerm, map_add, map_smul, smul_apply,
      ContinuousLinearMap.comp_apply, add_apply, hKG, (hGinv x hxs _).2, hd]
    module
  obtain ⟨hF', hI'⟩ := FloerAnalysis.isFredholm_equiv_comp hF e.symm e'
  rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc] at hF' hI'
  simp only [ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.comp_id] at hF' hI'
  exact ⟨hF', hI'.trans hI⟩

end IsFramedStrip

end FloerAnalysis.Punctured
