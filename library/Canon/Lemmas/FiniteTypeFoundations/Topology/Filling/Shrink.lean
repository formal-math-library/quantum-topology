/-
Tubes of a tangle made thin over a compact set.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Thin tubes

Tubes of a tangle in the cube can be made so thin, away from their ends, that they miss a given
compact set off the top and the bottom of the cube which the tangle misses.

## Main results

* `FiniteTypeFoundations.AreTubesOf.exists_disjoint_tubeSet`.
-/

open Set Metric
open scoped ContDiff
open Real (smoothTransition)

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- A tube made thinner by a positive smooth factor is a tube along the same framed curve. -/
theorem IsTubeAlong.thin {γ v : ℝ → Space} {s : Set ℝ} {L : ℝ × ℂ → Space}
    (h : IsTubeAlong γ v s L) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ t, 0 < σ t) :
    IsTubeAlong γ v s fun p => L (p.1, σ p.1 • p.2) := by
  refine ⟨h.1.comp (contDiff_fst.prodMk ((hσ.comp contDiff_fst).smul contDiff_snd)),
    fun t ht => ⟨by simpa using (h.2 t ht).1, ?_⟩⟩
  obtain ⟨c, d, hc, hd⟩ := (h.2 t ht).2
  refine ⟨σ t * c, σ t * d, mul_pos (hpos t) hc, ?_⟩
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => σ p.1)
      ((fderiv ℝ σ t).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (t, 0) :=
    ((hσ.differentiable (by simp)) t).hasFDerivAt.comp (t, (0 : ℂ)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, σ p.1 • p.2)) _ (t, 0) :=
    hasFDerivAt_fst.prodMk (h1.smul hasFDerivAt_snd)
  have h3 : DifferentiableAt ℝ L (t, σ t • (0 : ℂ)) := (h.1.differentiable (by simp)) _
  have h4 := (h3.hasFDerivAt.comp (t, (0 : ℂ)) h2).fderiv
  rw [show (fun p : ℝ × ℂ => L (p.1, σ p.1 • p.2)) = L ∘ fun p => (p.1, σ p.1 • p.2) from rfl, h4,
    ContinuousLinearMap.comp_apply, smul_zero]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', add_apply,
    smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    smul_zero, add_zero]
  rw [show ((0 : ℝ), (σ t : ℝ) • (1 : ℂ)) = σ t • ((0 : ℝ), (1 : ℂ)) by simp, map_smul, hd,
    smul_add, smul_smul, smul_smul]

/-- A closed property which fails on the core fails on a thinner tube. -/
theorem exists_thin_of_core {L : ℝ × ℂ → Space} (hL : Continuous L) {C : Set Space}
    (hC : IsClosed C) (hcore : ∀ t ∈ Icc (0 : ℝ) 1, L (t, 0) ∉ C) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 2 * r → L (t, w) ∉ C := by
  have hA : IsCompact ((Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ L ⁻¹' C) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right (hC.preimage hL)
  set A := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ L ⁻¹' C with hAdef
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨1, ⟨one_pos, le_rfl⟩, fun t ht w hw hm => (eq_empty_iff_forall_notMem.1 h (t, w))
      ⟨⟨ht, mem_closedBall_zero_iff.2 (by simpa using hw)⟩, hm⟩⟩
  obtain ⟨⟨t₀, w₀⟩, hm, hmin⟩ := hA.exists_isMinOn h
    (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop)
  have h0 : w₀ ≠ 0 := fun e => hcore t₀ hm.1.1 (by simpa [e] using hm.2)
  have h2 : ‖w₀‖ ≤ 2 := mem_closedBall_zero_iff.1 hm.1.2
  have hp : 0 < ‖w₀‖ := norm_pos_iff.2 h0
  refine ⟨‖w₀‖ / 4, ⟨by positivity, by linarith⟩, fun t ht w hw hw' => ?_⟩
  have := (isMinOn_iff.1 hmin) (t, w) ⟨⟨ht, mem_closedBall_zero_iff.2 (by linarith)⟩, hw'⟩
  simp only at this
  linarith

/-- **Tubes can be made to miss a compact set** off the top and the bottom which their cores
miss. -/
theorem AreTubesOf.exists_disjoint_tubeSet (hT : AreTubesOf S K J) {C : Set Space}
    (hC : IsCompact C) (hsub : ∀ q ∈ C, |q 2| < 1)
    (hK : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, K a (t, 0) ∉ C) (hJ : ∀ j t, J j (t, 0) ∉ C) :
    ∃ K' J', AreTubesOf S K' J' ∧ Disjoint (tubeSet K' J') C := by
  choose r hr hrK using fun a => exists_thin_of_core (hT.1 a).1.continuous hC.isClosed (hK a)
  choose r' hr' hrJ using fun j => exists_thin_of_core (hT.2.1 j).1.continuous hC.isClosed
    fun t _ => hJ j t
  -- near the ends the tubes are outside
  have hend : ∀ a, ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → ∀ w, ‖w‖ ≤ 2 →
      K a (t, w) ∉ C := fun a => by
    have hA : IsCompact (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ K a ⁻¹' C)) :=
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
        (hC.isClosed.preimage (hT.1 a).1.continuous)).image continuous_fst
    have h01 : ∀ t ∈ ({0, 1} : Set ℝ),
        t ∉ Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ K a ⁻¹' C) := by
      rintro t ht ⟨⟨t', w⟩, ⟨⟨-, hw⟩, hm⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      obtain ⟨e0, e1⟩ := hT.2.2.1 a w hw
      have hz : ∀ b, |(endPoint a b w : Space) 2| = 1 := fun b => by
        rw [coe_endPoint a b hw]
        cases a.isTop <;> simp [faceHeight]
      rcases ht with rfl | rfl
      · exact (hsub _ hm).ne (e0 ▸ hz false)
      · exact (hsub _ hm).ne (e1 ▸ hz true)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl 0 (h01 0 (by simp))
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl 1 (h01 1 (by simp))
    refine ⟨min δ ε, lt_min hδ hε, fun t ht ht' w hw hm => ?_⟩
    have hmem : t ∈ Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ K a ⁻¹' C) :=
      ⟨(t, w), ⟨⟨ht, mem_closedBall_zero_iff.2 hw⟩, hm⟩, rfl⟩
    rcases ht' with h | h
    · refine hδ' ?_ hmem
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact h.trans_le (min_le_left _ _)
    · refine hε' ?_ hmem
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      linarith [min_le_right δ ε]
  choose δ hδ hδK using hend
  let σ : ArcIndex g f → ℝ → ℝ := fun a t =>
    1 - (1 - r a) * (smoothTransition (t / δ a) * smoothTransition ((1 - t) / δ a))
  have hσ : ∀ a, ContDiff ℝ ∞ (σ a) := fun a =>
    contDiff_const.sub (contDiff_const.mul
      ((smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))))
  have hσmem : ∀ a t, σ a t ∈ Ioc (0 : ℝ) 1 := fun a t => by
    have h0 := mul_nonneg (smoothTransition.nonneg (t / δ a))
      (smoothTransition.nonneg ((1 - t) / δ a))
    have h1 := mul_le_one₀ (smoothTransition.le_one (t / δ a))
      (smoothTransition.nonneg ((1 - t) / δ a)) (smoothTransition.le_one _)
    constructor <;> simp only [σ] <;>
      nlinarith [(hr a).1, (hr a).2]
  have hnorm : ∀ {c : ℝ} {w : ℂ}, c ∈ Ioc (0 : ℝ) 1 → ‖w‖ ≤ 2 → ‖c • w‖ ≤ 2 := fun hc hw => by
    rw [norm_smul, Real.norm_of_nonneg hc.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans hw
  refine ⟨fun a p => K a (p.1, σ a p.1 • p.2), fun j p => J j (p.1, r' j • p.2),
    ⟨fun a => (hT.1 a).thin (hσ a) fun t => (hσmem a t).1,
      fun j => (hT.2.1 j).thin contDiff_const fun _ => (hr' j).1,
      fun a w hw => ?_, fun a t ht w hw => hT.2.2.2.1 a t ht _ (hnorm (hσmem a t) hw),
      fun j t w hw => hT.2.2.2.2.1 j t _ (hnorm (hr' j) hw), ?_, ?_,
      fun a j t w t' w' ht hw hw' =>
        hT.2.2.2.2.2.2.2 a j t _ t' _ ht (hnorm (hσmem a t) hw) (hnorm (hr' j) hw')⟩, ?_⟩
  · have h0 : σ a 0 = 1 := by simp [σ]
    have h1 : σ a 1 = 1 := by simp [σ]
    simpa [h0, h1] using hT.2.2.1 a w hw
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨a', t', w'⟩ ⟨ht', hw'⟩ e
    obtain ⟨rfl, rfl, e'⟩ := by
      simpa [Prod.ext_iff] using hT.2.2.2.2.2.1 (x₁ := (a, t, σ a t • w))
        ⟨ht, hnorm (hσmem a t) hw⟩ (x₂ := (a', t', σ a' t' • w'))
        ⟨ht', hnorm (hσmem a' t') hw'⟩ e
    rw [smul_right_injective ℂ (hσmem a t).1.ne' e']
  · rintro ⟨j, t, w⟩ ⟨ht, hw⟩ ⟨j', t', w'⟩ ⟨ht', hw'⟩ e
    obtain ⟨rfl, rfl, e'⟩ := by
      simpa [Prod.ext_iff] using hT.2.2.2.2.2.2.1 (x₁ := (j, t, r' j • w))
        ⟨ht, hnorm (hr' j) hw⟩ (x₂ := (j', t', r' j' • w')) ⟨ht', hnorm (hr' j') hw'⟩ e
    rw [smul_right_injective ℂ (hr' j).1.ne' e']
  refine disjoint_left.2 fun q hq hqC => ?_
  rcases hq with hq | hq
  · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hq
    rw [mem_closedBall_zero_iff] at hw
    by_cases hmid : t < δ a ∨ 1 - δ a < t
    · exact hδK a t ht hmid _ (hnorm (hσmem a t) hw) hqC
    simp only [not_or, not_lt] at hmid
    refine hrK a t ht _ ?_ hqC
    have h1 : σ a t = r a := by
      have := hδ a
      simp [σ, smoothTransition.one_of_one_le ((one_le_div (hδ a)).2 hmid.1),
        smoothTransition.one_of_one_le ((one_le_div (hδ a)).2 (by linarith [hmid.2] :
          δ a ≤ 1 - t))]
    rw [h1, norm_smul, Real.norm_of_nonneg (hr a).1.le]
    nlinarith [(hr a).1, norm_nonneg w]
  · obtain ⟨j, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hq
    rw [mem_closedBall_zero_iff] at hw
    refine hrJ j t ht _ ?_ hqC
    rw [norm_smul, Real.norm_of_nonneg (hr' j).1.le]
    nlinarith [(hr' j).1, norm_nonneg w]

end FiniteTypeFoundations

end
