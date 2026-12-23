/-
The collar inequality for the solutions of the adjoint system at a simple pole.
-/
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate
import Canon.Lemmas.Analysis.DiracSystem.LocalSolution

/-!
# Annihilators of the range near a pole

A field that pairs to zero with the image of every test function in a collar solves the adjoint
system weakly, so it is smooth there.  The adjoint system has the same form with the opposite pole
and symbol, so with the opposite weight the collar inequality bounds the field near `t = 0` by
its values where a cut-off function varies.

## Main results

* `NahmPole.PoleData.exists_adjoint_collar_estimate`: the inequality for the annihilators.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

/-- **The collar inequality for annihilators.**  For `|lam| < m`, let `k` have finite weighted
norm of weight `-lam` and pair to zero with the images of the test functions of the system
perturbed by a zero order term `b` with transpose `bT`, small against `t⁻¹`.  Then a cut-off
multiple of `k` is bounded by `k` on the support of the derivative of the cut-off. -/
theorem exists_adjoint_collar_estimate (h : PoleData t e v A a G m)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (bas : Module.Basis (Option ι) ℝ E) (hbn : bas none = e) (hbs : ∀ i, bas (some i) = v i)
    {K : Set E} (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (O : Set E) (χ : E → ℝ) (k : E → F) (b bT : E → F →L[ℝ] F),
        IsOpen O → O ⊆ K → ContDiff ℝ ∞ χ → tsupport χ ⊆ O → (∀ x ∈ tsupport χ, t x ≤ δ) →
        ContDiffOn ℝ ∞ bT (O ∩ {x | 0 < t x}) →
        (∀ x ∈ O ∩ {x | 0 < t x}, ∀ p q, ⟪b x p, q⟫ = ⟪p, bT x q⟫) →
        (∀ x ∈ O ∩ {x | 0 < t x}, ‖b x‖ ≤ η * (t x)⁻¹) →
        AEStronglyMeasurable k (μ.restrict (O ∩ {x | 0 < t x})) →
        IntegrableOn (fun x => t x ^ (2 * lam - 1) * ‖k x‖ ^ 2) (O ∩ {x | 0 < t x}) μ →
        (∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ O ∩ {x | 0 < t x} →
          ∫ x, ⟪poleSystem t e v A a ψ x + b x (ψ x), k x⟫ ∂μ = 0) →
        (∫ x in O ∩ {x | 0 < t x}, t x ^ (2 * lam - 1) * ‖χ x • k x‖ ^ 2 ∂μ) ≤
          C * ∫ x in O ∩ {x | 0 < t x},
            t x ^ (2 * lam + 1) * (‖fderiv ℝ χ x‖ ^ 2 * ‖k x‖ ^ 2) ∂μ := by
  classical
  obtain ⟨δ₀, hδ₀, η, hη, C, hC, hest⟩ :=
    h.neg.exists_collar_estimate_of_integrableOn (μ := μ) hK hc hpos (lam := -lam) (by simpa)
  simp only [mul_neg, neg_mul, neg_neg] at hest
  set da : E → F →L[ℝ] F := fun x => ∑ i, fderiv ℝ (a i) x (v i)
  have hdas : ContDiff ℝ ∞ da := ContDiff.sum fun i _ =>
    ((ha i).fderiv_right le_rfl).clm_apply contDiff_const
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hdas.continuous.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x => ‖e‖ + ∑ i, ‖v i‖ * ‖a i x‖)
    (continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (ha i).continuous.norm)).continuousOn
  refine ⟨min δ₀ (η / 2 / (|D| + 1)), by positivity, η / 2, by positivity, C * M ^ 2,
    by positivity, fun O χ k b bT hO hOK hχ hχO hχδ hbT hadj hb hk hkN hweak => ?_⟩
  set S : Set E := {x | 0 < t x}
  set U := O ∩ S
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const t.continuous)
  set aO : Option ι → E → F →L[ℝ] F :=
    fun o => o.elim (fun _ => ContinuousLinearMap.id ℝ F) fun i x => -a i x
  set GO : Option ι → Option ι → E → ℝ := fun o o' =>
    match o, o' with
    | none, none => fun _ => 1
    | none, some _ => fun _ => 0
    | some _, none => fun _ => 0
    | some i, some j => G i j
  set b' : E → F →L[ℝ] F := fun x => (t x)⁻¹ • A + bT x
  have haO : ∀ o, ContDiff ℝ ∞ (aO o) := by
    rintro (_ | i)
    exacts [contDiff_const, (ha i).neg]
  have hGO : ∀ o o', ContDiffOn ℝ ∞ (GO o o') U := by
    rintro (_ | i) (_ | j)
    exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const, (hG i j).contDiffOn]
  have hsymO : ∀ o o', ∀ x ∈ U, ∀ p q : F,
      ⟪aO o x p, aO o' x q⟫ + ⟪aO o' x p, aO o x q⟫ = 2 * GO o o' x * ⟪p, q⟫ := by
    rintro (_ | i) (_ | j) x - p q
    · simp [aO, GO]; ring
    · simp [aO, GO, h.skew]
    · simp [aO, GO, h.skew]
    · have hc' := congrArg (fun z => ⟪p, z⟫) (h.clifford i j x q)
      simp only [inner_add_right, inner_smul_right] at hc'
      simp only [aO, GO, Option.elim_some, neg_apply, inner_neg_left, inner_neg_right, neg_neg,
        h.skew]
      linarith
  have hposO : ∀ x ∈ U, ∀ p : Option ι → F, p ≠ 0 →
      0 < ∑ o, ∑ o', GO o o' x * ⟪p o, p o'⟫ := by
    intro x hx p hp
    simp only [Fintype.sum_option, GO, zero_mul, zero_add, add_zero, one_mul,
      Finset.sum_const_zero, real_inner_self_eq_norm_sq]
    have h1 := hpos x (hOK hx.1) fun i => p (some i)
    by_cases hn : p none = 0
    · obtain ⟨i, hi⟩ : ∃ i, p (some i) ≠ 0 := by
        by_contra! h'
        exact hp (funext fun o => by cases o <;> simp [hn, h'])
      have h2 : 0 < ∑ i, ‖p (some i)‖ ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
      nlinarith [mul_pos hc h2]
    · have h2 : 0 < ‖p none‖ ^ 2 := by positivity
      nlinarith [mul_nonneg hc.le (Finset.sum_nonneg' (s := Finset.univ) fun i =>
        sq_nonneg ‖p (some i)‖)]
  have hinv : ContDiffOn ℝ ∞ (fun x => (t x)⁻¹) U :=
    t.contDiff.contDiffOn.inv fun x hx => hx.2.ne'
  have hb' : ContDiffOn ℝ ∞ b' U := (hinv.smul contDiffOn_const).add hbT
  have hkL : ∀ L ⊆ U, IsCompact L → MemLp k 2 (μ.restrict L) := by
    intro L hLU hL
    refine (memLp_two_iff_integrable_sq_norm (hk.mono_set hLU)).2 ?_
    have hcont : ContinuousOn (fun x => (t x ^ (2 * lam - 1))⁻¹) L :=
      ((t.continuous.continuousOn.rpow_const fun x hx => Or.inl (hLU hx).2.ne').inv₀
        fun x hx => (Real.rpow_pos_of_pos (hLU hx).2 _).ne')
    refine ((hkN.mono_set hLU).continuousOn_mul hcont hL).congr_fun (fun x hx => ?_)
      hL.measurableSet
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (hLU hx).2 _).ne' _
  have hint : ∀ {L : Set E} {q : E → F}, IsCompact L → L ⊆ U → ContinuousOn q U →
      (∀ x ∉ L, q x = 0) → Integrable (fun x => ⟪q x, k x⟫) μ := by
    intro L q hL hLU hq hq0
    have : IsFiniteMeasure (μ.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hq.mono hLU)
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := L) ?_ fun x hx => by
      simp [hq0 x hx]
    refine (((hkL L hLU hL).integrable one_le_two).norm.const_mul B).mono'
      (((hq.mono hLU).aestronglyMeasurable hL.measurableSet).inner (hk.mono_set hLU)) ?_
    refine (ae_restrict_iff' hL.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    calc ‖⟪q x, k x⟫‖ ≤ ‖q x‖ * ‖k x‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖k x‖ := by gcongr; exact hB x hx
  have hweakO : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ o, ∫ x, ⟪fderiv ℝ ψ x (bas o), aO o x (k x)⟫ ∂μ) + ∫ x, ⟪ψ x, b' x (k x)⟫ ∂μ = 0 :=
    fun ψ hψ hψs hψU => by
      have hq0 : ∀ w, ∀ x ∉ tsupport ψ, fderiv ℝ ψ x w = 0 := fun w x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx]
      have i1 : ∀ o, Integrable (fun x => ⟪fderiv ℝ ψ x (bas o), aO o x (k x)⟫) μ := by
        intro o
        have hc1 : Continuous fun x => fderiv ℝ ψ x (bas o) :=
          (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        rcases o with _ | i
        · exact hint hψs.isCompact hψU hc1.continuousOn (hq0 _)
        · refine (hint (q := fun x => a i x (fderiv ℝ ψ x (bas (some i)))) hψs.isCompact hψU
            ((ha i).continuous.clm_apply hc1).continuousOn fun x hx => by simp [hq0 _ x hx]).congr
            (Eventually.of_forall fun x => ?_)
          simp [aO, h.skew]
      have e2 : ∀ x, ⟪ψ x, b' x (k x)⟫ = ⟪(t x)⁻¹ • A (ψ x) + b x (ψ x), k x⟫ := by
        intro x
        by_cases hx : x ∈ U
        · simp [b', inner_add_right, inner_add_left, inner_smul_left, inner_smul_right,
            h.symm, hadj x hx]
        · simp [image_eq_zero_of_notMem_tsupport fun hs => hx (hψU hs)]
      have hzb : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
      have i2 : Integrable (fun x => ⟪ψ x, b' x (k x)⟫) μ := by
        refine (hint (q := fun x => (b' x).adjoint (ψ x)) hψs.isCompact hψU
          ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hb'.continuousOn).clm_apply
            hψ.continuous.continuousOn) fun x hx => by simp [hzb x hx]).congr
          (Eventually.of_forall fun x => ?_)
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [← hweak ψ hψ hψs hψU, ← integral_finsetSum _ fun o _ => i1 o,
        ← integral_add (integrable_finsetSum _ fun o _ => i1 o) i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [e2, Fintype.sum_option, poleSystem, aO, hbn, hbs, inner_add_left, sum_inner,
        Option.elim_none, Option.elim_some, ContinuousLinearMap.id_apply, neg_apply,
        inner_neg_right, h.skew]
      ring
  obtain ⟨u₀, hu₀, hu₀e⟩ := DiracSystem.exists_contDiffOn_ae_eq_of_compact (μ := μ) bas hU
    (fun o => (haO o).contDiffOn) hsymO hGO hposO hb' hkL hweakO
  have hue : ∀ᵐ x ∂μ, x ∈ U → u₀ x = k x := (ae_restrict_iff' hU.measurableSet).1 hu₀e
  have heq : ∀ x ∈ U, poleSystem t e v (-A) (fun i x => -a i x) u₀ x =
      (da x + bT x) (u₀ x) := by
    intro x hx
    have hE := DiracSystem.sum_fderiv_apply_eq_of_weak (μ := μ) bas hU
      (fun o => ((haO o).of_le (by simp)).contDiffOn) hb'.continuousOn (hu₀.of_le (by simp))
      (fun ψ hψ hψs hψU => ?_) hx
    · have hd : DifferentiableAt ℝ u₀ x :=
        (hu₀.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
      have hone : ∀ w, fderiv ℝ (fun y => (ContinuousLinearMap.id ℝ F) (u₀ y)) x w =
          fderiv ℝ u₀ x w := fun w => rfl
      have hai : ∀ i w, fderiv ℝ (fun y => (-a i y) (u₀ y)) x w =
          -(a i x (fderiv ℝ u₀ x w) + fderiv ℝ (a i) x w (u₀ x)) := fun i w => by
        rw [show (fun y => (-a i y) (u₀ y)) = -fun y => a i y (u₀ y) from rfl, fderiv_neg,
          fderiv_clm_apply ((ha i).differentiable (by simp) x) hd]
        simp
      simp only [Fintype.sum_option, aO, hbn, hbs, Option.elim_none, Option.elim_some, hone,
        hai] at hE
      simp only [b', add_apply, smul_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib] at hE
      simp only [poleSystem, da, add_apply, sum_apply, neg_apply, smul_neg,
        Finset.sum_neg_distrib]
      rw [eq_sub_of_add_eq hE]
      abel
    · have hint' : ∀ {p : E → F} {B : E → F →L[ℝ] F}, (∀ x ∉ tsupport ψ, p x = 0) →
          ∫ y, ⟪p y, B y (u₀ y)⟫ ∂μ = ∫ y, ⟪p y, B y (k y)⟫ ∂μ := fun {p B} hp =>
        integral_congr_ae (hue.mono fun y hy => by
          by_cases hs : y ∈ tsupport ψ
          · simp only [hy (hψU hs)]
          · simp [hp y hs])
      rw [hint' fun y hy => image_eq_zero_of_notMem_tsupport hy,
        Finset.sum_congr rfl fun o _ => hint' fun y hy => by
          simp [fderiv_of_notMem_tsupport ℝ hy]]
      exact hweakO ψ hψ hψs hψU
  set u₁ := U.indicator u₀
  set u : E → F := fun x => χ x • u₁ x with hu
  set f : E → F := fun x =>
    fderiv ℝ χ x e • u₁ x - ∑ i, fderiv ℝ χ x (v i) • a i x (u₁ x) with hf
  have hu₁ : ∀ x ∈ U, u₁ =ᶠ[𝓝 x] u₀ := fun x hx => by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact indicator_of_mem hy u₀
  have hout : ∀ x, 0 < t x → x ∉ U → x ∉ tsupport χ := fun x hx hxU hxs => hxU ⟨hχO hxs, hx⟩
  have hz : ∀ x, x ∉ tsupport χ → u =ᶠ[𝓝 x] (fun _ => 0) ∧ f =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    have hev := (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
    refine ⟨?_, ?_⟩ <;> filter_upwards [hev] with y (hy : y ∉ tsupport χ)
    · simp [hu, image_eq_zero_of_notMem_tsupport hy]
    · simp [hf, fderiv_of_notMem_tsupport ℝ hy]
  have hu2 : ∀ x, 0 < t x → ContDiffAt ℝ 2 u x := fun x hx => by
    by_cases hxU : x ∈ U
    · have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
      exact (hχ.of_le h2).contDiffAt.smul
        (((hu₀.of_le h2).contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq (hu₁ x hxU))
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x (hout x hx hxU)).1
  have hfc : ∀ x, 0 < t x → ContinuousAt f x := fun x hx => by
    by_cases hxU : x ∈ U
    · have h1 : ContinuousAt u₁ x :=
        ((hu₀.continuousOn.continuousAt (hU.mem_nhds hxU))).congr (hu₁ x hxU).symm
      have hd : ∀ w, Continuous fun y => fderiv ℝ χ y w := fun w =>
        (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((hd e).continuousAt.smul h1).sub (tendsto_finsetSum _ fun i _ =>
        (hd (v i)).continuousAt.smul ((ha i).continuous.continuousAt.clm_apply h1))
    · exact continuousAt_const.congr (hz x (hout x hx hxU)).2.symm
  have hPu : ∀ x ∈ U, poleSystem t e v (-A) (fun i x => -a i x) u x =
      f x + (da x + bT x) (u x) := fun x hx => by
    have hd : DifferentiableAt ℝ u₀ x :=
      (hu₀.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hfd : fderiv ℝ u x = χ x • fderiv ℝ u₀ x + (fderiv ℝ χ x).smulRight (u₀ x) := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun y => χ y • u₀ y)
        ((hu₁ x hx).mono fun y (hy : u₁ y = u₀ y) => by simp [hu, hy])]
      exact fderiv_fun_smul (hχ.differentiable (by simp) x) hd
    have he := congrArg (fun z => χ x • z) (heq x hx)
    simp only [poleSystem] at he ⊢
    rw [hfd]
    simp only [hu, hf, (hu₁ x hx).eq_of_nhds, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, map_add, map_smul, smul_add,
      Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_neg,
      smul_comm (χ x) (t x)⁻¹] at he ⊢
    rw [← he]
    abel
  have hsub : tsupport u ⊆ tsupport χ := tsupport_smul_subset_left χ u₁
  have hf0 : ∀ x ∉ tsupport u, f x = 0 := fun x hx => by
    by_cases hxU : x ∈ U
    · have h0 := hPu x hxU
      rw [poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx, map_zero, add_zero] at h0
      exact h0.symm
    · simp [hf, u₁, indicator_of_notMem hxU]
  have hfu : ∀ x, 0 < t x →
      ‖f x - poleSystem t e v (-A) (fun i x => -a i x) u x‖ ≤ η * (t x)⁻¹ * ‖u x‖ := fun x hx => by
    by_cases hs : x ∈ tsupport χ
    · have hxU : x ∈ U := ⟨hχO hs, hx⟩
      rw [hPu x hxU, sub_add_cancel_left, norm_neg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      have h1 : ‖bT x‖ ≤ ‖b x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => ?_
        have h2 : ‖bT x q‖ ^ 2 ≤ ‖b x‖ * ‖bT x q‖ * ‖q‖ := by
          rw [← real_inner_self_eq_norm_sq, ← hadj x hxU]
          exact (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        rcases (norm_nonneg (bT x q)).eq_or_lt with h0 | h0
        · rw [← h0]; positivity
        · nlinarith
      have h2 : |D| + 1 ≤ η / 2 * (t x)⁻¹ := by
        have := (le_div_iff₀ (by positivity)).1 ((hχδ x hs).trans (min_le_right _ _))
        rw [← div_eq_mul_inv, le_div_iff₀ hx]
        linarith
      calc ‖da x + bT x‖ ≤ ‖da x‖ + ‖bT x‖ := norm_add_le _ _
        _ ≤ η / 2 * (t x)⁻¹ + η / 2 * (t x)⁻¹ := add_le_add
          (by linarith [hD x (hOK hxU.1), le_abs_self D]) (h1.trans (hb x hxU))
        _ = η * (t x)⁻¹ := by ring
    · obtain ⟨h1, h2⟩ := hz x hs
      rw [h2.eq_of_nhds, poleSystem_eq_zero fun hx' => hs (hsub hx')]
      simp [h1.eq_of_nhds]
  obtain ⟨B, hB⟩ := (hK.of_isClosed_subset (isClosed_tsupport χ)
    (hχO.trans hOK)).exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (hK.of_isClosed_subset (isClosed_tsupport χ) (hχO.trans hOK))
    |>.exists_bound_of_continuousOn (f := fun x => |t x| * ‖fderiv ℝ χ x‖)
    ((t.continuous.abs.mul (hχ.continuous_fderiv (by simp)).norm)).continuousOn
  set g : E → ℝ := fun x => t x ^ (2 * lam - 1) * ‖k x‖ ^ 2
  set R : E → ℝ := fun x => t x ^ (2 * lam + 1) * (‖fderiv ℝ χ x‖ ^ 2 * ‖k x‖ ^ 2)
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  have hgn : ∀ x ∈ S, 0 ≤ g x := fun x hx =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (sq_nonneg _)
  have hpw : ∀ x ∈ S, t x ^ (2 * lam + 1) = t x ^ (2 * lam - 1) * t x ^ 2 := fun x hx => by
    rw [← Real.rpow_natCast (t x) 2, ← Real.rpow_add hx]
    norm_num
    ring_nf
  have hRU : ∀ x ∈ U, R x ≤ B₁ ^ 2 * g x := fun x hx => by
    have hg0 := hgn x hx.2
    by_cases hs : x ∈ tsupport χ
    · calc R x = (|t x| * ‖fderiv ℝ χ x‖) ^ 2 * g x := by
            simp only [R, g, hpw x hx.2, mul_pow, sq_abs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans (hB₁ x hs)) 2) hg0
    · simp only [R, fderiv_of_notMem_tsupport ℝ hs, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
      positivity
  have hwS : ∀ p : ℝ, ContinuousOn (fun x => t x ^ p) S := fun p =>
    t.continuous.continuousOn.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have iR : IntegrableOn R U μ := by
    refine (hkN.const_mul (B₁ ^ 2)).mono' ((((hwS _).mono inter_subset_right).aestronglyMeasurable
      hU.measurableSet).mul ((((hχ.continuous_fderiv (by simp)).norm.pow
        2).aestronglyMeasurable).mul (hk.norm.pow 2))) ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx.2) _) (by positivity))]
    exact hRU x hx
  have hue' : ∀ᵐ x ∂μ, x ∈ U → u x = χ x • k x ∧ ‖f x‖ ≤ M * (‖fderiv ℝ χ x‖ * ‖k x‖) := by
    filter_upwards [hue] with x hx hxU
    have hk1 : u₁ x = k x := by rw [(hu₁ x hxU).eq_of_nhds, hx hxU]
    refine ⟨by simp [hu, hk1], ?_⟩
    calc ‖f x‖ ≤ ‖fderiv ℝ χ x e • k x‖ + ‖∑ i, fderiv ℝ χ x (v i) • a i x (k x)‖ := by
          simp only [hf, hk1]; exact norm_sub_le _ _
      _ ≤ ‖fderiv ℝ χ x‖ * ‖e‖ * ‖k x‖ +
          ∑ i, ‖fderiv ℝ χ x‖ * ‖v i‖ * (‖a i x‖ * ‖k x‖) := by
          refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) <;>
            rw [norm_smul] <;> gcongr <;> apply ContinuousLinearMap.le_opNorm
      _ = (‖e‖ + ∑ i, ‖v i‖ * ‖a i x‖) * (‖fderiv ℝ χ x‖ * ‖k x‖) := by
          rw [add_mul, Finset.sum_mul]
          exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => by ring)
      _ ≤ _ := by gcongr; exact (le_abs_self _).trans (hM x (hOK hxU.1))
  have hext : ∀ {q : E → ℝ} {G' : E → ℝ}, ContinuousOn q S → (∀ x ∈ S, x ∉ U → q x = 0) →
      (∀ x ∈ S, 0 ≤ q x) → IntegrableOn G' U μ → (∀ᵐ x ∂μ, x ∈ U → q x ≤ G' x) →
      IntegrableOn q S μ ∧ ∫ x in S, q x ∂μ = ∫ x in U, q x ∂μ := by
    intro q G' hq hq0 hqn hG' hle
    refine ⟨((integrable_indicator_iff hU.measurableSet).2 hG').integrableOn.mono'
      (hq.aestronglyMeasurable hSo.measurableSet) ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSo.measurableSet inter_subset_right
        fun x hx => hq0 x hx.1 hx.2⟩
    rw [ae_restrict_iff' hSo.measurableSet]
    filter_upwards [hle] with x hx hxS
    rw [Real.norm_of_nonneg (hqn x hxS)]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]; exact hx hxU
    · rw [indicator_of_notMem hxU, hq0 x hxS hxU]
  have hoff : ∀ x ∈ S, x ∉ U → u x = 0 ∧ f x = 0 := fun x hx hxU =>
    ⟨(hz x (hout x hx hxU)).1.eq_of_nhds, (hz x (hout x hx hxU)).2.eq_of_nhds⟩
  obtain ⟨iN, eN⟩ := hext (q := fun x => t x ^ (2 * lam - 1) * ‖u x‖ ^ 2)
    (G' := fun x => B ^ 2 * g x)
    ((hwS _).mul ((continuousOn_of_forall_continuousAt fun x hx => (hu2 x hx).continuousAt).norm.pow 2))
    (fun x hx hxU => by simp [(hoff x hx hxU).1])
    (fun x hx => mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (sq_nonneg _))
    (hkN.const_mul _) (by
      filter_upwards [hue'] with x hx hxU
      have hg0 := hgn x hxU.2
      by_cases hs : x ∈ tsupport χ
      · rw [(hx hxU).1, norm_smul, mul_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x hs) 2) hg0
      · rw [(hx hxU).1, image_eq_zero_of_notMem_tsupport hs]
        simp only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        positivity)
  have hQle : ∀ᵐ x ∂μ, x ∈ U → t x ^ (2 * lam + 1) * ‖f x‖ ^ 2 ≤ M ^ 2 * R x := by
    filter_upwards [hue'] with x hx hxU
    calc t x ^ (2 * lam + 1) * ‖f x‖ ^ 2
        ≤ t x ^ (2 * lam + 1) * (M * (‖fderiv ℝ χ x‖ * ‖k x‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx hxU).2 2)
            (Real.rpow_nonneg (le_of_lt hxU.2) _)
      _ = _ := by simp only [R]; ring
  obtain ⟨iQ, eQ⟩ := hext (q := fun x => t x ^ (2 * lam + 1) * ‖f x‖ ^ 2)
    (G' := fun x => M ^ 2 * R x)
    ((hwS _).mul ((continuousOn_of_forall_continuousAt hfc).norm.pow 2))
    (fun x hx hxU => by simp [(hoff x hx hxU).2])
    (fun x hx => mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (sq_nonneg _))
    (iR.const_mul _) hQle
  obtain ⟨-, hmain⟩ := hest u f hu2 (hsub.trans (hχO.trans hOK))
    (fun x hx => (hχδ x (hsub hx)).trans (min_le_left _ _)) hfc hf0 hfu iN iQ
  calc ∫ x in U, t x ^ (2 * lam - 1) * ‖χ x • k x‖ ^ 2 ∂μ
      = ∫ x in S, t x ^ (2 * lam - 1) * ‖u x‖ ^ 2 ∂μ := by
        rw [eN]
        exact setIntegral_congr_ae hU.measurableSet
          (hue'.mono fun x hx hxU => by rw [(hx hxU).1])
    _ ≤ C * ∫ x in S, t x ^ (2 * lam + 1) * ‖f x‖ ^ 2 ∂μ := by
        refine le_trans (le_add_of_nonneg_right ?_) hmain
        exact setIntegral_nonneg hSo.measurableSet fun x hx =>
          mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (by positivity)
    _ ≤ C * (M ^ 2 * ∫ x in U, R x ∂μ) := by
        gcongr
        rw [eQ, ← integral_const_mul]
        exact setIntegral_mono_on_ae (iQ.mono_set inter_subset_right) (iR.const_mul _)
          hU.measurableSet hQle
    _ = _ := by ring

end PoleData

end NahmPole
