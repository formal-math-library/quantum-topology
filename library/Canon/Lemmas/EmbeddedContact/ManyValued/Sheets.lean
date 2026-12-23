/-
Where the number of values is constant, the values are smooth functions.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Asymptotics
import Canon.Lemmas.EmbeddedContact.ManyValued.Parts
import Canon.Lemmas.EmbeddedContact.ManyValued.PlaneDerivative
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.EmbeddedContact.Regularity.WeakSolution

/-!
# Smooth sheets

Where the number of values of a many-valued holomorphic function is constant, the values are smooth
functions that solve the equation. The graph is a union of smooth sheets.

## Main results

* `EmbeddedContact.IsManyValued.exists_sheets`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r ρ : ℝ} {D : Set ℂ} {W : Set (ℂ × ℂ)} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ}
  {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

namespace IsManyValued

/-- One sheet is a weak solution of an elliptic equation. -/
private theorem isWeakSolution_mean (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (hρ : ρ < r) (hN : 0 < N) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ ball 0 r, ∀ i, (x, y x i) ∈ W)
    {f : ℂ → ℂ} (hf : ∀ x ∈ ball 0 r, ∀ i, y x i = f x) :
    ∃ (O : Set ((ℝ × ℝ) × ℂ)) (A : (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ) (B : (ℝ × ℝ) × ℂ → ℂ),
      IsWeakSolution (equivRealProdCLM.symm ⁻¹' ball 0 ρ) O A B
        (fun x => (N : ℂ)⁻¹ * ∑ i, y (equivRealProdCLM.symm x) i)
        (fun x => (N : ℂ)⁻¹ * ∑ i, y' (equivRealProdCLM.symm x) i 1)
        (fun x => (N : ℂ)⁻¹ * ∑ i, y' (equivRealProdCLM.symm x) i I) := by
  set e := equivRealProdCLM
  set P : (ℝ × ℝ) × ℂ → ℂ × ℂ := fun q => (e.symm q.1, q.2)
  have hP : ContDiff ℝ ∞ P := (e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  set k : (ℝ × ℝ) × ℂ → ℂ := fun q => ((a (P q).1 (P q).2 1).re : ℂ) - I
  have hk0 : ∀ q, k q ≠ 0 := fun q h0 => by simpa [k] using congrArg Complex.im h0
  have hka : ContDiffOn ℝ ∞ (fun q => a (P q).1 (P q).2 1) (P ⁻¹' W) :=
    (ha.comp hP.contDiffOn (mapsTo_preimage P W)).clm_apply contDiffOn_const
  have hkc : ContDiffOn ℝ ∞ (fun q => c (P q).1 (P q).2 1) (P ⁻¹' W) :=
    (hc.comp hP.contDiffOn (mapsTo_preimage P W)).clm_apply contDiffOn_const
  have hk : ContDiffOn ℝ ∞ k (P ⁻¹' W) := (ofRealCLM.contDiff.comp_contDiffOn
    (reCLM.contDiff.comp_contDiffOn hka)).sub contDiffOn_const
  set l : (ℝ × ℝ) × ℂ → ℂ := fun q => ((a (P q).1 (P q).2 1).im : ℂ) * (k q)⁻¹
  have hl : ContDiffOn ℝ ∞ l (P ⁻¹' W) := (ofRealCLM.contDiff.comp_contDiffOn
    (imCLM.contDiff.comp_contDiffOn hka)).mul (hk.inv fun q _ => hk0 q)
  have hmean : ∀ x ∈ ball 0 r, ∀ i, (N : ℂ)⁻¹ * ∑ j, y x j = y x i := fun x hx i => by
    simp [hf x hx, hN.ne']
  have h1 := h.isWeakDeriv_mean hr hρ 1
  have h2 := h.isWeakDeriv_mean hr hρ I
  refine ⟨P ⁻¹' W, fun q => ContinuousLinearMap.mul ℝ ℂ (l q),
    fun q => c (P q).1 (P q).2 1 * (k q)⁻¹, isOpen_ball.preimage e.symm.continuous, hW.preimage hP.continuous,
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hl, hkc.mul (hk.inv fun q _ => hk0 q),
    fun q hq => ⟨(l q).re, (l q).im, ?_, fun v => ?_⟩, ?_, ?_, fun K hK _ => h1.memLp_symm hK,
    fun K hK _ => h2.memLp_symm hK, ?_, ?_, ?_⟩
  · have h3 := h.isFibred.pos (P q).1 (P q).2 1 one_ne_zero
    rw [map_one, one_mul] at h3
    simp only [l, k, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, inv_im]
    refine mul_pos h3 (div_pos (by simp) (normSq_pos.2 (hk0 q)))
  · simp only [ContinuousLinearMap.mul_apply']
    apply Complex.ext <;> simp [pow_two] <;> ring
  · exact (h1.continuousOn.mono ball_subset_closedBall).comp e.symm.continuous.continuousOn
      (mapsTo_preimage _ _)
  · intro x hx
    have h3 := hmean (e.symm x) (ball_subset_ball hρ.le hx)
    show (e.symm x, _) ∈ W
    rw [h3 ⟨0, hN⟩]
    exact hy _ (ball_subset_ball hρ.le hx) _
  · have h3 := h1.hasWeakPartial
    rwa [show equivRealProdCLM (1 : ℂ) = (1, 0) by simp] at h3
  · have h3 := h2.hasWeakPartial
    rwa [show equivRealProdCLM I = (0, 1) by simp] at h3
  · have hm : Measure.QuasiMeasurePreserving e.symm volume volume :=
      (volume_preserving_equiv_real_prod.symm _).quasiMeasurePreserving
    filter_upwards [ae_restrict_of_ae (hm.ae h.apply_eq),
      ae_restrict_mem (isOpen_ball.preimage e.symm.continuous).measurableSet] with x hx hxb
    have hxr : e.symm x ∈ ball (0 : ℂ) r := ball_subset_ball hρ.le hxb
    have h3 := fun i => hx hxr i 1
    set z := (N : ℂ)⁻¹ * ∑ i, y (e.symm x) i with hz
    have h4 : ∀ i, ((a (e.symm x) z 1).re - I) * y' (e.symm x) i 1 +
        (a (e.symm x) z 1).im * y' (e.symm x) i I = c (e.symm x) z 1 := fun i => by
      have h5 := h3 i
      rw [← hmean _ hxr i, ← hz, apply_eq_re_im] at h5
      linear_combination h5
    have h5 := congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h4 i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h5
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hN.ne')] at h5
    have h6 := inv_mul_cancel₀ (hk0 (x, z))
    have h7 : k (x, z) = (a (e.symm x) z 1).re - I := rfl
    simp only [ContinuousLinearMap.mul_apply', l]
    rw [eq_mul_inv_iff_mul_eq₀ (hk0 (x, z))]
    refine Eq.trans ?_ h5
    linear_combination ((a (e.symm x) z 1).im * ((N : ℂ)⁻¹ * ∑ i, y' (e.symm x) i I)) * h6 +
      ((N : ℂ)⁻¹ * ∑ i, y' (e.symm x) i 1) * h7

/-- The mean value is smooth where all values agree. -/
private theorem contDiffOn_mean (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (hρ : ρ < r) (hN : 0 < N) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ ball 0 r, ∀ i, (x, y x i) ∈ W)
    {f : ℂ → ℂ} (hf : ∀ x ∈ ball 0 r, ∀ i, y x i = f x) :
    ContDiffOn ℝ ∞ f (ball 0 ρ) ∧ (∀ᵐ x, x ∈ ball 0 ρ → ‖fderiv ℝ f x‖ ≤ g x) ∧
      ∀ x ∈ ball 0 ρ, ∀ v, fderiv ℝ f x (a x (f x) v) = I * fderiv ℝ f x v + c x (f x) v := by
  obtain ⟨O, A, B, hs⟩ := h.isWeakSolution_mean hr hρ hN hW ha hc hy hf
  set e := equivRealProdCLM
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball hρ.le
  have hmean : ∀ x ∈ ball 0 ρ, (N : ℂ)⁻¹ * ∑ j, y x j = f x := fun x hx => by
    simp [hf x (hsub hx), hN.ne']
  have h1 : ContDiffOn ℝ ∞ f (ball 0 ρ) :=
    (hs.contDiffOn.1.comp e.contDiff.contDiffOn fun x hx => by simpa using hx).congr fun x hx => by
      simp [← hmean x hx]
  have h2 : ∀ᵐ x, x ∈ ball 0 ρ → ∀ v, fderiv ℝ f x v = (N : ℂ)⁻¹ * ∑ i, y' x i v := by
    have hm : Measure.QuasiMeasurePreserving e volume volume :=
      volume_preserving_equiv_real_prod.quasiMeasurePreserving
    have h3 := hs.ae_eq_fderiv (hs.contDiffOn.1.of_le (by simp))
    rw [ae_restrict_iff' (isOpen_ball.preimage e.symm.continuous).measurableSet] at h3
    filter_upwards [hm.ae h3] with x hx hxb v
    obtain ⟨h4, h5⟩ := hx (by simpa using hxb)
    have h6 : ∀ v, fderiv ℝ (fun x => (N : ℂ)⁻¹ * ∑ i, y (e.symm x) i) (e x) (e v) =
        fderiv ℝ f x v := fun v => by
      have h7 : (fun x => (N : ℂ)⁻¹ * ∑ i, y (e.symm x) i) =ᶠ[𝓝 (e x)] fun w => f (e.symm w) := by
        filter_upwards [(isOpen_ball.preimage e.symm.continuous).mem_nhds
          (show e x ∈ e.symm ⁻¹' ball 0 ρ by simpa using hxb)] with w hw
        exact hmean _ hw
      have h8 : HasFDerivAt f (fderiv ℝ f x) (e.symm (e x)) := by
        simpa using ((h1.contDiffAt (isOpen_ball.mem_nhds hxb)).differentiableAt
          (by simp)).hasFDerivAt
      have h9 : HasFDerivAt (fun w => f (e.symm w)) _ (e x) := h8.comp (e x) e.symm.hasFDerivAt
      rw [h7.fderiv_eq, h9.fderiv]
      simp
    rw [show ((1, 0) : ℝ × ℝ) = e 1 by simp [e], h6, e.symm_apply_apply] at h4
    rw [show ((0, 1) : ℝ × ℝ) = e I by simp [e], h6, e.symm_apply_apply] at h5
    rw [apply_eq_re_im, ← h4, ← h5]
    simp only [fun i => apply_eq_re_im (y' x i) v, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨h1, ?_, ?_⟩
  · filter_upwards [h2, h.norm_le] with x hx hg hxb
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => ?_
    · exact (norm_nonneg _).trans (hg (hsub hxb) ⟨0, hN⟩)
    · rw [hx hxb, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hN)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        (y' x i).le_of_opNorm_le (hg (hsub hxb) i) v).trans_eq ?_)
      simp
  · have h3 := h1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    have hW' : ∀ x ∈ ball 0 ρ, (x, f x) ∈ W := fun x hx => hf x (hsub hx) ⟨0, hN⟩ ▸ hy x (hsub hx) _
    have hgr : ContinuousOn (fun x => (x, f x)) (ball 0 ρ) := continuousOn_id.prodMk h1.continuousOn
    suffices h4 : ∀ v, EqOn (fun x => fderiv ℝ f x (a x (f x) v))
        (fun x => I * fderiv ℝ f x v + c x (f x) v) (ball 0 ρ) from fun x hx v => h4 v hx
    refine fun v => Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (h3.clm_apply ((ha.continuousOn.comp hgr hW').clm_apply continuousOn_const))
      ((continuousOn_const.mul (h3.clm_apply continuousOn_const)).add
        ((hc.continuousOn.comp hgr hW').clm_apply continuousOn_const))
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_of_ae h.apply_eq,
      ae_restrict_mem measurableSet_ball] with x hx he hxb
    have h5 : ∀ i, y' x i (a x (f x) v) = I * y' x i v + c x (f x) v := fun i => by
      rw [← hf x (hsub hxb) i]
      exact he (hsub hxb) i v
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [hx hxb, h5, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, inv_mul_cancel_left₀ hN']
    ring

/-- A function all of whose values agree on a disc is smooth on a smaller disc. -/
private theorem contDiffOn_ball {x₁ : ℂ} (h : IsManyValued K (ball x₁ r) g a c y y') (hr : 0 < r)
    (hρ : ρ < r) (hN : 0 < N) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ ball x₁ r, ∀ i, (x, y x i) ∈ W)
    {f : ℂ → ℂ} (hf : ∀ x ∈ ball x₁ r, ∀ i, y x i = f x) :
    ContDiffOn ℝ ∞ f (ball x₁ ρ) ∧ (∀ᵐ x, x ∈ ball x₁ ρ → ‖fderiv ℝ f x‖ ≤ g x) ∧
      ∀ x ∈ ball x₁ ρ, ∀ v, fderiv ℝ f x (a x (f x) v) = I * fderiv ℝ f x v + c x (f x) v := by
  have hb : ∀ s, (x₁ + ·) ⁻¹' ball x₁ s = ball 0 s := fun s => by ext; simp
  have h₁ := h.comp_add measurableSet_ball x₁
  rw [hb] at h₁
  have hP : ContDiff ℝ ∞ fun p : ℂ × ℂ => (x₁ + p.1, p.2) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hx : ∀ {s x}, x ∈ ball (0 : ℂ) s ↔ x₁ + x ∈ ball x₁ s := by simp
  obtain ⟨h2, h3, h4⟩ := h₁.contDiffOn_mean hr hρ hN (hW.preimage hP.continuous)
    (ha.comp hP.contDiffOn (mapsTo_preimage _ _)) (hc.comp hP.contDiffOn (mapsTo_preimage _ _))
    (fun x hx' i => hy _ (hx.1 hx') i) (f := fun x => f (x₁ + x)) fun x hx' i => hf _ (hx.1 hx') i
  simp only [fderiv_comp_add_left] at h3 h4
  have hsub : ∀ {x}, x ∈ ball x₁ ρ → x - x₁ ∈ ball (0 : ℂ) ρ := fun hx' => hx.2 (by simpa using hx')
  refine ⟨(h2.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx' => hsub hx').congr
    fun x _ => by simp, ?_, fun x hx' => by simpa using h4 _ (hsub hx')⟩
  filter_upwards [(measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae h3]
    with x hx' hxb
  simpa using hx' (hsub hxb)

/-- Where the number of values is constant, they are functions. -/
private theorem exists_values (h : IsManyValued K D g a c y y') (hD : IsOpen D) {x₁ : ℂ}
    (hx : x₁ ∈ D) {n : ℕ} (hn : ∀ᶠ x in 𝓝 x₁, (range (y x)).ncard = n) :
    ∃ (s ε : ℝ) (z : Fin n → ℂ) (f : Fin n → ℂ → ℂ), 0 < s ∧ ball x₁ s ⊆ D ∧
      (∀ i j, i ≠ j → Disjoint (ball (z i) ε) (ball (z j) ε)) ∧ ∀ x ∈ ball x₁ s,
        Injective (fun j => f j x) ∧ range (y x) = range (fun j => f j x) ∧
          ∀ j, f j x ∈ ball (z j) ε := by
  obtain ⟨e⟩ : Nonempty (range (y x₁) ≃ Fin n) :=
    ⟨Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans hn.self_of_nhds)⟩
  set z : Fin n → ℂ := fun j => e.symm j
  have hz : Injective z := Subtype.val_injective.comp e.symm.injective
  obtain ⟨ε, hzε, hε⟩ : ∃ ε, (∀ i j, i ≠ j → ε + ε ≤ dist (z i) (z j)) ∧ 0 < ε := by
    refine Eventually.exists (f := 𝓝[>] 0) (.and (eventually_all.2 fun i =>
      eventually_all.2 fun j => ?_) self_mem_nhdsWithin)
    rcases eq_or_ne i j with rfl | hij
    · simp
    · filter_upwards [Ioc_mem_nhdsGT (half_pos (dist_pos.2 (hz.ne hij)))] with ε hε _
      linarith [hε.2]
  have h2 : ∀ᶠ x in 𝓝 x₁, ∀ j, ∃ w, w ∈ range (y x) ∩ ball (z j) ε := eventually_all.2 fun j => by
    have h3 : ContinuousAt (fun x => ∑ i, ((max 0 (ε - dist (y x i) (z j)) : ℝ) : ℂ)) x₁ :=
      (h.continuousOn (fun w => ((max 0 (ε - dist w (z j)) : ℝ) : ℂ)) (by fun_prop)).continuousAt
        (hD.mem_nhds hx)
    have h4 : 0 < (∑ i, ((max 0 (ε - dist (y x₁ i) (z j)) : ℝ) : ℂ)).re := by
      rw [← ofReal_sum, ofReal_re]
      obtain ⟨i, hi⟩ := (e.symm j).2
      exact Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨i, Finset.mem_univ i, by
        rw [show y x₁ i = z j from hi, dist_self, sub_zero]
        exact lt_max_of_lt_right hε⟩
    filter_upwards [(continuous_re.continuousAt.comp h3).eventually (lt_mem_nhds h4)] with x hx
    by_contra! h5
    refine hx.ne' ?_
    simp only [comp_apply]
    rw [Finset.sum_eq_zero fun i _ => ?_, zero_re]
    have h6 : ¬dist (y x i) (z j) < ε := fun hi => h5 (y x i) ⟨mem_range_self i, hi⟩
    rw [max_eq_left (by linarith), ofReal_zero]
  obtain ⟨s, hs, hsD⟩ := Metric.eventually_nhds_iff_ball.1
    ((hD.eventually_mem hx).and (hn.and h2))
  choose! f hf using fun x hx => (hsD x hx).2.2
  refine ⟨s, ε, z, fun j x => f x j, hs, fun x hx => (hsD x hx).1,
    fun i j hij => ball_disjoint_ball (hzε i j hij), fun x hx => ?_⟩
  have hinj : Injective (f x) := fun i j hij => by
    by_contra h
    exact disjoint_left.1 (ball_disjoint_ball (hzε i j h)) (hf x hx i).2 (hij ▸ (hf x hx j).2)
  refine ⟨hinj, (eq_of_subset_of_ncard_le (range_subset_iff.2 fun j => (hf x hx j).1) ?_
    (finite_range _)).symm, fun j => (hf x hx j).2⟩
  rw [(hsD x hx).2.1, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]

/-- **Smooth sheets**: where the number of values is constant, the values are smooth functions. -/
theorem exists_sheets (h : IsManyValued K D g a c y y') (hD : IsOpen D) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ W)
    {x₁ : ℂ} (hx : x₁ ∈ D) {n : ℕ} (hn : ∀ᶠ x in 𝓝 x₁, (range (y x)).ncard = n) :
    ∃ s > 0, ball x₁ s ⊆ D ∧ ∃ (f : Fin n → ℂ → ℂ) (k : Fin n → ℕ),
      (∀ j, ContDiffOn ℝ ∞ (f j) (ball x₁ s)) ∧
      (∀ j, ∀ᵐ x, x ∈ ball x₁ s → ‖fderiv ℝ (f j) x‖ ≤ g x) ∧ ∀ x ∈ ball x₁ s,
        Injective (fun j => f j x) ∧ range (y x) = range (fun j => f j x) ∧ ∀ j, 0 < k j ∧
          Nat.card {i // y x i = f j x} = k j ∧ ∀ v, fderiv ℝ (f j) x (a x (f j x) v) =
            I * fderiv ℝ (f j) x v + c x (f j x) v := by
  obtain ⟨s, ε, z, f, hs, hsD, hz, hf⟩ := h.exists_values hD hx hn
  have hpart : ∀ j, ∃ (N₁ : ℕ) (y₁ : ℂ → Fin N₁ → ℂ) (y₁' : ℂ → Fin N₁ → ℂ →L[ℝ] ℂ),
      IsManyValued K (ball x₁ s) g a c y₁ y₁' ∧ (∀ x ∈ ball x₁ s, ∀ i, y₁ x i = f j x) ∧
        ∀ x ∈ ball x₁ s, Nat.card {i // y x i = f j x} = N₁ := fun j => by
    have hmem : ∀ x ∈ ball x₁ s, ∀ i, ∃ l, y x i = f l x ∧ y x i ∈ ball (z l) ε := fun x hx i => by
      obtain ⟨l, hl⟩ := (hf x hx).2.1 ▸ mem_range_self i
      exact ⟨l, hl.symm, hl ▸ (hf x hx).2.2 l⟩
    obtain ⟨N₁, y₁, y₁', h1, h2⟩ := h.exists_part isOpen_ball hsD
      (convex_ball x₁ s).isPreconnected (isOpen_univ.prod (isOpen_ball (x := z j) (ε := ε)))
      (isOpen_univ.prod (isOpen_biUnion fun l (_ : l ∈ {l | l ≠ j}) =>
        isOpen_ball (x := z l) (ε := ε))) (disjoint_left.2 fun p hp hp' => by
          obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hp'.2
          exact disjoint_left.1 (hz l j hl) hpl hp.2) fun x hx i => by
        obtain ⟨l, -, hl⟩ := hmem x hx i
        rcases eq_or_ne l j with rfl | hlj
        · exact .inl ⟨mem_univ _, hl⟩
        · exact .inr ⟨mem_univ _, mem_biUnion hlj hl⟩
    have h3 : ∀ x ∈ ball x₁ s, ∀ i, y₁ x i = f j x := fun x hx i => by
      have h4 : Nat.card {i' // y₁ x i' = y₁ x i} ≠ 0 :=
        Nat.card_ne_zero.2 ⟨⟨i, rfl⟩, inferInstance⟩
      rw [h2 x hx] at h4
      obtain ⟨⟨i', h5, h6⟩⟩ := (Nat.card_ne_zero.1 h4).1
      obtain ⟨l, hl, hlz⟩ := hmem x hx i'
      rcases eq_or_ne l j with rfl | hlj
      · rw [← h5, hl]
      · exact (disjoint_left.1 (hz l j hlj) hlz (h5 ▸ h6.2)).elim
    refine ⟨N₁, y₁, y₁', h1, h3, fun x hx => ?_⟩
    have h4 := h2 x hx (f j x)
    simp only [h3 x hx, mem_prod, mem_univ, (hf x hx).2.2 j, and_true] at h4
    rw [← h4]
    simp
  choose k y₁ y₁' hk hky hkc using hpart
  have hfy : ∀ x ∈ ball x₁ s, ∀ j, ∃ i, y x i = f j x := fun x hx j =>
    (hf x hx).2.1.symm.subset (mem_range_self j)
  have hk0 : ∀ j, 0 < k j := fun j => by
    obtain ⟨i, hi⟩ := hfy x₁ (mem_ball_self hs) j
    rw [← hkc j x₁ (mem_ball_self hs)]
    exact Nat.card_pos_iff.2 ⟨⟨i, hi⟩, inferInstance⟩
  have key := fun j => (hk j).contDiffOn_ball hs (half_lt_self hs) (hk0 j) hW ha hc
    (fun x hx i => by
      obtain ⟨i', hi'⟩ := hfy x hx j
      rw [hky j x hx i, ← hi']
      exact hy x (hsD hx) i') (hky j)
  have hsub : ball x₁ (s / 2) ⊆ ball x₁ s := ball_subset_ball (half_lt_self hs).le
  exact ⟨s / 2, half_pos hs, hsub.trans hsD, f, k, fun j => (key j).1, fun j => (key j).2.1,
    fun x hx => ⟨(hf x (hsub hx)).1, (hf x (hsub hx)).2.1, fun j => ⟨hk0 j, hkc j x (hsub hx),
      (key j).2.2 x hx⟩⟩⟩

end IsManyValued

end EmbeddedContact
