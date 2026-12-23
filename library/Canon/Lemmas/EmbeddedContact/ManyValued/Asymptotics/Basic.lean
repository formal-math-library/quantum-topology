/-
First lemmas: asymptotics where all values meet.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ManyValued.Basic
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakDerivative

/-!
# Asymptotics where all values meet: first lemmas
-/

open Complex MeasureTheory Metric Set Filter Topology
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r ρ : ℝ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {v : ℂ}

namespace IsManyValued

/-- The values are bounded on smaller discs. -/
theorem exists_norm_le (h : IsManyValued K (ball 0 r) g a c y y') (hρ : ρ < r) :
    ∃ B, ∀ x ∈ closedBall (0 : ℂ) ρ, ∀ i, ‖y x i‖ ≤ B := by
  have h1 : ContinuousOn (fun x => ∑ i, ((‖y x i‖ : ℝ) : ℂ)) (closedBall 0 ρ) :=
    (h.continuousOn (fun z => ((‖z‖ : ℝ) : ℂ)) (by fun_prop)).mono (closedBall_subset_ball hρ)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn h1
  refine ⟨B, fun x hx i => le_trans ?_ (hB x hx)⟩
  rw [← ofReal_sum, norm_real, Real.norm_of_nonneg (by positivity)]
  exact Finset.single_le_sum (f := fun i => ‖y x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- The bound of the derivatives is square integrable. -/
theorem memLp_bound (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) :
    MemLp g 2 (volume.restrict (ball 0 r)) := by
  rw [memLp_two_iff_integrable_sq h.measurable_bound.aestronglyMeasurable]
  refine ⟨(h.measurable_bound.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
  obtain ⟨δ, -, hδ⟩ := h.exists_integral_le
  have := hδ 0 r hr
  rw [inter_self] at this
  exact this.trans_lt ENNReal.ofReal_lt_top

/-- Sums of power sums and derivatives are square integrable. -/
theorem memLp_sum (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (hρ : ρ < r) (v : ℂ)
    (k : ℕ) : MemLp (fun x => ∑ i, k * y x i ^ (k - 1) * y' x i v) 2
      (volume.restrict (ball 0 ρ)) := by
  obtain ⟨B, hB⟩ := h.exists_norm_le hρ
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball hρ.le
  refine ((h.memLp_bound hr).mono_measure (Measure.restrict_mono hsub le_rfl)).of_le_mul
    (c := ∑ _i : Fin N, k * |B| ^ (k - 1) * ‖v‖) ((h.measurable (fun z L => k * z ^ (k - 1) * L v)
      (by fun_prop)).mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h.norm_le] with x hx hg
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := hg (hsub hx) i
  have h2 := (hB x (ball_subset_closedBall hx) i).trans (le_abs_self B)
  rw [norm_mul, norm_mul, norm_pow, norm_natCast, mul_assoc _ ‖v‖]
  gcongr
  refine ((y' x i).le_opNorm v).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (norm_nonneg _)

/-- Power sums of the values. -/
theorem isWeakDeriv_sum_pow (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (hρ : ρ < r)
    (v : ℂ) (k : ℕ) : IsWeakDeriv ρ v (fun x => ∑ i, y x i ^ k)
      fun x => ∑ i, k * y x i ^ (k - 1) * y' x i v where
  continuousOn := (h.continuousOn (fun z => z ^ k) (by fun_prop)).mono (closedBall_subset_ball hρ)
  memLp := h.memLp_sum hr hρ v k
  integral_eq φ hφ hc hs := by
    obtain ⟨B, hB⟩ := h.exists_norm_le hρ
    set θ : ContDiffBump (0 : ℂ) := ⟨|B| + 1, |B| + 2, by positivity, by linarith⟩
    set f : ℂ × ℂ → ℂ := fun p => φ p.1 * (θ p.2 * p.2 ^ k)
    have hf : ContDiff ℝ ∞ f := (hφ.comp contDiff_fst).mul
      ((ofRealCLM.contDiff.comp (θ.contDiff.comp contDiff_snd)).mul (contDiff_snd.pow k))
    have hfc : HasCompactSupport f := by
      refine HasCompactSupport.intro (hc.isCompact.prod (isCompact_closedBall (0 : ℂ) (|B| + 2)))
        fun p hp => ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp [f, image_eq_zero_of_notMem_tsupport hp]
      · rw [← show θ.rOut = |B| + 2 from rfl, ← θ.tsupport_eq] at hp
        simp [f, image_eq_zero_of_notMem_tsupport hp]
    have hfs : tsupport f ⊆ tsupport φ ×ˢ univ :=
      closure_minimal (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp), trivial⟩)
        ((isClosed_tsupport φ).prod isClosed_univ)
    have hsr : tsupport φ ⊆ ball 0 r := hs.trans (ball_subset_ball hρ.le)
    have h0 := h.integral_eq_zero f hf hfc (hfs.trans (prod_mono hsr subset_rfl)) v
    have hd : ∀ x i, fderiv ℝ f (x, y x i) (v, y' x i v) =
        y x i ^ k * fderiv ℝ φ x v + k * y x i ^ (k - 1) * y' x i v * φ x := fun x i => by
      by_cases hx : x ∈ tsupport φ
      · have h1 : f =ᶠ[𝓝 (x, y x i)] fun p => φ p.1 * p.2 ^ k := by
          have h2 : y x i ∈ ball (0 : ℂ) (|B| + 1) := by
            rw [mem_ball_zero_iff]
            linarith [hB x (ball_subset_closedBall (hs hx)) i, le_abs_self B]
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds h2)] with p hp
          simp only [f]
          rw [θ.one_of_mem_closedBall (ball_subset_closedBall hp), ofReal_one, one_mul]
        have h3 : HasFDerivAt (fun p : ℂ × ℂ => φ p.1 * p.2 ^ k) _ (x, y x i) :=
          ((hφ.differentiable (by simp) x).hasFDerivAt.comp (x, y x i) hasFDerivAt_fst).mul
            (hasFDerivAt_snd.pow k)
        rw [h1.fderiv_eq, h3.fderiv]
        simp
        ring
      · rw [fderiv_of_notMem_tsupport ℝ fun hm => hx (hfs hm).1, fderiv_of_notMem_tsupport ℝ hx,
          image_eq_zero_of_notMem_tsupport hx]
        simp
    simp only [hd, Finset.sum_add_distrib, ← Finset.sum_mul] at h0
    have hφ' := (DiracSystem.contDiff_fderiv_apply hφ v).continuous
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, integral_add] at h0
    · exact eq_neg_of_add_eq_zero_left h0
    · exact integrable_mul_of_tsupport_subset isOpen_ball ((h.continuousOn (fun z => z ^ k)
        (by fun_prop)).mono (ball_subset_ball hρ.le)) hφ' (hc.fderiv_apply ℝ v)
        ((tsupport_fderiv_apply_subset_tsupport φ v).trans hs)
    · exact IsWeakDeriv.integrable_mul (h.memLp_sum hr hρ v k) hφ.continuous hc hs
    · have h1 : x ∉ tsupport φ := fun h => hx (hsr h)
      rw [fderiv_of_notMem_tsupport ℝ h1, image_eq_zero_of_notMem_tsupport h1]
      simp

end IsManyValued

end EmbeddedContact
