/-
Elliptic regularity for functionals on fields.
-/
import Canon.Lemmas.Analysis.EllipticTorus.WeakInterior
import Canon.Lemmas.Analysis.SmoothDualOrder
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.SlotSum

/-!
# Regularity of functionals

A functional whose image under the sum over the places of a generalised Laplacian is a smooth
array on an open set is a smooth array there.  In coordinates on the power the functional is a
weak solution of finite order of an elliptic system, so interior regularity makes it smooth near
every point; the smooth arrays so found agree where both are defined.

## Main results

* `BVTheory.IsGeneralisedLaplacian.exists_contMDiffOn_of_sum_applyAt`: the regularity.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Filter Set EllipticTorus DifferentialOperator

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The pairing of an array continuous on an open set with an array supported there is
continuous. -/
theorem continuous_kernel_pairing {O : Set (Fin k → M)} (hO : IsOpen O) {g : Kernel E k}
    (hg : ContinuousOn g O) {t : Kernel E k} (ht : Continuous t) (htO : tsupport t ⊆ O) :
    Continuous fun x => ∑ α, g x α * t x α := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact (continuousOn_finsetSum _ fun α _ =>
      ((continuous_apply α).comp_continuousOn hg).mul
        ((continuous_apply α).comp ht).continuousOn).continuousAt (hO.mem_nhds hx)
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (htO h)] with y hy
    simp [hy]

/-- The pairing with an array supported in a set vanishes off it. -/
theorem kernel_pairing_eq_zero {O : Set (Fin k → M)} (g : Kernel E k) {t : Kernel E k}
    (htO : tsupport t ⊆ O) {x : Fin k → M} (hx : x ∉ O) : ∑ α, g x α * t x α = 0 := by
  simp [image_eq_zero_of_notMem_tsupport fun h => hx (htO h)]

/-- A functional is additive over finite sums of test arrays. -/
theorem IsDistribution.map_sum_testKernel {F : Functional E k} (hF : IsDistribution F)
    {ι : Type*} (s : Finset ι) {f : ι → Kernel E k} (hf : ∀ i ∈ s, IsTestKernel (f i)) :
    IsTestKernel (∑ i ∈ s, f i) ∧ F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨isSmoothKernel_zero, HasCompactSupport.zero⟩, by simpa using hF.map_zero⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨⟨ha'.1.add h1.1, ha'.2.add h1.2⟩,
      by rw [hF.map_add _ _ (ha'.isAdmissible F) (h1.isAdmissible F), h2]⟩

variable [MeasurableSpace M] {μ : Measure M} {x₀ : Fin k → M} {O : Set (Fin k → M)}

/-- A functional in coordinates, in one component of the arrays. -/
def PowerChart.componentForm [DecidableEq (Fin k → Fin E.size)] (C : PowerChart n μ x₀ O)
    (F : Functional E k) (α : Fin k → Fin E.size) (f : (Fin k × Fin n → ℝ) → ℝ) : ℝ :=
  F (C.lift fun z β => if β = α then f z else 0)

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A functional in coordinates takes smooth families to smooth functions. -/
theorem PowerChart.isSmoothDual_componentForm [DecidableEq (Fin k → Fin E.size)]
    (C : PowerChart n μ x₀ O) {F : Functional E k} (hF : IsDistribution F)
    (α : Fin k → Fin E.size) : SmoothFamily.IsSmoothDual (C.componentForm F α) := by
  have hc : ∀ f : (Fin k × Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      IsTestKernel (C.lift fun z β => if β = α then f z else 0 : Kernel E k) := fun f hf =>
    C.isTestKernel_lift (contDiff_pi.2 fun β => by
      split_ifs
      exacts [hf, contDiff_const])
  refine ⟨fun f g hf hg => ?_, fun c f hf => ?_, fun m g hg => ?_⟩
  · rw [componentForm, componentForm, componentForm,
      ← hF.map_add _ _ ((hc f hf).isAdmissible F) ((hc g hg).isAdmissible F)]
    refine congrArg F (funext fun x => funext fun β => ?_)
    by_cases h : β = α <;> simp [PowerChart.lift, h, mul_add]
  · rw [componentForm, componentForm, ← hF.map_smul c _ ((hc f hf).isAdmissible F)]
    refine congrArg F (funext fun x => funext fun β => ?_)
    by_cases h : β = α <;> simp [PowerChart.lift, h, mul_left_comm]
  · refine hF.contDiff_family m (fun t => C.lift fun z β => if β = α then g (t, z) else 0)
      (contMDiff_pi_space.2 fun β => ?_) fun t₀ => ⟨univ, Filter.univ_mem, tsupport C.cutoff,
        C.hasCompactSupport_cutoff, fun t _ => inter_subset_left.trans
          (closure_mono fun x hx h0 => hx (funext fun β => by simp [PowerChart.lift, h0]))⟩
    by_cases h : β = α
    · simp only [PowerChart.lift, h, if_true]
      exact (C.contMDiff_cutoff.comp contMDiff_snd).mul (hg.contMDiff.comp
        (contMDiff_fst.prodMk_space (C.contMDiff_point.comp contMDiff_snd)))
    · simp only [PowerChart.lift, h, if_false, mul_zero]
      exact contMDiff_const

variable [SecondCountableTopology M] [BorelSpace M] {D : FieldOp E}

/-- **Regularity near a point.** -/
theorem IsGeneralisedLaplacian.exists_regular_near (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (hDf : IsFieldOperator 0 D) {F : Functional E k}
    (hF : IsDistribution F) (hO : IsOpen O) {f : Kernel E k}
    (hf : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ f O)
    (h : ∀ t, IsTestKernel t → tsupport t ⊆ O →
      ∑ i, F (applyAt 0 (BVTheory.transpose μ D) i t) =
        ∫ x, ∑ α, f x α * t x α ∂(Measure.pi fun _ : Fin k => μ)) (hx₀ : x₀ ∈ O) :
    ∃ (W : Set (Fin k → M)) (g : Kernel E k), IsOpen W ∧ x₀ ∈ W ∧ W ⊆ O ∧
      ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ g W ∧
      ∀ t, IsTestKernel t → tsupport t ⊆ W →
        F t = ∫ x, ∑ α, g x α * t x α ∂(Measure.pi fun _ : Fin k => μ) := by
  classical
  obtain ⟨C⟩ := exists_powerChart hμ hO hx₀
  obtain ⟨c, hc, hell, hform⟩ := hD.exists_slotSum_form hμ hDf C
  have hBf : IsFieldOperator (-0) (BVTheory.transpose μ D) := hDf.isFieldOperator_transpose hμ
  let J := Fin k → Fin E.size
  set S := multiIndices (Fin k × Fin n) 2
  set z₀ := C.point x₀
  have hz₀ : z₀ ∈ C.domain := C.mapsTo_window x₀ C.mem_window
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 C.isOpen_domain z₀ hz₀
  set U := Metric.ball z₀ (R / 2)
  have hUD : Metric.closedBall z₀ (R / 2) ⊆ C.domain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hUD' : U ⊆ C.domain := Metric.ball_subset_closedBall.trans hUD
  obtain ⟨η, hη, hηs, hη1⟩ := exists_contDiff_eq_one_near (Metric.isClosed_closedBall)
    isOpen_openCube (hUD.trans C.domain_subset)
  have hη1' : ∀ z ∈ U, η z = 1 := fun z hz =>
    (hη1 z (Metric.ball_subset_closedBall hz)).eq_of_nhds
  have hηc : HasCompactSupport η := (isCompact_Icc (a := (0 : Fin k × Fin n → ℝ)) (b := 1))
    |>.of_isClosed_subset (isClosed_tsupport η)
      fun z hz => ⟨fun i => (hηs hz i (mem_univ i)).1.le, fun i => (hηs hz i (mem_univ i)).2.le⟩
  -- the forms in coordinates
  let T : J → ((Fin k × Fin n → ℝ) → ℝ) → ℝ := fun α p => C.componentForm F α fun z => η z • p z
  have hdual := fun α => C.isSmoothDual_componentForm hF α
  have hadd : ∀ α p q, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q → T α (p + q) = T α p + T α q :=
    fun α p q hp hq => by
      exact (congrArg (C.componentForm F α) (funext fun z => smul_add (η z) (p z) (q z))).trans
        ((hdual α).map_add (fun z => η z • p z) (fun z => η z • q z) (hη.smul hp) (hη.smul hq))
  have hsmul : ∀ α (a : ℝ) p, ContDiff ℝ ∞ p → T α (a • p) = a * T α p := fun α a p hp => by
    exact (congrArg (C.componentForm F α) (funext fun z => smul_comm (η z) a (p z))).trans
      ((hdual α).map_smul a (fun z => η z • p z) (hη.smul hp))
  choose N₀ K₀ hK₀ hb₀ using fun α => (hdual α).exists_bound
  obtain ⟨A, hA, hAb⟩ := exists_cutoff_jet_bound (V := ℝ) hη hηc (∑ α, N₀ α)
  have hbd : ∀ α p, ContDiff ℝ ∞ p → ∀ e : ℝ, 0 ≤ e →
      (∀ i ≤ ∑ α, N₀ α, ∀ z ∈ tsupport η, ‖iteratedFDeriv ℝ i p z‖ ≤ e) →
        |T α p| ≤ ((∑ α, K₀ α) * A) * e := fun α p hp e he hb =>
    calc |T α p| ≤ K₀ α * (A * e) :=
          hb₀ α _ (hη.smul hp) _ (mul_nonneg hA.le he) fun i hi z =>
            hAb p hp e he hb i (hi.trans (Finset.single_le_sum (fun j _ => Nat.zero_le _)
              (Finset.mem_univ α))) z
      _ ≤ (∑ α, K₀ α) * (A * e) := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hK₀ j) (Finset.mem_univ α)) (mul_nonneg hA.le he)
      _ = _ := (mul_assoc _ _ _).symm
  -- the adjoint system
  let P : (J → ℝ) ≃L[ℝ] EuclideanSpace ℝ J := (EuclideanSpace.equiv J ℝ).symm
  let c' : (Fin k × Fin n → ℕ) → (Fin k × Fin n → ℝ) →
      EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J :=
    fun γ z => (P : _ →L[ℝ] _) ∘L c γ z ∘L (P.symm : _ →L[ℝ] _)
  obtain ⟨S', b, hb, hS', htop, hlead, hpair⟩ := exists_formalAdjoint (U := U) Metric.isOpen_ball
    (m := 2) S (fun γ hγ => mem_multiIndices.1 hγ) (a := c')
    (fun γ hγ => contDiffOn_const.clm_comp (((hc γ hγ).mono hUD').clm_comp contDiffOn_const))
    (ρ := fun _ => 1) contDiff_const.contDiffOn (fun _ _ => one_ne_zero)
    (HV := fun _ => 1) contDiff_const.contDiffOn (fun _ _ => isUnit_one)
    (HW := fun _ => 1) contDiff_const.contDiffOn
  let a : (Fin k × Fin n → ℕ) → (Fin k × Fin n → ℝ) → (J → ℝ) →L[ℝ] (J → ℝ) :=
    fun γ z => (P.symm : _ →L[ℝ] _) ∘L b γ z ∘L (P : _ →L[ℝ] _)
  have hinner : ∀ p q : J → ℝ, ⟪P p, P q⟫_ℝ = ∑ α, p α * q α := fun p q => by
    simp [P, PiLp.inner_apply, mul_comm]
  have hell' : ∀ ξ : Fin k × Fin n → ℝ, ξ ≠ 0 → ∀ v : J → ℝ,
      ∑ γ ∈ S'.filter (fun γ => degree γ = 2), realMonomial γ ξ • a γ z₀ v = 0 → v = 0 := by
    intro ξ hξ v hv
    refine hell ξ hξ v ?_
    rw [htop] at hv
    have hv' := congrArg (fun w => ⟪P v, P w⟫_ℝ) hv
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, map_zero, inner_zero_right] at hv'
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm, ← hv']
    refine Finset.sum_congr rfl fun γ hγ => ?_
    obtain ⟨hγS, hγ2⟩ := Finset.mem_filter.1 hγ
    have e : b γ z₀ = ContinuousLinearMap.adjoint (c' γ z₀) := by
      have := hlead γ hγS hγ2 (Metric.mem_ball_self (by positivity) : z₀ ∈ U)
      simp only [← ContinuousLinearMap.star_eq_adjoint, star_one, Ring.inverse_one,
        ← ContinuousLinearMap.mul_def, one_mul, mul_one, even_two.neg_one_pow, one_smul] at this
      exact this
    have e2 : P (a γ z₀ v) = b γ z₀ (P v) := by simp [a]
    rw [e2, e, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    simp only [c', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hinner, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  -- the weak equation
  let kf : J → (Fin k × Fin n → ℝ) → ℝ := fun α z => C.density z * f (C.param z) α
  have hkf : ∀ α, ContDiffOn ℝ ∞ (kf α) U := fun α =>
    (C.contDiffOn_density.mono hUD').mul (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_pi_space.1 hf α).comp C.contMDiff_param.contMDiffOn
        fun z hz => C.window_subset (C.mapsTo_domain z (hUD' hz))))
  have hsplit : ∀ G : (Fin k × Fin n → ℝ) → J → ℝ, ContDiff ℝ ∞ G → (∀ z ∉ U, G z = 0) →
      ∑ α, T α (fun z => G z α) = F (C.lift G) := fun G hG hG0 => by
    have ht : ∀ α ∈ (Finset.univ : Finset J), IsTestKernel
        (C.lift (fun z β => if β = α then η z • G z α else 0) : Kernel E k) := fun α _ =>
      C.isTestKernel_lift (contDiff_pi.2 fun β => by
        split_ifs
        exacts [hη.smul (contDiff_pi.1 hG α), contDiff_const])
    show ∑ α, F (C.lift fun z β => if β = α then η z • G z α else 0) = _
    rw [← (hF.map_sum_testKernel _ ht).2]
    refine congrArg F (funext fun x => funext fun β => ?_)
    by_cases hx : C.point x ∈ U
    · simp only [PowerChart.lift, Finset.sum_apply, hη1' _ hx]
      rw [Finset.sum_eq_single β (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero])
        (fun h => absurd (Finset.mem_univ β) h), if_pos rfl, one_smul]
    · simp [PowerChart.lift, Finset.sum_apply, hG0 _ hx]
  have hsupp : ∀ {p : (Fin k × Fin n → ℝ) → J → ℝ} {z : Fin k × Fin n → ℝ}, z ∉ tsupport p →
      ∀ γ, multiPartial γ p z = 0 := fun hz γ => partialList_eq_zero_of_notMem_tsupport hz _
  have hwindow : ∀ G : (Fin k × Fin n → ℝ) → J → ℝ, HasCompactSupport G → tsupport G ⊆ U →
      tsupport (C.lift G : Kernel E k) ⊆ C.window := fun G hGc hGU =>
    (C.tsupport_lift_subset hGc (hGU.trans hUD')).trans
      (image_subset_iff.2 fun z hz => C.mapsTo_domain z (hUD' (hGU hz)))
  have heq : ∀ j p, ContDiff ℝ ∞ p → tsupport p ⊆ U ∩ openCube (Fin k × Fin n) →
      ∃ G : J → (Fin k × Fin n → ℝ) → ℝ, (∀ α, ContDiff ℝ ∞ (G α) ∧ tsupport (G α) ⊆ tsupport p) ∧
        (∀ v : (Fin k × Fin n → ℝ) → J → ℝ, ContDiff ℝ ∞ v →
          tsupport v ⊆ U ∩ openCube (Fin k × Fin n) →
          ∫ z, (∑ γ ∈ S', a γ z (multiPartial γ v z)) j * p z = ∑ α, ∫ z, v z α * G α z) ∧
        ∑ α, T α (G α) = ∫ z, kf j z * p z := by
    intro j p hp hps
    have hpU : tsupport p ⊆ U := hps.trans inter_subset_left
    have hpc : HasCompactSupport p := (isCompact_closedBall z₀ (R / 2)).of_isClosed_subset
      (isClosed_tsupport p) (hpU.trans Metric.ball_subset_closedBall)
    let u : (Fin k × Fin n → ℝ) → J → ℝ := fun z β => if β = j then p z else 0
    have hu : ContDiff ℝ ∞ u := contDiff_pi.2 fun β => by
      simp only [u]
      split_ifs
      exacts [hp, contDiff_const]
    have hus : tsupport u ⊆ tsupport p := closure_mono fun z hz h0 => hz (funext fun β => by
      simp [u, h0])
    have huU : tsupport u ⊆ U := hus.trans hpU
    have huc : HasCompactSupport u := hpc.of_isClosed_subset (isClosed_tsupport u) hus
    let G : (Fin k × Fin n → ℝ) → J → ℝ := fun z => ∑ γ ∈ S, c γ z (multiPartial γ u z)
    have hG0 : ∀ z, z ∉ tsupport p → G z = 0 := fun z hz => Finset.sum_eq_zero fun γ _ => by
      rw [hsupp (fun h => hz (hus h)) γ, map_zero]
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ C.domain
      · exact (ContDiffOn.sum fun γ hγ => (hc γ hγ).clm_apply
          (contDiff_multiPartial γ hu).contDiffOn).contDiffAt (C.isOpen_domain.mem_nhds hz)
      · refine contDiffAt_const (c := (0 : J → ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds
          fun hm => hz (hUD' (hpU hm))] with y hy
        exact hG0 y hy
    have hGs : tsupport G ⊆ tsupport p := closure_minimal
      (fun z hz => by_contra fun h0 => hz (hG0 z h0)) (isClosed_tsupport p)
    have hGc : HasCompactSupport G := hpc.of_isClosed_subset (isClosed_tsupport G) hGs
    refine ⟨fun α z => G z α, fun α => ⟨contDiff_pi.1 hG α,
      (tsupport_comp_subset (g := fun y : J → ℝ => y α) rfl G).trans hGs⟩, fun v hv hvs => ?_, ?_⟩
    · have hvU : tsupport v ⊆ U := hvs.trans inter_subset_left
      have h1 := hpair (fun z => P (u z)) (fun z => P (v z)) (P.contDiff.comp hu)
        (huc.comp_left (map_zero P)) ((tsupport_comp_subset (map_zero P) u).trans huU)
        (P.contDiff.comp hv).contDiffOn
      have hl : ∀ z, (1 : ℝ) • ⟪(1 : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J)
          (∑ γ ∈ S, c' γ z (multiPartial γ (fun z => P (u z)) z)), P (v z)⟫_ℝ =
          ∑ α, v z α * G z α := fun z => by
        have e : ∀ γ, c' γ z (multiPartial γ (fun z => P (u z)) z) =
            P (c γ z (multiPartial γ u z)) := fun γ => by
          rw [show (fun z => P (u z)) =
              fun z => (P : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J) (u z) from rfl,
            multiPartial_clm_comp isOpen_univ γ
              (P : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J) hu.contDiffOn (mem_univ z)]
          simp [c']
        simp only [e, ← map_sum, one_smul, one_apply_eq_self, hinner]
        exact Finset.sum_congr rfl fun α _ => mul_comm _ _
      have hr : ∀ z, (1 : ℝ) • ⟪(1 : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) (P (u z)),
          ∑ γ ∈ S', b γ z (multiPartial γ (fun z => P (v z)) z)⟫_ℝ =
          (∑ γ ∈ S', a γ z (multiPartial γ v z)) j * p z := fun z => by
        have e : ∀ γ, b γ z (multiPartial γ (fun z => P (v z)) z) =
            P (a γ z (multiPartial γ v z)) := fun γ => by
          rw [show (fun z => P (v z)) =
              fun z => (P : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J) (v z) from rfl,
            multiPartial_clm_comp isOpen_univ γ
              (P : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J) hv.contDiffOn (mem_univ z)]
          simp [a]
        simp only [e, ← map_sum, one_smul, one_apply_eq_self, hinner]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [u, hb])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp [u, mul_comm]
      simp only [hl, hr] at h1
      rw [← h1, integral_finsetSum]
      exact fun α _ => ((((continuous_apply α).comp hv.continuous)).mul
        (((continuous_apply α).comp hG.continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hGc fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    · rw [hsplit G hG fun z hz => hG0 z fun hm => hz (hpU hm)]
      let w : (Fin k × Fin n → ℝ) → J → ℝ := fun z => ∑ q, multiPartial (Pi.single q 2) u z
      have hw : ContDiff ℝ ∞ w := ContDiff.sum fun q _ => contDiff_multiPartial _ hu
      have hws : tsupport w ⊆ tsupport u := closure_minimal (fun z hz => by_contra fun h0 =>
        hz (Finset.sum_eq_zero fun q _ => hsupp h0 _)) (isClosed_tsupport u)
      let s : Kernel E k := C.lift w
      have hs : IsTestKernel s := C.isTestKernel_lift hw
      have hut : IsTestKernel (C.lift u : Kernel E k) := C.isTestKernel_lift hu
      have hLi : ∀ i ∈ (Finset.univ : Finset (Fin k)), IsTestKernel
          (applyAt 0 (BVTheory.transpose μ D) i (C.lift u)) := fun i _ =>
        hBf.isTestKernel_applyAt 0 i hut
      have hsp : IsTestKernel (E.projectKernel s) := ⟨hs.1.projectKernel, hs.2.mono fun x hx h0 =>
        hx (by funext α; simp [FieldBundle.projectKernel, h0])⟩
      have hd : IsTestKernel (s - E.projectKernel s) :=
        ⟨contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hs.1 α).sub
          (contMDiff_pi_space.1 hsp.1 α), hs.2.sub hsp.2⟩
      have hker : ∑ i, applyAt 0 (BVTheory.transpose μ D) i (C.lift u) =
          C.lift G + (s - E.projectKernel s) := by
        funext x
        by_cases hx : x ∈ C.window
        · have h1 := hform u hu (C.point x) (C.mapsTo_window x hx)
          rw [show C.param (C.point x) = x from C.param_coord x hx] at h1
          have e : C.lift G x = G (C.point x) := funext fun α => by
            simp [PowerChart.lift, C.cutoff_eq_one x hx]
          have e' : s x = w (C.point x) := funext fun α => by
            simp [s, PowerChart.lift, C.cutoff_eq_one x hx]
          simp only [Pi.add_apply, Pi.sub_apply, e, Finset.sum_apply]
          rw [show G (C.point x) = _ from h1]
          show _ = _ - (w (C.point x) - E.projectKernel (fun _ => w (C.point x)) x) +
            (s x - E.projectKernel (fun _ => s x) x)
          rw [e', sub_add_cancel]
        · have hzero : ∀ q : (Fin k × Fin n → ℝ) → J → ℝ, HasCompactSupport q → tsupport q ⊆ U →
              C.lift q x = 0 := fun q hqc hqU =>
            image_eq_zero_of_notMem_tsupport fun hm => hx (hwindow q hqc hqU hm)
          have e : s x = 0 := hzero w (huc.of_isClosed_subset (isClosed_tsupport w) hws)
            (hws.trans huU)
          simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
            hzero G hGc (hGs.trans hpU), e, zero_add]
          rw [show E.projectKernel s x = 0 from funext fun α => by
            simp [FieldBundle.projectKernel, e], sub_zero]
          exact Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hm =>
            hx (hwindow u huc huU (hBf.tsupport_applyAt_subset 0 i hut.1 hm))
      have hFs : F (s - E.projectKernel s) = 0 := by
        have := hF.map_add _ _ (hd.isAdmissible F) (hsp.isAdmissible F)
        rw [sub_add_cancel, hF.apply_projectKernel _ (hs.isAdmissible F)] at this
        linarith
      have e1 : F (C.lift G) = ∑ i, F (applyAt 0 (BVTheory.transpose μ D) i (C.lift u)) := by
        rw [← (hF.map_sum_testKernel _ hLi).2, hker,
          hF.map_add _ _ ((C.isTestKernel_lift hG).isAdmissible F) (hd.isAdmissible F), hFs,
          add_zero]
      have huO : tsupport (C.lift u : Kernel E k) ⊆ O :=
        (hwindow u huc huU).trans C.window_subset
      rw [e1, h _ hut huO, C.integral_eq _
        (continuous_kernel_pairing hO hf.continuousOn hut.1.continuous huO)
        (fun x hx => kernel_pairing_eq_zero f (hwindow u huc huU) hx),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C.domain)
          (f := fun z => kf j z * p z) fun z hz => by
            rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hUD' (hpU hm)), mul_zero]]
      refine setIntegral_congr_fun C.isOpen_domain.measurableSet fun z hz => ?_
      have e : C.lift u (C.param z) = (u z : J → ℝ) := funext fun α => by
        simp only [PowerChart.lift, C.cutoff_eq_one _ (C.mapsTo_domain z hz), one_mul]
        exact congrArg (u · α) (C.coord_param z hz)
      simp [e, u, kf, mul_assoc]
  obtain ⟨Ω, hh, hΩ, hzΩ, hΩU, hhs, hTh⟩ := exists_smooth_of_weak (J := J) (J' := J)
    (S := S') (a := a) (T := T) (U := U) Metric.isOpen_ball (m := 2) two_pos hS'
    (fun γ _ => contDiffOn_const.clm_comp ((hb γ).clm_comp contDiffOn_const))
    (x₀ := z₀) ⟨Metric.mem_ball_self (by positivity), C.domain_subset hz₀⟩ hell'
    (L := tsupport η) (N := ∑ α, N₀ α) (K := (∑ α, K₀ α) * A) hηs
    (mul_nonneg (Finset.sum_nonneg fun α _ => hK₀ α) hA.le) hadd hsmul hbd (k := kf) hkf heq
  have hΩD : Ω ⊆ C.domain := fun z hz => hUD' (hΩU hz).1
  refine ⟨C.window ∩ C.point ⁻¹' Ω, fun x α => hh α (C.point x) / C.density (C.point x),
    C.isOpen_window.inter (hΩ.preimage C.contMDiff_point.continuous), ⟨C.mem_window, hzΩ⟩,
    inter_subset_left.trans C.window_subset, ?_, fun t ht htW => ?_⟩
  · refine contMDiffOn_pi_space.2 fun α => ?_
    have e : ContDiffOn ℝ ∞ (fun z => hh α z / C.density z) Ω :=
      (hhs α).contDiffOn.div (C.contDiffOn_density.mono hΩD) fun z hz =>
        C.density_ne_zero z (hΩD hz)
    exact e.contMDiffOn.comp C.contMDiff_point.contMDiffOn fun x hx => hx.2
  · let q : (Fin k × Fin n → ℝ) → J → ℝ := fun z => C.domain.indicator (fun z => t (C.param z)) z
    have hqK : ∀ z, z ∉ C.point '' tsupport t → q z = 0 := fun z hz => by
      by_cases hzD : z ∈ C.domain
      · refine (indicator_of_mem hzD _).trans (image_eq_zero_of_notMem_tsupport fun hm => hz ?_)
        exact ⟨_, hm, C.coord_param z hzD⟩
      · exact indicator_of_notMem hzD _
    have hKΩ : C.point '' tsupport t ⊆ Ω := image_subset_iff.2 fun x hx => (htW hx).2
    have hKc : IsCompact (C.point '' tsupport t) := ht.2.image C.contMDiff_point.continuous
    have hqs : tsupport q ⊆ C.point '' tsupport t :=
      closure_minimal (fun z hz => by_contra fun h0 => hz (hqK z h0)) hKc.isClosed
    have hq : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ C.domain
      · have ht' : ContDiff ℝ ∞ fun z => t (C.param z) :=
          contMDiff_iff_contDiff.1 (ContMDiff.comp ht.1 C.contMDiff_param)
        exact ht'.contDiffAt.congr_of_eventuallyEq
          ((C.isOpen_domain.eventually_mem hz).mono fun y hy => indicator_of_mem hy _)
      · refine contDiffAt_const (c := (0 : J → ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun hm => hz (hΩD (hKΩ hm))] with y hy
        exact hqK y hy
    have hqU : ∀ z ∉ U, q z = 0 := fun z hz => hqK z fun hm => hz (hΩU (hKΩ hm)).1
    have et : C.lift q = t := funext fun x => funext fun α => by
      by_cases hx : x ∈ C.window
      · simp only [PowerChart.lift, C.cutoff_eq_one x hx, one_mul, q,
          indicator_of_mem (show C.point x ∈ C.domain from C.mapsTo_window x hx)]
        rw [show C.param (C.point x) = x from C.param_coord x hx]
      · rw [image_eq_zero_of_notMem_tsupport (f := t) fun h => hx (htW h).1]
        refine (image_eq_zero_of_notMem_tsupport (f := (C.lift q : Kernel E k)) fun hm => hx ?_)
          ▸ rfl
        exact hwindow q (hKc.of_isClosed_subset (isClosed_tsupport q) hqs)
          (hqs.trans (hKΩ.trans (hΩU.trans inter_subset_left))) hm
    have hqα : ∀ α, tsupport (fun z => q z α) ⊆ Ω := fun α =>
      (tsupport_comp_subset (g := fun y : J → ℝ => y α) rfl q).trans (hqs.trans hKΩ)
    have hint : ∀ α ∈ (Finset.univ : Finset J), Integrable fun z => hh α z * q z α := fun α _ =>
      ((hhs α).continuous.mul (contDiff_pi.1 hq α).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hKc fun z hz => by simp [hqK z hz])
    show F t = ∫ x, ∑ α, hh α (C.point x) / C.density (C.point x) * t x α
      ∂(Measure.pi fun _ : Fin k => μ)
    rw [show F t = F (C.lift q) by rw [et], ← hsplit q hq hqU, Finset.sum_congr rfl fun α _ =>
      hTh α (fun z => q z α) (contDiff_pi.1 hq α) (hqα α), ← integral_finsetSum _ hint,
      C.integral_eq (fun x => ∑ α, hh α (C.point x) / C.density (C.point x) * t x α)
        (continuous_kernel_pairing (C.isOpen_window.inter
          (hΩ.preimage C.contMDiff_point.continuous)) ?_ ht.1.continuous htW)
        (fun x hx => kernel_pairing_eq_zero (fun x α => hh α (C.point x) / C.density (C.point x))
          (htW.trans inter_subset_left) hx),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C.domain)
        (f := fun z => ∑ α, hh α z * q z α) fun z hz => by
          simp [show q z = 0 from indicator_of_notMem hz _]]
    · refine setIntegral_congr_fun C.isOpen_domain.measurableSet fun z hz => ?_
      have e : C.point (C.param z) = z := C.coord_param z hz
      simp only [e, Finset.mul_sum, q, indicator_of_mem hz]
      exact Finset.sum_congr rfl fun α _ => by
        field_simp [C.density_ne_zero z hz]
    · refine continuousOn_pi.2 fun α => ?_
      exact ((hhs α).continuous.comp C.contMDiff_point.continuous).continuousOn.div
        ((C.contDiffOn_density.mono hΩD).continuousOn.comp
          C.contMDiff_point.continuous.continuousOn fun x hx => hx.2)
        fun x hx => C.density_ne_zero _ (hΩD hx.2)

/-- Arrays with equal pairings against the test arrays in an open set agree there. -/
theorem eqOn_of_forall_kernel_pairing (hμ : IsSmoothPositiveDensity n μ) {W : Set (Fin k → M)}
    (hW : IsOpen W) {a b : Kernel E k}
    (ha : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ a W)
    (hb : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ b W)
    (h : ∀ t, IsTestKernel t → tsupport t ⊆ W →
      ∫ x, ∑ α, a x α * t x α ∂(Measure.pi fun _ : Fin k => μ) =
        ∫ x, ∑ α, b x α * t x α ∂(Measure.pi fun _ : Fin k => μ)) : EqOn a b W := by
  classical
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  intro x hx
  funext α
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_pow_bump (n := n) hW hx
  let d : (Fin k → M) → ℝ := fun y => χ y * (a y α - b y α)
  have hd0 : ∀ y ∉ tsupport χ, d y = 0 := fun y hy => by
    simp [d, image_eq_zero_of_notMem_tsupport hy]
  have hds : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ d := fun y => by
    by_cases hy : y ∈ W
    · exact (hχ.contMDiffAt).mul (((contMDiffOn_pi_space.1 ha α).sub
        (contMDiffOn_pi_space.1 hb α)).contMDiffAt (hW.mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm => hy (hχW hm)] with z hz
      exact hd0 z hz
  let t : Kernel E k := fun y β => if β = α then χ y * d y else 0
  have htt : IsTestKernel t := by
    refine ⟨contMDiff_pi_space.2 fun β => ?_,
      HasCompactSupport.intro hχc fun y hy => funext fun β => by simp [t, hd0 y hy]⟩
    by_cases hβ : β = α <;> simp only [t, hβ, if_true, if_false]
    exacts [hχ.mul hds, contMDiff_const]
  have htW : tsupport t ⊆ W := (closure_minimal (s := Function.support t)
    (fun y hy => by_contra fun hn => (Function.mem_support.1 hy)
      (funext fun β => by simp [t, hd0 y hn])) (isClosed_tsupport χ)).trans hχW
  have hint : ∀ g : Kernel E k, ContinuousOn g W → Integrable (fun y => ∑ β, g y β * t y β)
      (Measure.pi fun _ : Fin k => μ) := fun g hg =>
    (continuous_kernel_pairing hW hg htt.1.continuous htW).integrable_of_hasCompactSupport
      (HasCompactSupport.intro htt.2 fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  have hsq : ∫ y, d y * d y ∂(Measure.pi fun _ : Fin k => μ) = 0 := by
    rw [← sub_self (∫ y, ∑ β, a y β * t y β ∂(Measure.pi fun _ : Fin k => μ))]
    conv_rhs => arg 2; rw [h t htt htW]
    rw [← integral_sub (hint a ha.continuousOn) (hint b hb.continuousOn)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [t, d]
    ring
  have hzero : d x = 0 := by
    by_contra hne
    refine ((hds.continuous.mul hds.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro hχc fun y hy => by simp [hd0 y hy]) (fun y => mul_self_nonneg _)
      (x := x) (mul_self_ne_zero.2 hne)).ne' hsq
  have h1 : χ x = 1 := hχ1.eq_of_nhds
  simpa [d, h1, sub_eq_zero] using hzero

/-- **Elliptic regularity.**  If the sum over the places of a generalised Laplacian takes the
functional `F` to a smooth array on `O`, then `F` is a smooth array on `O`. -/
theorem IsGeneralisedLaplacian.exists_contMDiffOn_of_sum_applyAt
    (hμ : IsSmoothPositiveDensity n μ) (hD : IsGeneralisedLaplacian D)
    (hDf : IsFieldOperator 0 D) (_hk : 0 < k) {F : Functional E k} (hF : IsDistribution F)
    {O : Set (Fin k → M)} (hO : IsOpen O) {f : Kernel E k}
    (hf : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ f O)
    (h : ∀ t, IsTestKernel t → tsupport t ⊆ O →
      ∑ i, F (applyAt 0 (transpose μ D) i t) =
        ∫ x, ∑ α, f x α * t x α ∂(Measure.pi fun _ : Fin k => μ)) :
    ∃ g : Kernel E k, ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ g O ∧
      ∀ t, IsTestKernel t → tsupport t ⊆ O →
        F t = ∫ x, ∑ α, g x α * t x α ∂(Measure.pi fun _ : Fin k => μ) := by
  have := hμ.isLocallyFiniteMeasure
  choose! W g hWo hxW hWO hgs hgt using fun x (hx : x ∈ O) =>
    hD.exists_regular_near hμ hDf hF hO hf h hx
  have hagree : ∀ x ∈ O, ∀ y ∈ W x, g y y = g x y := fun x hx y hy =>
    eqOn_of_forall_kernel_pairing hμ ((hWo y (hWO x hx hy)).inter (hWo x hx))
      ((hgs y (hWO x hx hy)).mono inter_subset_left) ((hgs x hx).mono inter_subset_right)
      (fun t ht htW => by
        rw [← hgt y (hWO x hx hy) t ht (htW.trans inter_subset_left),
          ← hgt x hx t ht (htW.trans inter_subset_right)])
      ⟨hxW y (hWO x hx hy), hy⟩
  have hG : ContMDiffOn (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ (fun y => g y y) O :=
    fun x hx => (((hgs x hx).contMDiffAt ((hWo x hx).mem_nhds (hxW x hx))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hWo x hx).mem_nhds (hxW x hx))
        fun y hy => hagree x hx y hy)).contMDiffWithinAt
  refine ⟨fun y => g y y, hG, fun t ht htO => ?_⟩
  choose! χ hχ hχc hχW hχ1 using fun p (hp : p ∈ tsupport t) =>
    exists_pow_bump (n := n) (hWo p (htO hp)) (hxW p (htO hp))
  obtain ⟨P, ψ, hP, hψ, O', -, hKO, hsum⟩ := exists_cutoffs ht.2 χ hχ hχ1
  have hψt : ∀ p ∈ P, IsTestKernel (ψ p • t : Kernel E k) := fun p hp =>
    ⟨ht.1.mul_fun (hψ p hp).1, ht.2.smul_left⟩
  have hψW : ∀ p ∈ P, tsupport (ψ p • t : Kernel E k) ⊆ W p := fun p hp =>
    (tsupport_smul_subset_left _ _).trans ((hψ p hp).2.1.trans (hχW p (hP hp)))
  have e : t = ∑ p ∈ P, ψ p • t := by
    funext x α
    by_cases hx : x ∈ tsupport t
    · simp [Finset.sum_apply, ← Finset.sum_mul, hsum x (hKO hx)]
    · simp [Finset.sum_apply, image_eq_zero_of_notMem_tsupport hx]
  have e2 : ∀ x, ∑ α, g x x α * t x α = ∑ p ∈ P, ∑ α, g x x α * (ψ p • t : Kernel E k) x α :=
    fun x => by
      conv_lhs => rw [e]
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
  conv_lhs => rw [e, (hF.map_sum_testKernel P hψt).2]
  simp only [e2]
  rw [integral_finsetSum _ fun p hp => (continuous_kernel_pairing hO hG.continuousOn
    (hψt p hp).1.continuous ((hψW p hp).trans (hWO p (htO (hP hp))))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hψt p hp).2 fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy])]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hgt p (htO (hP hp)) _ (hψt p hp) (hψW p hp)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (ψ p • t : Kernel E k)
  · simp only [hagree p (htO (hP hp)) x (hψW p hp hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end BVTheory
