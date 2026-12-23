/-
Bumps of fields are values of the derivative of the model map.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Bumps in the range of the derivative at a trajectory

For a compactly supported smooth function `χ` of the time and a field `v₀` some perturbation
together with some tangent vector is sent by the derivative of the model map to `(χ • v₀, 0)`.
With the primitive `K` of `exp (-φ) χ` from the early end, `φ = r log cosh`, the forms come from
the solution of the linearised equation up to a gradient for `K v₀`, and the functions are
corrected by a pure gauge path.

## Main results

* `FarTopology.InstantonClosed.exists_formPath`: the forms.
* `FarTopology.InstantonClosed.exists_functionPath`: the functions.
* `FarTopology.InstantonClosed.exists_tangent_bump`: the bumps.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Time

/-- The quotient of the weights is bounded smooth. -/
theorem isBddSmooth_exp_weightLog_sub {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (j : ℕ) :
    IsBddSmooth j fun t => Real.exp (weightLog r t - weightExponent (-s) s t) := by
  obtain ⟨C, hC⟩ := exists_weightLog_sub_le hr hrs
  exact isBddSmooth_exp (fun t => (hasDerivAt_weightLog r t).fun_sub
      ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt)
    (fun i => ((isBddSmooth_tanh i).map (ContinuousLinearMap.mul ℝ ℝ r)).sub
      (isBddSmooth_deriv_weightExponent (-s) s i)) hC j

/-- The piecewise linear weight which grows at both ends is unbounded at the early end. -/
theorem tendsto_exp_neg_weightExponent_atBot {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t => Real.exp (-weightExponent (-s) s t)) atBot (𝓝 0) := by
  refine squeeze_zero' (g := fun t => Real.exp (s + s * t))
    (Eventually.of_forall fun t => (Real.exp_pos _).le) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ s
      ((tendsto_const_mul_atBot_of_pos hs).2 tendsto_id)))
  filter_upwards [eventually_le_atBot 0] with t ht
  have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -s) (b := s) ht)
  rw [abs_neg, abs_of_pos hs] at hw
  rw [Real.exp_le_exp]
  nlinarith

/-- **The primitive of a weighted bump** is, up to a decaying part, a step. -/
theorem exists_bumpPrimitive (r s : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ (K : ℝ → ℝ) (κ : ℝ), (∀ t, HasDerivAt K (Real.exp (-weightLog r t) * χ t) t) ∧
      (∀ j, IsBddSmooth j fun t =>
        Real.exp (weightExponent (-s) s t) * (K t - Real.smoothTransition t * κ)) ∧
      ∀ j, IsBddSmooth j fun t =>
        Real.exp (weightExponent (-s) s t) * (Real.exp (-weightLog r t) * χ t) := by
  obtain ⟨R, hR, hR0⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ t, R ≤ |t| → χ t = 0 := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨|R| + 1, le_add_of_nonneg_left (abs_nonneg R), fun t ht => ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have h := hR hm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    linarith [le_abs_self R]
  have hφ : ContDiff ℝ ∞ (weightLog r) :=
    contDiff_const.mul (Real.contDiff_cosh.log fun t => (Real.cosh_pos t).ne')
  set g : ℝ → ℝ := fun t => Real.exp (-weightLog r t) * χ t with hg
  have hgs : ContDiff ℝ ∞ g := hφ.neg.exp.mul hχ
  set K : ℝ → ℝ := fun t => ∫ y in (-R)..t, g y
  have hK : ∀ t, HasDerivAt K (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgs.continuous.intervalIntegrable _ _)
      (hgs.continuous.stronglyMeasurableAtFilter _ _) hgs.continuous.continuousAt
  have hKs : ContDiff ℝ ∞ K := contDiff_infty_iff_deriv.2
    ⟨fun t => (hK t).differentiableAt, by rwa [funext fun t => (hK t).deriv]⟩
  have hw := (contDiff_weightExponent (-s) s).exp
  refine ⟨K, K R, hK, isBddSmooth_of_hasCompactSupport (hw.mul
      (hKs.sub (Real.smoothTransition.contDiff.mul contDiff_const))) ?_,
    isBddSmooth_of_hasCompactSupport (hw.mul hgs) (hc.mul_left.mul_left)⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  refine mul_eq_zero_of_right _ ?_
  have hzero : ∀ a b : ℝ, (∀ y ∈ uIcc a b, R ≤ |y|) → ∫ y in a..b, g y = 0 := fun a b hab => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      fun y hy => by simp [hg, hR0 y (hab y hy)], intervalIntegral.integral_zero]
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
    refine hzero _ _ fun y hy => ?_
    rw [uIcc_of_ge ht.le, mem_Icc] at hy
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, sub_eq_zero]
    show ∫ y in (-R)..t, g y = ∫ y in (-R)..R, g y
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := R)
      (hgs.continuous.intervalIntegrable _ _) (hgs.continuous.intervalIntegrable _ _),
      hzero R t fun y hy => ?_, add_zero]
    rw [uIcc_of_le ht.le, mem_Icc] at hy
    exact hy.1.trans (le_abs_self y)

end Time

section Difference

variable {S : Type*} [AddCommGroup S] [Module ℝ S] (F L : S →ₗ[ℝ] S) {a₀ a₁ a₂ b₀ b₁ b₂ N : S}

/-- The forms of the equation at a difference. -/
theorem form_row_sub {G : S} (hb : F (b₁ - L b₀) = 0) {z : S} (ha : F (a₁ - L a₀) - G = z) :
    F (a₁ - b₁ - L (a₀ - b₀)) - G = z := by
  rw [← ha, map_sub L, sub_sub_sub_comm, map_sub F, hb, sub_zero]

/-- The functions of the second order equation at a difference. -/
theorem function_row_sub (B : S →ₗ[ℝ] S →ₗ[ℝ] S) (X : S) (c : ℝ)
    (hb : F (b₂ + c • b₁ - L b₁ - B b₀ X) = F (a₂ + c • a₁ - L a₁ - B a₀ X - N)) :
    F (a₂ - b₂ + c • (a₁ - b₁) - L (a₁ - b₁) - B (a₀ - b₀) X) = F N := by
  rw [show a₂ - b₂ + c • (a₁ - b₁) - L (a₁ - b₁) - B (a₀ - b₀) X =
      (a₂ + c • a₁ - L a₁ - B a₀ X) - (b₂ + c • b₁ - L b₁ - B b₀ X) by
    simp only [map_sub, LinearMap.sub_apply, smul_sub]; abel,
    map_sub, hb, map_sub _ _ N, sub_sub_cancel]

end Difference

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Paths

variable {A₀ : Form M} {hA₀ : IsConnection A₀}

/-- A weight passes to the velocity. -/
theorem isBddFieldPath_exp_smul_timeDeriv {u : PairPath M} (hu : IsBddPairPath e u)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
      fun t => Real.exp (φ t) • hu.fieldPath t) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
      fun t => Real.exp (φ t) • hu.timeDeriv.fieldPath t := by
  have hG := isBddPairPath_toPair hA₀ hg
  convert isBddFieldPath_sub (hG.timeDeriv.isBddFieldPath_fieldPath hA₀)
    (isBddFieldPath_smul hd hg) using 2 with t
  rw [fieldPath_timeDeriv_of_hasDerivAt (hA₀ := hA₀) hG
    (v := d t • (Real.exp (φ t) • hu.fieldPath t) + Real.exp (φ t) • hu.timeDeriv.fieldPath t)
    (fun y => toPair_injective (hG.toPair_fieldPath y)) (by
      simp only [map_add, map_smul]
      refine ((hφ t).exp.fun_smul (hu.hasDerivAt_fieldPath hA₀ 2 t)).congr_deriv ?_
      module), add_sub_cancel_left]

omit [ConnectedSpace M] in
/-- The velocity of a difference of paths. -/
theorem fieldPath_timeDeriv_sub {u v w : PairPath M} (hu : IsBddPairPath e u)
    (hv : IsBddPairPath e v) (hw : IsBddPairPath e w)
    (h : ∀ t, hw.fieldPath t = hu.fieldPath t - hv.fieldPath t) (hA₀ : IsConnection A₀) (t : ℝ) :
    hw.timeDeriv.fieldPath t = hu.timeDeriv.fieldPath t - hv.timeDeriv.fieldPath t :=
  fieldPath_timeDeriv_of_hasDerivAt (hA₀ := hA₀) hw h <| by
    simp only [map_sub]
    exact (hu.hasDerivAt_fieldPath hA₀ 2 t).fun_sub (hv.hasDerivAt_fieldPath hA₀ 2 t)

omit [ConnectedSpace M] in
/-- The path of a step between two fields: it is bounded, its velocity decays, and it starts
at the first field. -/
theorem isBddFieldPath_step (hA₀ : IsConnection A₀) {s : ℝ} (pm Δ : PairFields e) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
        (fun t => pm + Real.smoothTransition t • Δ) ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
        (fun t => Real.exp (weightExponent (-s) s t) • deriv Real.smoothTransition t • Δ) ∧
      (∀ n t, HasDerivAt (fun y => (solvableOperator_extendedHessianEnd hA₀).embed n
          (pm + Real.smoothTransition y • Δ))
        ((solvableOperator_extendedHessianEnd hA₀).embed n
          (deriv Real.smoothTransition t • Δ)) t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hA₀).embed 2
        (pm + Real.smoothTransition t • Δ)) atBot
          (𝓝 ((solvableOperator_extendedHessianEnd hA₀).embed 2 pm)) := by
  have hST : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hχ : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const hST
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      fun t ht => Real.smoothTransition.one_of_one_le ht.le
  refine ⟨fun n j => ?_, fun n j => ?_, fun n t => ?_, ?_⟩
  · simp only [map_add, map_smul]
    exact (isBddSmooth_const _ j).add ((hχ j).map ((ContinuousLinearMap.id ℝ ℝ).smulRight _))
  · simp only [map_smul, smul_smul]
    refine (isBddSmooth_of_hasCompactSupport ((contDiff_weightExponent (-s) s).exp.mul
      (contDiff_infty_iff_deriv.1 hST).2) (HasCompactSupport.intro
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_) j).map
          ((ContinuousLinearMap.id ℝ ℝ).smulRight _)
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    refine mul_eq_zero_of_right _ ?_
    rcases ht with ht | ht
    · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun y hy =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)).deriv_eq, deriv_const]
    · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy =>
        Real.smoothTransition.one_of_one_le (le_of_lt hy)).deriv_eq, deriv_const]
  · simp only [map_add, map_smul]
    exact ((hST.differentiable (by simp) t).hasDerivAt.smul_const _).const_add _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero]

end Paths

/-- A path which is a bounded one with the weight above a step: weighted bounded velocities. -/
theorem exists_weightedVelocities {A₀ : Form M} (hA₀ : IsConnection A₀) {s : ℝ} (hs : 0 < s)
    {u : PairPath M} (pm pp : PairFields e)
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      (u t - ((1 - Real.smoothTransition t) • toPair pm +
        Real.smoothTransition t • toPair pp))) :
    ∃ hb : IsBddPairPath e u,
      IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
        (fun t => Real.exp (weightExponent (-s) s t) • hb.timeDeriv.fieldPath t) ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
        (fun t => Real.exp (weightExponent (-s) s t) • hb.timeDeriv.timeDeriv.fieldPath t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hA₀).embed 2 (hb.fieldPath t))
        atBot (𝓝 ((solvableOperator_extendedHessianEnd hA₀).embed 2 pm)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  set φ := weightExponent (-s) s
  have hd : ∀ t, HasDerivAt φ (deriv φ t) t :=
    fun t => ((contDiff_weightExponent (-s) s).differentiable (by simp) t).hasDerivAt
  have hW := hu.isBddFieldPath_fieldPath hA₀
  obtain ⟨hℓ, hℓ', hℓd, hℓl⟩ := isBddFieldPath_step hA₀ (s := s) pm (pp - pm)
  have hD := isBddFieldPath_smul (isBddSmooth_exp_neg_weightExponent hs.le) hW
  have hU₀ : ∀ t, u t = toPair
      (Real.exp (-φ t) • hu.fieldPath t + (pm + Real.smoothTransition t • (pp - pm))) := fun t => by
    rw [map_add, map_smul, IsBddPairPath.toPair_fieldPath, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul, map_add, map_smul, map_sub]
    module
  have hb : IsBddPairPath e u := by
    rw [funext hU₀]
    exact isBddPairPath_toPair hA₀ (isBddFieldPath_add hD hℓ)
  have hf : ∀ t, hb.fieldPath t =
      Real.exp (-φ t) • hu.fieldPath t + (pm + Real.smoothTransition t • (pp - pm)) := fun t =>
    toPair_injective ((hb.toPair_fieldPath t).trans (hU₀ t))
  have hd₀ := isBddPairPath_toPair hA₀ hD
  have hf₀ : ∀ t, hd₀.fieldPath t = Real.exp (-φ t) • hu.fieldPath t := fun t =>
    toPair_injective (hd₀.toPair_fieldPath t)
  have hV : ∀ t, hb.timeDeriv.fieldPath t =
      hd₀.timeDeriv.fieldPath t + deriv Real.smoothTransition t • (pp - pm) := fun t =>
    fieldPath_timeDeriv_of_hasDerivAt (hA₀ := hA₀) hb hf <| by
      simp only [← hf₀]
      rw [map_add]
      simp only [fun y => map_add (hT.embed 2) (hd₀.fieldPath y)
        (pm + Real.smoothTransition y • (pp - pm))]
      exact (hd₀.hasDerivAt_fieldPath hA₀ 2 t).fun_add (hℓd 2 t)
  have h1 : IsBddFieldPath hT fun t => Real.exp (φ t) • hb.timeDeriv.fieldPath t := by
    simp only [hV, smul_add]
    refine isBddFieldPath_add (isBddFieldPath_exp_smul_timeDeriv hd₀ hd
      (isBddSmooth_deriv_weightExponent _ _) ?_) hℓ'
    simpa only [hf₀, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] using hW
  refine ⟨hb, h1, isBddFieldPath_exp_smul_timeDeriv hb.timeDeriv hd
    (isBddSmooth_deriv_weightExponent _ _) h1, ?_⟩
  obtain ⟨C, hC⟩ := (hW 2 0).exists_bound
  have h0 : Tendsto (fun t => Real.exp (-φ t) • hT.embed 2 (hu.fieldPath t)) atBot (𝓝 0) :=
    (tendsto_exp_neg_weightExponent_atBot hs).zero_smul_isBoundedUnder_le
      (isBoundedUnder_of ⟨C, hC⟩)
  have h2 := h0.add hℓl
  rw [zero_add] at h2
  refine h2.congr fun t => ?_
  rw [hf, map_add (hT.embed 2) (Real.exp (-φ t) • hu.fieldPath t), map_smul]

section Functions

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  (h : IsFlowLine P π α β A) {hα : IsConnection α} (hβ : IsConnection β)
  (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)

include hβ hαn hβn in
/-- **The functions.**  A pure gauge path has the functions of the second order equation at a
path with weighted bounded velocities less a decaying field. -/
theorem exists_functionPath {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r))
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P π (A t)))
    {u : PairPath M} (hu : IsBddPairPath e u)
    (h₁ : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightExponent (-s) s t) • hu.timeDeriv.fieldPath t)
    (h₂ : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightExponent (-s) s t) • hu.timeDeriv.timeDeriv.fieldPath t)
    {N : ℝ → PairFields e} (hN : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightExponent (-s) s t) • N t) :
    ∃ (g : PairPath M) (hg : IsBddPairPath e g),
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
        (fun t => Real.exp (weightLog r t) • hg.timeDeriv.fieldPath t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hg.fieldPath t))
        atBot (𝓝 0) ∧
      (∀ t, formPart (hg.timeDeriv.fieldPath t - hessianEnd P π (h.1 t) (hg.fieldPath t)) = 0) ∧
      ∀ t, functionEnd (hg.timeDeriv.timeDeriv.fieldPath t +
          (2 * (r * Real.tanh t)) • hg.timeDeriv.fieldPath t -
          hessianEnd P π (h.1 t) (hg.timeDeriv.fieldPath t) -
          bracketMap (hg.fieldPath t) (formField e (vectorField P π (A t))
            (isConnection_vectorField P π (h.1 t)))) =
        functionEnd (hu.timeDeriv.timeDeriv.fieldPath t +
          (2 * (r * Real.tanh t)) • hu.timeDeriv.fieldPath t -
          hessianEnd P π (h.1 t) (hu.timeDeriv.fieldPath t) -
          bracketMap (hu.fieldPath t) (formField e (vectorField P π (A t))
            (isConnection_vectorField P π (h.1 t))) - N t) := by
  set H : ℝ → PairFields e := fun t => hu.timeDeriv.timeDeriv.fieldPath t +
    (2 * (r * Real.tanh t)) • hu.timeDeriv.fieldPath t -
    hessianEnd P π (h.1 t) (hu.timeDeriv.fieldPath t) -
    bracketMap (hu.fieldPath t) (formField e (vectorField P π (A t))
      (isConnection_vectorField P π (h.1 t))) - N t
  have hc : ∀ j, IsBddSmooth j fun t => 2 * (r * Real.tanh t) := fun j =>
    ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).map
      (ContinuousLinearMap.mul ℝ ℝ 2)
  have hX : ∀ t, hv.fieldPath t = Real.exp (weightExponent (-s) s t) •
      formField e (vectorField P π (A t)) (isConnection_vectorField P π (h.1 t)) := fun t =>
    toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_formField])
  have hH : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightExponent (-s) s t) • H t := by
    convert isBddFieldPath_sub (isBddFieldPath_sub (isBddFieldPath_sub
      (isBddFieldPath_add h₂ (isBddFieldPath_smul hc h₁))
      (isBddFieldPath_hessianEnd h hα hα hβ h₁))
      (isBddFieldPath_bracketMap (hu.isBddFieldPath_fieldPath hα)
        (hv.isBddFieldPath_fieldPath hα))) hN using 2 with t
    simp only [H, hX, map_smul, smul_add, smul_sub, smul_comm (Real.exp _)]
  have hη : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      (((toPair (H t)).1, 0) : Pair M) := by
    simpa only [map_smul, toPair_functionEnd] using
      isBddPairPath_toPair hα (isBddFieldPath_comp hα isJetBounded_functionEnd hH)
  obtain ⟨sol, hsolb, hsol⟩ :=
    exists_functionRow_solution h hα hβ hαn hβn hr hrs hm hp hη
  obtain ⟨g, hg, hgv, hg0, hgf, hgr⟩ := exists_gaugePath h hα hα hβ hr hrs hv hsolb
  refine ⟨g, hg, hgv, hg0, hgf, fun t => toPair_injective ?_⟩
  have h1 := hgr t (2 * (r * Real.tanh t))
  rw [toPair_functionEnd] at h1 ⊢
  rw [toPair_functionEnd]
  exact Prod.ext (h1.trans (funext fun x => congrFun (hsol t) x)) rfl

include hβ in
omit [ConnectedSpace M] in
/-- **The row of paths at a path with the forms and the functions of a bump.** -/
theorem fderiv_map_fst_bump {r : ℝ} {m : VelocityModel P hα r}
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w) {q : PairPath M}
    (hq : IsBddPairPath e q) {ρ : P.Element} {dx : Completion (PairFields e)}
    {dz : VelocityPaths e} (hz : ∀ t, m.green dz t = Real.exp (weightLog r t) •
      (solvableOperator_extendedHessianEnd hα).embed 2 (hq.timeDeriv.fieldPath t))
    (hp : ∀ t, dx + m.primitive (m.green dz) t =
      (solvableOperator_extendedHessianEnd hα).embed 2 (hq.fieldPath t))
    {v₀ : PairFields e} {K χ : ℝ → ℝ} {t : ℝ}
    (hK : HasDerivAt K (Real.exp (-weightLog r t) * χ t) t)
    (hF : ∀ y, formPart (hq.timeDeriv.fieldPath y - hessianEnd P π (h.1 y) (hq.fieldPath y)) -
      gradientField P (h.1 y) ρ = K y • formPart v₀)
    (hR : functionEnd (hq.timeDeriv.timeDeriv.fieldPath t +
        (2 * (r * Real.tanh t)) • hq.timeDeriv.fieldPath t -
        hessianEnd P π (h.1 t) (hq.timeDeriv.fieldPath t) -
        bracketMap (hq.fieldPath t) (formField e (vectorField P π (A t))
          (isConnection_vectorField P π (h.1 t)))) =
      functionEnd ((Real.exp (-weightLog r t) * χ t) • v₀)) :
    (fderiv ℝ m.map (π, w) (ρ, (dx, dz))).1 t =
      χ t • (solvableOperator_extendedHessianEnd hα).embed 2 v₀ := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have hC : HasDerivAt (fun y => hT.embed 2 (formPart (hq.timeDeriv.fieldPath y -
      hessianEnd P π (h.1 y) (hq.fieldPath y)) - gradientField P (h.1 y) ρ))
      ((Real.exp (-weightLog r t) * χ t) • hT.embed 2 (formPart v₀)) t := by
    simp only [hF, map_smul]
    exact hK.smul_const _
  rw [hw.fderiv_map_fst_eq h hα hβ hq ρ hz hp hC, hR]
  simp only [functionEnd, LinearMap.sub_apply, End.one_apply, map_smul, map_sub]
  match_scalars <;> simp [← mul_assoc, ← Real.exp_add]

/-- The difference of a path and a pure gauge path. -/
theorem exists_differencePath {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) {u g : PairPath M}
    (hu : IsBddPairPath e u) (hg : IsBddPairPath e g) {pm : PairFields e}
    (h₁ : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightExponent (-s) s t) • hu.timeDeriv.fieldPath t)
    (hgv : IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => Real.exp (weightLog r t) • hg.timeDeriv.fieldPath t)
    (hlim : Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t))
      atBot (𝓝 ((solvableOperator_extendedHessianEnd hα).embed 2 pm)))
    (hg0 : Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hg.fieldPath t))
      atBot (𝓝 0)) :
    ∃ (q : PairPath M) (hq : IsBddPairPath e q),
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
        (fun t => Real.exp (weightLog r t) • hq.timeDeriv.fieldPath t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hq.fieldPath t))
        atBot (𝓝 ((solvableOperator_extendedHessianEnd hα).embed 2 pm)) ∧
      (∀ t, hq.fieldPath t = hu.fieldPath t - hg.fieldPath t) ∧
      (∀ t, hq.timeDeriv.fieldPath t = hu.timeDeriv.fieldPath t - hg.timeDeriv.fieldPath t) ∧
      ∀ t, hq.timeDeriv.timeDeriv.fieldPath t =
        hu.timeDeriv.timeDeriv.fieldPath t - hg.timeDeriv.timeDeriv.fieldPath t := by
  have hq := isBddPairPath_toPair hα (isBddFieldPath_sub (hu.isBddFieldPath_fieldPath hα)
    (hg.isBddFieldPath_fieldPath hα))
  have hf : ∀ t, hq.fieldPath t = hu.fieldPath t - hg.fieldPath t := fun t =>
    toPair_injective (hq.toPair_fieldPath t)
  have hf₁ := fieldPath_timeDeriv_sub hu hg hq hf hα
  refine ⟨_, hq, ?_, ?_, hf, hf₁,
    fieldPath_timeDeriv_sub hu.timeDeriv hg.timeDeriv hq.timeDeriv hf₁ hα⟩
  · convert isBddFieldPath_sub (isBddFieldPath_smul (isBddSmooth_exp_weightLog_sub hr hrs) h₁)
      hgv using 2 with t
    rw [hf₁, smul_sub, smul_smul, ← Real.exp_add, sub_add_cancel]
  · have h0 := hlim.sub hg0
    rw [sub_zero] at h0
    exact h0.congr fun t => by rw [hf, map_sub]

end Functions

variable {P : PerturbationSpace e} {π : P.toPerturbationFamily.Element} {α β : Form M}
  {A : ℝ → Form M} (hred : HasOnlyTrivialReducible P.toPerturbationFamily π)
  (hα : α ∈ criticalSet P.toPerturbationFamily π) (hβ : β ∈ criticalSet P.toPerturbationFamily π)
  (hαn : IsNondegenerate P.toPerturbationFamily π α)
  (hβn : IsNondegenerate P.toPerturbationFamily π β) (hne : α ≠ β)
  (h : IsFlowLine P.toPerturbationFamily π α β A) {r : ℝ} (hr : 0 < r)
  {s : ℝ} (hs : 0 < s) (hs₂ : s < 2 * r) (hs' : s ≤ 2)
  (hwm : IsBddPairPath e fun t => Real.exp (weightExponent (-s) 0 t) • (0, A t - α))
  (hwp : IsBddPairPath e fun t => Real.exp (weightExponent 0 s t) • (0, A t - β))
  (hgapm : ∀ (ν : ℝ) (u : PairFields e),
    shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)
  (hgapp : ∀ (ν : ℝ) (u : PairFields e),
    shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-2 * r) 0 u = ν • u → u ≠ 0 → 2 * r ≤ |ν|)

include hred hαn hβn hne hr hs hs₂ hs' hwm hwp hgapm hgapp in
/-- **The forms.**  A step of forms is, up to a gradient, the forms of the linearised equation
at a path with weighted bounded velocities. -/
theorem exists_formPath (v₀ : PairFields e) {K : ℝ → ℝ} {κ : ℝ}
    (hK : ∀ j, IsBddSmooth j fun t =>
      Real.exp (weightExponent (-s) s t) * (K t - Real.smoothTransition t * κ)) :
    ∃ (ρ : P.toPerturbationFamily.Element) (pm : PairFields e) (u : PairPath M)
      (hu : IsBddPairPath e u),
      shiftedHessianEnd P.toPerturbationFamily π hα.1 (2 * r) 0 pm +
        gradientField P.toPerturbationFamily hα.1 ρ = 0 ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1)
        (fun t => Real.exp (weightExponent (-s) s t) • hu.timeDeriv.fieldPath t) ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1)
        (fun t => Real.exp (weightExponent (-s) s t) • hu.timeDeriv.timeDeriv.fieldPath t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hα.1).embed 2 (hu.fieldPath t))
        atBot (𝓝 ((solvableOperator_extendedHessianEnd hα.1).embed 2 pm)) ∧
      ∀ t, formPart (hu.timeDeriv.fieldPath t -
          hessianEnd P.toPerturbationFamily π (h.1 t) (hu.fieldPath t)) -
        gradientField P.toPerturbationFamily (h.1 t) ρ = K t • formPart v₀ := by
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P.toPerturbationFamily π hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1) (p := fun t => -2 * r * Real.tanh t)
    (q := 0) hd fun j => isBddSmooth_const 0 j
  have hk : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      (toPair (K t • formPart v₀) -
        Real.smoothTransition t • toPair (κ • formPart v₀)) := by
    have h₀ : IsBddFieldPath (solvableOperator_extendedHessianEnd hα.1) fun t =>
        (Real.exp (weightExponent (-s) s t) * (K t - Real.smoothTransition t * κ)) • formPart v₀ :=
      isBddFieldPath_smul hK fun n j => isBddSmooth_const _ j
    convert isBddPairPath_toPair hα.1 h₀ using 1
    funext t
    simp only [map_smul]
    module
  obtain ⟨ρ, pm, pp, u, -, hpm, -, hu, hrow⟩ := exists_formRow_solution_add_gradient hred hα hβ
    hαn hβn hne h hr hB hs hs₂ hs' hwm hwp hgapm hgapp (k := fun t => toPair (K t • formPart v₀))
    (kinf := κ • formPart v₀) hk
  obtain ⟨hb, h₁, h₂, hlim⟩ := exists_weightedVelocities hα.1 hs pm pp hu
  refine ⟨ρ, pm, u, hb, ?_, h₁, h₂, hlim, fun t => toPair_injective ?_⟩
  · rw [hpm]
    exact neg_add_cancel _
  · have h2 := hrow t
    simp only [map_smul, toPair_formPart, linearizedOperator, Prod.snd_sub, Prod.smul_snd] at h2
    simp only [map_sub, map_smul, toPair_formPart, gradientField, LinearMap.coe_mk, AddHom.coe_mk,
      toPair_formField, toPair_hessianEnd, IsBddPairPath.toPair_fieldPath]
    exact Prod.ext (by simp) (by simpa using h2)

include hred hαn hβn hne hr hs hs₂ hs' hwm hwp hgapm hgapp in
/-- **Bumps of fields are values of the derivative** at a reading of the trajectory. -/
theorem exists_tangent_bump (hrs : r ≤ s)
    (hm : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hα.1 r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P.toPerturbationFamily π hβ.1 (-r) r))
    (hv : IsBddPairPath e fun t => Real.exp (weightExponent (-s) s t) •
      ((0 : M → ℍ[ℝ]), vectorField P.toPerturbationFamily π (A t)))
    {m : VelocityModel P.toPerturbationFamily hα.1 r}
    {w : Completion (PairFields e) × VelocityPaths e} (hw : m.Reads A h.1 w)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (v₀ : PairFields e) :
    ∃ d : P.toPerturbationFamily.Element × (Completion (PairFields e) × VelocityPaths e),
      (∀ t, (fderiv ℝ m.map (π, w) d).1 t =
        χ t • (solvableOperator_extendedHessianEnd hα.1).embed 2 v₀) ∧
      (fderiv ℝ m.map (π, w) d).2 = 0 := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα.1
  obtain ⟨K, κ, hKd, hKb, hNb⟩ := exists_bumpPrimitive r s hχ hc
  obtain ⟨ρ, pm, u, hu, hpm, h₁, h₂, hlim, hforms⟩ := exists_formPath hred hα hβ hαn hβn hne h
    hr hs hs₂ hs' hwm hwp hgapm hgapp v₀ hKb
  have hN : IsBddFieldPath hT fun t => Real.exp (weightExponent (-s) s t) •
      ((Real.exp (-weightLog r t) * χ t) • v₀) := by
    simpa only [smul_smul] using isBddFieldPath_smul hNb (fun n j => isBddSmooth_const _ j)
  obtain ⟨g, hg, hgv, hg0, hgf, hgr⟩ := exists_functionPath h hβ.1 hαn hβn hr hrs hm hp hv hu
    h₁ h₂ hN
  obtain ⟨q, hq, hG, hqlim, hf, hf₁, hf₂⟩ :=
    exists_differencePath hr.le hrs hu hg h₁ hgv hlim hg0
  obtain ⟨dz, hz, hpt⟩ := m.exists_tangent hq hG (fun t => rfl) hqlim
  refine ⟨(ρ, (hT.embed 2 pm, dz)), fun t => ?_, ?_⟩
  · refine fderiv_map_fst_bump h hβ.1 hw hq hz hpt (hKd t) (fun y => ?_) ?_
    · rw [hf, hf₁]
      exact form_row_sub formPart (hessianEnd P.toPerturbationFamily π (h.1 y)) (hgf y) (hforms y)
    · rw [hf, hf₁, hf₂]
      exact function_row_sub functionEnd (hessianEnd P.toPerturbationFamily π (h.1 t))
        bracketMap _ _ (hgr t)
  · refine (hw.fderiv_map_snd_eq h hβ.1 ρ pm dz).trans ?_
    rw [hpm, map_zero]

end FarTopology.InstantonClosed

end
