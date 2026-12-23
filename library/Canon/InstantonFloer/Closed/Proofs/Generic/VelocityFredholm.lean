/-
The derivative of the model map at a trajectory is Fredholm.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityZero
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic
import Canon.Lemmas.SpectralFlow.RegularScale.Fredholm

/-!
# The Fredholm property of the model map

At a point which reads a trajectory between non-degenerate critical points the derivative of the
model map in the point is triangular.  The row of paths is the equation of the weighted velocity,
whose ends have no kernel for small weights, and a term through the primitive which vanishes at
both ends, so compact; the row of the early end is the identity plus a compact term, without
kernel.  So the derivative is Fredholm.

## Main results

* `FarTopology.InstantonClosed.VelocityModel.Reads.bijective_startPart`: the early end.
* `FarTopology.InstantonClosed.exists_derivative_isFredholm`: the derivative is Fredholm.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

universe v

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {N : E × H → H} (hN : ContDiff ℝ ∞ N)
  (hNb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k N x‖ ≤ C)
  (Λ : H →L[ℝ] H →L[ℝ] H) (q : E) (y : ℝ →ᵇ H)

include hN hNb

/-- The derivative of a field along a bounded path, with a bilinear term, is a bounded path of
operators. -/
theorem exists_fieldDerivPath : ∃ L : ℝ →ᵇ (H →L[ℝ] H),
    ∀ t v, L t v = fderiv ℝ N (q, y t) (0, v) + Λ (y t) v := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hNb 0 (max ‖q‖ ‖y‖)
  have hc : Continuous fun t => (fderiv ℝ N (q, y t)).comp (ContinuousLinearMap.inr ℝ E H) +
      Λ (y t) :=
    (((hN.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk y.continuous)).clm_comp continuous_const).add
        (Λ.continuous.comp y.continuous)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc (C + ‖Λ‖ * ‖y‖) fun t => ?_,
    fun t v => rfl⟩
  have h1 := hC (q, y t) (max_le_max le_rfl (y.norm_coe_le_norm t))
  rw [norm_iteratedFDeriv_zero] at h1
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans h1))
    (Λ.le_opNorm_of_le (y.norm_coe_le_norm t)))

/-- The second derivative of a field along a bounded path against a path which vanishes at both
ends, with a bilinear term, is a bounded path of operators which does so too. -/
theorem exists_fieldHessianPath (v : ℝ →ᵇ H) (hvb : Tendsto v atBot (𝓝 0))
    (hvt : Tendsto v atTop (𝓝 0)) : ∃ k : ℝ →ᵇ (H →L[ℝ] H),
      (∀ t u, k t u = -(fderiv ℝ (fderiv ℝ N) (q, y t) (0, u) (0, v t) + Λ u (v t))) ∧
      ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖k t‖ ≤ η := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hNb 1 (max ‖q‖ ‖y‖)
  set f := fun t => -(((fderiv ℝ (fderiv ℝ N) (q, y t)).comp
      (ContinuousLinearMap.inr ℝ E H)).flip (0, v t) + Λ.flip (v t)) with hf
  have hfc : Continuous f := by
    have h2 : Continuous fun t => fderiv ℝ (fderiv ℝ N) (q, y t) :=
      ((hN.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).comp
        (continuous_const.prodMk y.continuous)
    exact ((((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp
      (h2.clm_comp continuous_const)).clm_apply
        (continuous_const.prodMk v.continuous)).add (Λ.flip.continuous.comp v.continuous)).neg
  have hC0 : ∀ t, ‖f t‖ ≤ (C + ‖Λ.flip‖) * ‖v t‖ := fun t => by
    have h1 := hC (q, y t) (max_le_max le_rfl (y.norm_coe_le_norm t))
    rw [norm_iteratedFDeriv_one] at h1
    rw [hf, norm_neg, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (Λ.flip.le_opNorm _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans h1)) (norm_nonneg _)
  have hnn : 0 ≤ C + ‖Λ.flip‖ := add_nonneg
    ((norm_nonneg _).trans (hC (q, y 0) (max_le_max le_rfl (y.norm_coe_le_norm 0)))) (norm_nonneg _)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hfc ((C + ‖Λ.flip‖) * ‖v‖)
    fun t => (hC0 t).trans (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) hnn),
    fun t u => rfl, fun η hη => ?_⟩
  have h0 : ∀ l : Filter ℝ, Tendsto v l (𝓝 0) → ∀ᶠ t in l, ‖f t‖ ≤ η := fun l hl => by
    have h1 : Tendsto (fun t => (C + ‖Λ.flip‖) * ‖v t‖) l (𝓝 0) := by
      simpa using hl.norm.const_mul (C + ‖Λ.flip‖)
    filter_upwards [h1.eventually (Iio_mem_nhds hη)] with t ht using (hC0 t).trans ht.le
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h0 _ hvt)
  obtain ⟨b, hb⟩ := eventually_atBot.1 (h0 _ hvb)
  refine ⟨max |a| |b|, fun t ht => ?_⟩
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h] at ht
    exact hb t (by linarith [le_max_right |a| |b|, neg_abs_le b])
  · rw [abs_of_nonneg h] at ht
    exact ha t (by linarith [le_max_left |a| |b|, le_abs_self a])

omit hN hNb in
/-- An exponential bound of the distance gives the limit. -/
theorem tendsto_of_rate_le {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {a : X} {κ C : ℝ}
    {l : Filter ℝ} (hκ : 0 < κ) (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (h : ∀ᶠ t in l, ‖f t - a‖ ≤ C * Real.exp (-κ * |t|)) : Tendsto f l (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h
    (by simpa using ((Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C)))

omit hN hNb in
/-- Operators in an order and in order zero which agree on fields commute with the inclusion. -/
theorem inclusion_pow_apply_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} (hT : SolvableOperator T) {n : ℕ}
    {L L₀ : Completion S →L[ℝ] Completion S} {K : S → S}
    (hL : ∀ u, L (hT.embed n u) = hT.embed n (K u))
    (h₀ : ∀ u : S, L₀ u = (K u : Completion S)) (x : Completion S) :
    (hT.inclusion ^ n) (L x) = L₀ ((hT.inclusion ^ n) x) := by
  have h : ∀ v : S, (hT.inclusion ^ n) (hT.embed n v) = (v : Completion S) := fun v => by
    simpa [hT.embed_zero] using hT.inclusion_pow_embed 0 n v
  induction x using (hT.denseRange_embed n).induction_on with
  | hp =>
    exact isClosed_eq ((hT.inclusion ^ n).continuous.comp L.continuous)
      (L₀.continuous.comp (hT.inclusion ^ n).continuous)
  | ih u => rw [hL, h, h, h₀]

omit hN hNb in
/-- The derivative of the row of paths regrouped. -/
theorem velocity_row_regroup {X : Type*} [AddCommGroup X] (a b c d g h : X) :
    a + b - (c + d) - (g + h) = a + (b - (d + h)) + -(c + g) := by
  abel

omit hN hNb in
/-- The three finiteness properties of a Fredholm operator. -/
theorem finiteness_of_isFredholm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : X →L[ℝ] Y} (h : u.IsFredholm) :
    FiniteDimensional ℝ u.ker ∧ IsClosed (u.range : Set Y) ∧ FiniteDimensional ℝ (Y ⧸ u.range) :=
  ⟨h.finite_ker, h.isClosed_range, h.finite_coker⟩

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [ConnectedSpace M] in
/-- An end without kernel gives the shifted equation a Green operator. -/
theorem exists_isEndOperator_velocityEnd {A₀ c : Form M} (hA₀ : IsConnection A₀)
    (hc : IsConnection c) (hnd : IsNondegenerate P π c) {p q : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc p q)) (σ : ℝ) :
    ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u =
        ((extendedHessianEnd hA₀ u - shiftedHessianEnd P π hc p q u : PairFields e) :
          Completion (PairFields e))) ∧
      ∃ G, IsEndOperator toCompletion
        (-(toCompletion ∘ₗ (extendedHessianEnd (e := e) hA₀ + σ • LinearMap.id)))
        (Bc + σ • ContinuousLinearMap.id ℝ _) G := by
  obtain ⟨Bc, hBc, hBs, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hA₀ hc hnd p q hinj
  set B₁ := Bc + σ • ContinuousLinearMap.id ℝ (Completion (PairFields e))
  have hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫ := fun x y => by
    simp only [B₁, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hBs]
  set A₁ : PairFields e →ₗ[ℝ] Completion (PairFields e) :=
    -(toCompletion ∘ₗ (extendedHessianEnd (e := e) hA₀ + σ • LinearMap.id)) +
      B₁.toLinearMap ∘ₗ toCompletion with hA₁
  have hAe₁ : ∀ k, A₁ (ev k) = lam k • b k := fun k => by
    rw [hA₁, ← hAe k]
    simp only [B₁, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, hb]
    abel
  have hsymm : ∀ φ ψ, ⟪A₁ φ, toCompletion ψ⟫ = ⟪toCompletion φ, A₁ ψ⟫ := fun φ ψ => by
    simp only [hA₁, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe, inner_add_left,
      inner_add_right, inner_neg_left, inner_neg_right, hB₁, map_add, map_smul,
      real_inner_smul_left, real_inner_smul_right, toCompletion_apply, Completion.inner_coe,
      isSymmetric_extendedHessianEnd hA₀ φ ψ]
  obtain ⟨G, hG⟩ := exists_isEndOperator_diagonal (b := b) hb hAe₁ hsymm hne hfin
  exact ⟨Bc, hBc, G, IsEndOperator.absorb (B₁ := B₁) hB₁ (by rwa [sub_self])⟩

/-- The equation of the weighted velocity in order zero is Fredholm where its ends have no
kernel. -/
theorem exists_isFredholm_velocityEquation {hα : IsConnection α} (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) (h : IsFlowLine P π α β A) (r : ℝ)
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r)) (σ : ℝ)
    {G : VelocityPaths e →L[ℝ] VelocityPaths e} (hG : IsEndOperator toCompletion
      (-(toCompletion ∘ₗ (extendedHessianEnd (e := e) hα + σ • LinearMap.id))) 0 G) :
    ∃ B, IsZeroOrderPath hα (velocityTerm P π hα h.1 (fun t => -(r * Real.tanh t))
        fun t => r * Real.tanh t) B ∧
      (equationMap G (B + BoundedContinuousFunction.const ℝ
        (σ • ContinuousLinearMap.id ℝ (Completion (PairFields e))))).IsFredholm := by
  obtain ⟨B, hB, -, κ, hκ, C, hlp, hlm⟩ := exists_reflectionTerm h hα hβ r
  obtain ⟨Bp, hBp, Gp, hGp⟩ := exists_isEndOperator_velocityEnd hα hβ hβn hp σ
  obtain ⟨Bm, hBm, Gm, hGm⟩ := exists_isEndOperator_velocityEnd hα hα hαn hm σ
  exact ⟨B, hB, isFredholm_equationMap hG _ hGp hGm
    ((tendsto_of_rate_le hκ tendsto_abs_atTop_atTop
      ((eventually_ge_atTop 0).mono fun t ht => hlp Bp hBp t ht)).add_const _)
    ((tendsto_of_rate_le hκ tendsto_abs_atBot_atTop
      ((eventually_le_atBot 0).mono fun t ht => hlm Bm hBm t ht)).add_const _)⟩

namespace VelocityModel

variable {r : ℝ} {hα : IsConnection α} {m : VelocityModel P hα r}
  {w : Completion (PairFields e) × VelocityPaths e}

omit [ConnectedSpace M] in
/-- The term of the weighted velocity on fields. -/
theorem velocityShift_sub_embed {hA : ∀ t, IsConnection (A t)} (r σ t : ℝ) (u : PairFields e) :
    velocityShift hα r σ t ((solvableOperator_extendedHessianEnd hα).embed 2 u) -
        (solvableOperator_extendedHessianEnd hα).embed 2
          (hessianEnd P π (hA t) u - extendedHessianEnd hα u) =
      (solvableOperator_extendedHessianEnd hα).embed 2
        (velocityTerm P π hα hA (fun t => -(r * Real.tanh t)) (fun t => r * Real.tanh t) t u +
          σ • u) := by
  rw [velocityShift_apply, formMap_embed]
  simp only [← map_smul, ← map_sub, ← map_add]
  refine congrArg _ ?_
  simp only [velocityTerm, functionEnd, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_smul]
  module

omit [ConnectedSpace M] in
/-- The part of the derivative in the velocity: it is a lift of the term of order zero of the
equation with the reflection, shifted. -/
theorem Reads.exists_velocityPart {hA : ∀ t, IsConnection (A t)} (hw : m.Reads A hA w)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hα (velocityTerm P π hα hA (fun t => -(r * Real.tanh t))
      fun t => r * Real.tanh t) B) :
    ∃ N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t v, N t v = velocityShift hα r m.σ t v -
        (fderiv ℝ m.field (π, w.1 + m.primitive (m.green w.2) t) (0, v) +
          m.gauge (w.1 + m.primitive (m.green w.2) t) v)) ∧
      ∀ t x, ((solvableOperator_extendedHessianEnd hα).inclusion ^ 2) (N t x) =
        (B t + m.σ • ContinuousLinearMap.id ℝ (Completion (PairFields e)) :
          Completion (PairFields e) →L[ℝ] Completion (PairFields e))
          (((solvableOperator_extendedHessianEnd hα).inclusion ^ 2) x) := by
  obtain ⟨L, hL⟩ := exists_fieldDerivPath m.contDiff_field m.bound_field m.gauge π
    (BoundedContinuousFunction.const ℝ w.1 + m.primitive (m.green w.2))
  refine ⟨velocityShift hα r m.σ - L, fun t v => congrArg (velocityShift hα r m.σ t v - ·) (hL t v),
    fun t => inclusion_pow_apply_eq _ (K := fun u =>
      velocityTerm P π hα hA (fun t => -(r * Real.tanh t)) (fun t => r * Real.tanh t) t u +
        m.σ • u) (fun u => ?_) fun u => ?_⟩
  · refine (congrArg (velocityShift hα r m.σ t _ - ·) (hL t _)).trans ?_
    rw [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply, hw.point t, m.fderiv_field_form,
      show hessianEnd P π (hα.add ((hA t).sub hα)) u = hessianEnd P π (hA t) u from
        toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])]
    exact velocityShift_sub_embed r m.σ t u
  · rw [add_apply, hB.apply_coe, Completion.coe_add, Completion.coe_smul]
    rfl

omit [ConnectedSpace M] in
/-- The part of the derivative through the primitive is compact at a reading. -/
theorem Reads.exists_bracketPart (hr : 0 < r) {hA : ∀ t, IsConnection (A t)}
    (hw : m.Reads A hA w) :
    ∃ k : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t v, k t v = -(fderiv ℝ (fderiv ℝ m.field) (π, w.1 + m.primitive (m.green w.2) t) (0, v)
          (0, m.green w.2 t) + m.gauge v (m.green w.2 t))) ∧
      IsCompactOperator (mulOp k ∘L (m.primitive ∘L m.green)) := by
  obtain ⟨k, hk, hk0⟩ := exists_fieldHessianPath m.contDiff_field m.bound_field m.gauge π
    (BoundedContinuousFunction.const ℝ w.1 + m.primitive (m.green w.2)) (m.green w.2)
    hw.tendsto_atBot hw.tendsto_atTop
  exact ⟨k, fun t v => hk t v, isCompactOperator_mulOp_comp (exists_low_comp_weightedPrimitive
    (continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).neg.exp).continuousAt)
    (integrable_exp_neg_weightLog hr) (abs_exp_neg_weightLog_le hr.le) m.primitive_apply
    m.isEndOperator.exists_low) _ hk0⟩

omit [ConnectedSpace M] in
/-- The terms of order zero of the row of the early end at `α`, in order zero. -/
theorem inclusion_pow_startTerm {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBc : ∀ u : PairFields e, Bc u =
      ((extendedHessianEnd hα u - shiftedHessianEnd P π hα (2 * r) 0 u : PairFields e) :
        Completion (PairFields e))) (x : Completion (PairFields e)) :
    ((solvableOperator_extendedHessianEnd hα).inclusion ^ 2)
        (((solvableOperator_extendedHessianEnd (e := e) hα).shiftConst + 2 * r) • x -
          (2 * r) • formMap hα x + fderiv ℝ m.field (π, 0) (0, x)) =
      (solvableOperator_extendedHessianEnd (e := e) hα).shiftConst •
          ((solvableOperator_extendedHessianEnd hα).inclusion ^ 2) x -
        Bc (((solvableOperator_extendedHessianEnd hα).inclusion ^ 2) x) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  refine inclusion_pow_apply_eq hT
    (L := (hT.shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ - (2 * r) • formMap hα +
      (fderiv ℝ m.field (π, 0)).comp (ContinuousLinearMap.inr ℝ P.Element _))
    (L₀ := hT.shiftConst • ContinuousLinearMap.id ℝ _ - Bc)
    (K := fun u => hT.shiftConst • u -
      (extendedHessianEnd hα u - shiftedHessianEnd P π hα (2 * r) 0 u))
    (fun u => ?_) (fun u => ?_) x
  · have hd := m.fderiv_field_form π (α - α) (hα.sub hα) u
    rw [show formField e (α - α) (hα.sub hα) = 0 from
        toPair_injective (by rw [toPair_formField, map_zero, sub_self]; rfl), map_zero, map_zero,
      zero_apply, add_zero,
      show hessianEnd P π (hα.add (hα.sub hα)) u = hessianEnd P π hα u from
        toPair_injective (by rw [toPair_hessianEnd, toPair_hessianEnd, add_sub_cancel])] at hd
    show (hT.shiftConst + 2 * r) • hT.embed 2 u - (2 * r) • formMap hα (hT.embed 2 u) +
        fderiv ℝ m.field (π, 0) (0, hT.embed 2 u) = _
    rw [hd, formMap_embed, ← map_smul, ← map_smul, ← map_sub, ← map_add]
    refine congrArg _ ?_
    simp only [shiftedHessianEnd, functionEnd, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, Module.End.one_apply, zero_smul]
    module
  · show hT.shiftConst • (u : Completion (PairFields e)) - Bc u = _
    rw [hBc, ← Completion.coe_smul, ← Completion.coe_sub]

omit [ConnectedSpace M] in
/-- A point of order zero killed by the row of the early end, against the extended Hessian at any
connection, vanishes. -/
theorem eq_zero_of_startRow {A₀ c : Form M} (hA₀ : IsConnection A₀) {hc : IsConnection c}
    (hnd : IsNondegenerate P π c) {p q : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc p q))
    {x : Completion (PairFields e)}
    (h0 : ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u =
        ((extendedHessianEnd hA₀ u - shiftedHessianEnd P π hc p q u : PairFields e) :
          Completion (PairFields e))) →
      x + (solvableOperator_extendedHessianEnd hA₀).inclusion
        ((solvableOperator_extendedHessianEnd (e := e) hA₀).shiftConst • x - Bc x) = 0) :
    x = 0 := by
  obtain ⟨Bc, hBc, hBs, ι, b, ev, lam, hb, hAe, hne, -⟩ :=
    exists_shiftedEnd P π hA₀ hc hnd p q hinj
  refine b.repr.map_eq_zero_iff.1 (lp.ext (funext fun k => ?_))
  rw [HilbertBasis.repr_apply_apply, real_inner_comm]
  have h1 := congrArg (fun u : Completion (PairFields e) =>
    ⟪u, (((solvableOperator_extendedHessianEnd hA₀).shiftEquiv (ev k) : PairFields e) :
      Completion (PairFields e))⟫) (h0 Bc hBc)
  rw [inner_add_left, inner_inclusion_shiftEquiv, SolvableOperator.shiftEquiv_apply,
    Completion.coe_sub, Completion.coe_smul, inner_sub_right, inner_sub_left, inner_zero_left,
    real_inner_smul_left, real_inner_smul_right, hBs] at h1
  have h2 := congrArg (fun u => ⟪x, u⟫) (hAe k)
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, inner_add_right, inner_neg_right,
    real_inner_smul_right, toCompletion_apply, ← hb k] at h2
  rw [← hb k, toCompletion_apply]
  refine (mul_eq_zero.1 ?_).resolve_left (hne k)
  linarith

omit [ConnectedSpace M] in
/-- **The row of the early end is bijective** at a reading of a trajectory from `α`. -/
theorem Reads.bijective_startPart (h : IsFlowLine P π α β A) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α)
    (hinj : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (hw : m.Reads A h.1 w) :
    ∃ D₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e), Function.Bijective D₂ ∧
      ∀ x z, (fderiv ℝ m.map (π, w) (0, (x, z))).2 = D₂ x := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  have hx : w.1 = 0 := by
    rw [hw.fst_eq h hα hβ, show formField e (α - α) (hα.sub hα) = 0 from
      toPair_injective (by rw [toPair_formField, map_zero, sub_self]; rfl), map_zero]
  obtain ⟨x₁, z₁⟩ := w
  subst hx
  set K : Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
    (hT.shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ - (2 * r) • formMap hα +
      (fderiv ℝ m.field (π, 0)).comp (ContinuousLinearMap.inr ℝ P.Element _)
  set D₂ := ((ContinuousLinearEquiv.refl ℝ (Completion (PairFields e)) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)) + hT.inclusion ∘L K)
  refine ⟨D₂, SpectralFlow.CompactResolvent.bijective_add_of_isCompactOperator _
    (hT.isCompactOperator_inclusion.comp_clm K) ?_, fun x z => ?_⟩
  swap
  · rw [m.fderiv_map_snd]
    rfl
  refine (injective_iff_map_eq_zero _).2 fun x hx0 => hT.injective_inclusion_pow 2 ?_
  rw [map_zero]
  refine eq_zero_of_startRow hα hαn hinj fun Bc hBc => ?_
  have hh : (hT.inclusion ^ 2) x + hT.inclusion ((hT.inclusion ^ 2) (K x)) = 0 := by
    rw [show hT.inclusion ((hT.inclusion ^ 2) (K x)) = (hT.inclusion ^ 2) (hT.inclusion (K x)) from
      congrArg (fun L : _ →L[ℝ] _ => L (K x)) (Commute.self_pow hT.inclusion 2).eq,
      ← map_add, show x + hT.inclusion (K x) = 0 from hx0, map_zero]
  rw [← inclusion_pow_startTerm (m := m) hBc]
  exact hh

omit [ConnectedSpace M] in
/-- The row of paths of the derivative in the second coordinate. -/
theorem fderiv_map_fst_zero (m : VelocityModel P hα r) (x : Completion (PairFields e))
    (z v : VelocityPaths e)
    {N k : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t u, N t u = velocityShift hα r m.σ t u -
      (fderiv ℝ m.field (π, x + m.primitive (m.green z) t) (0, u) +
        m.gauge (x + m.primitive (m.green z) t) u))
    (hk : ∀ t u, k t u = -(fderiv ℝ (fderiv ℝ m.field) (π, x + m.primitive (m.green z) t) (0, u)
        (0, m.green z t) + m.gauge u (m.green z t))) :
    (fderiv ℝ m.map (π, (x, z)) (0, (0, v))).1 =
      (equationMap m.green N + mulOp k ∘L (m.primitive ∘L m.green)) v :=
  BoundedContinuousFunction.ext fun t => ((m.fderiv_map_fst π x z 0 0 v t).trans (by
    simp only [zero_add]
    exact velocity_row_regroup (v t) (velocityShift hα r m.σ t (m.green v t)) _ _ _ _)).trans
      (congrArg₂ (fun p q => v t + p + q) (hN t (m.green v t))
        (hk t (m.primitive (m.green v) t))).symm

omit [ConnectedSpace M] in
/-- The derivative at a reading is Fredholm once the diagonal is. -/
theorem Reads.isFredholm_fderiv (hr : 0 < r) {hA : ∀ t, IsConnection (A t)}
    (hw : m.Reads A hA w)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hα (velocityTerm P π hα hA (fun t => -(r * Real.tanh t))
      fun t => r * Real.tanh t) B)
    (hF0 : (equationMap m.green (B + BoundedContinuousFunction.const ℝ
      (m.σ • ContinuousLinearMap.id ℝ (Completion (PairFields e))))).IsFredholm)
    {D₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hD₂ : Function.Bijective D₂)
    (hsnd : ∀ x z, (fderiv ℝ m.map (π, w) (0, (x, z))).2 = D₂ x) :
    ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ P.Element
      (Completion (PairFields e) × VelocityPaths e))).IsFredholm := by
  obtain ⟨N, hN, hNB⟩ := hw.exists_velocityPart hB
  obtain ⟨k, hk, hkc⟩ := hw.exists_bracketPart (π := π) hr
  obtain ⟨x, z⟩ := w
  exact isFredholm_of_triangular (D₂ := D₂)
    (fun v => Prod.ext (fderiv_map_fst_zero m x z v hN hk) ((hsnd 0 v).trans (map_zero D₂)))
    (fun x' z' => hsnd x' z')
    (FloerAnalysis.isFredholm_add_compact (isFredholm_equationMap_of_inclusion
      (solvableOperator_extendedHessianEnd hα) (n := 2) m.isEndOperator (B' := N)
      (fun t x => hNB t x) hF0) hkc).1 hD₂

/-- The derivative at a reading is Fredholm where the ends have no kernel. -/
theorem Reads.isFredholm_fderiv_of_injective (hr : 0 < r) (h : IsFlowLine P π α β A)
    (hβ : IsConnection β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (h₂ : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (hm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hp : Function.Injective (shiftedHessianEnd P π hβ (-r) r)) (hw : m.Reads A h.1 w) :
    ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ P.Element
      (Completion (PairFields e) × VelocityPaths e))).IsFredholm := by
  obtain ⟨B, hB, hF0⟩ :=
    exists_isFredholm_velocityEquation hβ hαn hβn h r hm hp m.σ m.isEndOperator
  obtain ⟨D₂, hD₂, hsnd⟩ := hw.bijective_startPart h hβ hαn h₂
  exact hw.isFredholm_fderiv hr hB hF0 hD₂ hsnd

end VelocityModel

omit [ConnectedSpace M] in
/-- For small weights the ends of the derivative have no kernel. -/
theorem exists_injective_velocityEnds (hα : IsConnection α) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) : ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      Function.Injective (shiftedHessianEnd P π hα (2 * r) 0) ∧
      Function.Injective (shiftedHessianEnd P π hα r (-r)) ∧
      Function.Injective (shiftedHessianEnd P π hβ (-r) r) := by
  obtain ⟨μ, hμ, hiα⟩ := exists_injective_shiftedHessianEnd hα hαn
  obtain ⟨ν, hν, hiβ⟩ := exists_injective_shiftedHessianEnd hβ hβn
  refine ⟨min (μ / 2) ν, lt_min (half_pos hμ) hν, fun r hr hr₀ => ?_⟩
  rw [lt_min_iff] at hr₀
  exact ⟨hiα (2 * r) 0 (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
      (by rwa [abs_zero]),
    hiα r (-r) hr.ne' (by rw [abs_of_pos hr]; linarith)
      (by rw [abs_neg, abs_of_pos hr]; linarith),
    hiβ (-r) r (neg_ne_zero.2 hr.ne') (by rw [abs_neg, abs_of_pos hr]; exact hr₀.2)
      (by rw [abs_of_pos hr]; exact hr₀.2)⟩

/-- **The derivative of the model map at a trajectory is Fredholm** for small weights. -/
theorem exists_derivative_isFredholm (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) (h : IsFlowLine P π α β A) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ (m : VelocityModel P hα.1 r) w, m.Reads A h.1 w →
      FiniteDimensional ℝ ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).ker ∧
      IsClosed (((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range :
        Set (VelocityPaths e × Completion (PairFields e))) ∧
      FiniteDimensional ℝ ((VelocityPaths e × Completion (PairFields e)) ⧸
        ((fderiv ℝ m.map (π, w)).comp (ContinuousLinearMap.inr ℝ _ _)).range) :=
  (exists_injective_velocityEnds hα.1 hβ.1 hαn hβn).imp fun _ h₀ => ⟨h₀.1, fun r hr hr' _ _ hw =>
    finiteness_of_isFredholm (hw.isFredholm_fderiv_of_injective hr h hβ.1 hαn hβn
      (h₀.2 r hr hr').1 (h₀.2 r hr hr').2.1 (h₀.2 r hr hr').2.2)⟩

end FarTopology.InstantonClosed

end
