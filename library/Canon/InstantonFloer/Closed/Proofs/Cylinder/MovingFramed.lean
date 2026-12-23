/-
Families of translated moving operators are framed continuously near every point.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingReading
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingBorder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SectionShift

/-!
# Translated families of moving operators

Translating the time moves the frames of a moving equation, so the principal part of a translate
does not depend continuously on the translation in norm.  Translated back, it is the border that
moves: in an order in which evaluations are bounded its vectors move continuously and its
functions are jointly continuous in the translation and the path.  So if the terms of a family of
moving operators have lifts continuous in the parameter, every framing of a translate frames the
nearby translates of nearby members, with continuous solutions.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_isFraming_orientation`: framings.
* `FarTopology.InstantonClosed.Cylinder.exists_borderModel_nhds_movingReading`: the model,
  the late ends moving with the parameter.
* `FarTopology.InstantonClosed.Cylinder.exists_mem_nhds_isContinuousFraming_shift`: translates.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A solution in the weak sense determines its right hand side. -/
theorem IsWeakPath.rhs_unique {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}
    {f f' v : ℝ → H} (hi : DenseRange i) (h : IsWeakPath i A B f v)
    (h' : IsWeakPath i A B f' v) : f = f' := funext fun t => ext_inner_right ℝ fun x =>
  hi.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun φ => by
    linarith [(h φ t).unique (h' φ t)]

/-- A Lipschitz bounded path translated, with a Lipschitz exponent and a bounded multiplier, moves
continuously in the supremum. -/
theorem continuous_of_translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : IsBddSmooth 1 h) (T : ℝ →ᵇ (E →L[ℝ] E)) {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ∀ s t, |φ s - φ t| ≤ L * |s - t|) {Ψ : ℝ → ℝ →ᵇ E}
    (hΨ : ∀ a t, Ψ a t = Real.exp (φ t - φ (t - a)) • T t (h (t - a))) : Continuous Ψ := by
  obtain ⟨C, hC⟩ := hh.exists_bound
  obtain ⟨K, hK0, hK⟩ := hh.exists_norm_sub_le
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hφ 1 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine continuous_iff_continuousAt.2 fun a₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun a => Real.exp (L * |a₀|) *
    ((Real.exp (L * |a - a₀|) - 1) * (‖T‖ * C) + ‖T‖ * (K * |a - a₀|))) (fun a => ?_) ?_
  · have h1 : 0 ≤ Real.exp (L * |a - a₀|) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ L * |a - a₀|)]
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    set z := φ (t - a₀) - φ (t - a)
    have hz : |z| ≤ L * |a - a₀| := (hφ _ _).trans_eq (by ring_nf)
    have he : |Real.exp z - 1| ≤ Real.exp (L * |a - a₀|) - 1 := by
      refine abs_le.2 ⟨?_, by linarith [Real.exp_le_exp.2 ((le_abs_self z).trans hz)]⟩
      nlinarith [Real.add_one_le_exp (-z), Real.exp_pos z, Real.exp_neg z,
        Real.add_one_le_exp (L * |a - a₀|), Real.add_one_le_exp z, neg_abs_le z]
    rw [dist_eq_norm, hΨ, hΨ,
      show φ t - φ (t - a) = (φ t - φ (t - a₀)) + z by ring, Real.exp_add,
      show (Real.exp (φ t - φ (t - a₀)) * Real.exp z) • T t (h (t - a)) -
          Real.exp (φ t - φ (t - a₀)) • T t (h (t - a₀)) = Real.exp (φ t - φ (t - a₀)) •
            ((Real.exp z - 1) • T t (h (t - a)) + T t (h (t - a) - h (t - a₀))) by
        rw [map_sub]; module,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans ((hφ _ _).trans_eq (by ring_nf))))
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (Real.exp_pos _).le
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul he (((T t).le_opNorm _).trans
        (mul_le_mul (T.norm_coe_le_norm t) (hC _) (norm_nonneg _) (norm_nonneg T)))
        (norm_nonneg _) h1
    · refine ((T t).le_opNorm _).trans
        (mul_le_mul (T.norm_coe_le_norm t) ((hK _ _).trans ?_) (norm_nonneg _) (norm_nonneg T))
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

/-- Two equations with one unknown differ in the right hand side by the difference of the
terms. -/
theorem sub_eq_mulOp_of_isWeakPath {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
    {B B' : ℝ →ᵇ (H →L[ℝ] H)} {f f' v : ℝ →ᵇ H} (hi : DenseRange i)
    (h : IsWeakPath i A B f v) (h' : IsWeakPath i A B' f' v) :
    f' - f = mulOp (B' - B) v := BoundedContinuousFunction.ext fun t => by
  rw [BoundedContinuousFunction.sub_apply, congrFun (h'.rhs_unique hi (h.change B')) t,
    mulOp_apply, BoundedContinuousFunction.sub_apply, add_sub_cancel_left]

/-- Lifts of a family of bounded paths give lifts after the rate of a weight is taken off. -/
theorem exists_lifts_sub_rate {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace Z] {ι : H →L[ℝ] H} {B Bn : Z → ℝ →ᵇ (H →L[ℝ] H)} (hBn : Continuous Bn)
    (hl : ∀ z t x, ι (Bn z t x) = B z t (ι x)) {c : ℝ → ℝ} (hc : Continuous c) {C : ℝ}
    (hC : ∀ t, |c t| ≤ C) :
    ∃ B' Bw : Z → ℝ →ᵇ (H →L[ℝ] H), Continuous B' ∧
      (∀ z t, Bw z t = B z t - c t • ContinuousLinearMap.id ℝ H) ∧
      ∀ z t x, ι (B' z t x) = (B z t - c t • ContinuousLinearMap.id ℝ H) (ι x) :=
  ⟨fun z => Bn z - scalePath c hc hC (BoundedContinuousFunction.const ℝ
      (ContinuousLinearMap.id ℝ H)),
    fun z => B z - scalePath c hc hC (BoundedContinuousFunction.const ℝ
      (ContinuousLinearMap.id ℝ H)),
    hBn.sub continuous_const, fun z t => by simp,
    fun z t x => by simp [hl z t x]⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ γ : ℝ}
  (hp : IsEndGap toCompletion (movingHessian e F a) Bp μ)
  (hm : IsEndGap toCompletion (movingHessian e F (-a))
    (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)

include hF hFl hFr hp hm in
/-- **Framings.**  A moving operator with a gap around zero late and one beside zero early has a
framing on the sections of the orientations. -/
theorem IsMovingOperator.exists_isFraming_orientation {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
    (hK : IsZeroOrderPath isConnection_trivial K B) {κ C : ℝ} (hκ : 0 < κ)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => D u) :
    ∃ g : Border (PairPath M) (PairPath M),
      g.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  obtain ⟨hmaps, hker, hcok⟩ := hD.exists_finite_orientation hF hFl hFr hK hκ hKp hKm
    (hp.beside (half_pos hp.pos) (by linarith)) hm
  exact Cylinder.exists_isFraming hlin hmaps hker hcok (fun q hq => isLinearMap_evalForms _ hq)
    fun u _ hq => eq_zero_of_evalForms hq

section Reading

variable (hγ : 0 < γ)

include hF hFl hFr hγ in
/-- **Evaluations of translates** are functionals of the reading, jointly continuous in the
translation and the path. -/
theorem exists_evalForm_movingReading {n : ℕ} (hn : 2 ≤ n) {q : PairPath M → ℝ} {t₀ : ℝ}
    {ℓ : Completion (PairFields e) →L[ℝ] ℝ}
    (hq : ∀ u : smoothPaths M, q u = ℓ ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).embed n (smoothField e u t₀))) :
    ∃ L : ℝ → (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      Continuous (fun p : ℝ × (ℝ →ᵇ Completion (PairFields e)) => L p.1 p.2) ∧
      ∀ (r : ℝ) (u : orientationSubmodule e),
        q (shift r (u : PairPath M)) = L r (movingReading hF hFl hFr hγ n u) := by
  obtain ⟨hr, hr', -, B', -, hB'⟩ := exists_isZeroOrderPath_rootDensity hF hFl hFr
  obtain ⟨Bs, hBs, hl⟩ := hB'.exists_lifts
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hemb : ∀ t u, Bs n t (hT.embed n u) = hT.embed n (mulField _ (hr' t) u) := fun t u =>
    hT.injective_inclusion_pow n (by
      rw [hl n hn, inclusion_pow_embed_self, inclusion_pow_embed_self, hB'.apply_coe])
  refine ⟨fun r => Real.exp (-weightExponent γ 0 (t₀ - r)) •
    (ℓ ∘L Bs n (t₀ - r) ∘L BoundedContinuousFunction.evalCLM ℝ (t₀ - r)), ?_, fun r u => ?_⟩
  · have hφ := (contDiff_weightExponent γ 0).continuous
    have hc : Continuous fun p : ℝ × (ℝ →ᵇ Completion (PairFields e)) => t₀ - p.1 := by fun_prop
    exact (hφ.comp hc).neg.rexp.smul (ℓ.continuous.comp
      (((hBs n hn 0).continuous.comp hc).clm_apply (continuous_eval.comp
        (continuous_snd.prodMk hc))))
  · set v : smoothPaths M := ⟨u, orientationSubmodule_le_smoothPaths u.2⟩
    have hs : smoothField e ⟨shift r (u : PairPath M),
        orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule r u.2)⟩ t₀ =
          smoothField e v (t₀ - r) :=
      toPair_injective (by simp only [toPair_smoothField]; rfl)
    have hv : smoothField e v (t₀ - r) =
        mulField _ (hr' (t₀ - r)) (pathPairFields e F v (t₀ - r)) :=
      FrameFields.ext' (funext fun x => by
        simp [pathPairFields_apply, smul_smul,
          mul_inv_cancel₀ (rootDensity_pos e (F (t₀ - r)) x).ne'])
    refine (hq ⟨shift r (u : PairPath M),
      orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule r u.2)⟩).trans ?_
    show _ = Real.exp (-weightExponent γ 0 (t₀ - r)) •
      ℓ (Bs n (t₀ - r) (movingReading hF hFl hFr hγ n u (t₀ - r)))
    rw [hs, hv, ← hemb, movingReading_apply, map_smul, map_smul, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul]

include hF hFl hFr hγ in
/-- **Translates of a section** move continuously in the reading. -/
theorem continuous_movingReading_shift {n : ℕ} (hn : 2 ≤ n) (f : orientationSubmodule e) :
    Continuous fun r => movingReading hF hFl hFr hγ n
      ⟨shift r (f : PairPath M), shift_mem_orientationSubmodule r f.2⟩ := by
  obtain ⟨hr, hr', B, -, hB, -⟩ := exists_isZeroOrderPath_rootDensity hF hFl hFr
  obtain ⟨Bs, hBs, hl⟩ := hB.exists_lifts
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hemb : ∀ t u, Bs n t (hT.embed n u) = hT.embed n (mulField _ (hr t) u) := fun t u =>
    hT.injective_inclusion_pow n (by
      rw [hl n hn, inclusion_pow_embed_self, inclusion_pow_embed_self, hB.apply_coe])
  obtain ⟨ρ, hρ, hb⟩ : ∃ ρ > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η ρ t) • (f : PairPath M) t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact f.2
  have hfb : IsBddPairPath e fun t => Real.exp (weightExponent γ 0 t) • (f : PairPath M) t :=
    isBddPairPath_exp_smul_of_le le_rfl hρ.le (hb γ hγ)
  have hh := hfb.isBddFieldPath_fieldPath (e := e) isConnection_trivial n 1
  obtain ⟨C, hC⟩ := (hBs n hn 0).exists_bound
  obtain ⟨L, hL⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  refine continuous_of_translated hh
    (BoundedContinuousFunction.ofNormedAddCommGroup (Bs n) (hBs n hn 0).continuous C hC)
    (φ := weightExponent γ 0) (L := L) (fun s t => ?_) fun r t => ?_
  · exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (((contDiff_weightExponent γ 0).differentiable (by simp)) y).hasDerivAt
        |>.hasDerivWithinAt) (fun y _ => hL y) (mem_univ t) (mem_univ s)
  · set v : smoothPaths M := ⟨f, orientationSubmodule_le_smoothPaths f.2⟩
    set w : smoothPaths M := ⟨shift r (f : PairPath M),
      orientationSubmodule_le_smoothPaths (shift_mem_orientationSubmodule r f.2)⟩
    have hfield : hfb.fieldPath (t - r) =
        Real.exp (weightExponent γ 0 (t - r)) • smoothField e v (t - r) :=
      toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_smoothField])
    have hw : pathPairFields e F w t = mulField _ (hr t) (smoothField e v (t - r)) :=
      FrameFields.ext' (funext fun x => by
        rw [pathPairFields_apply, show smoothField e w t = smoothField e v (t - r) from
          toPair_injective (by simp only [toPair_smoothField]; rfl)]
        simp)
    show _ = _ • (Bs n t) (hT.embed n (hfb.fieldPath (t - r)))
    rw [movingReading_apply, hw, hfield, map_smul, map_smul, hemb, smul_smul, ← Real.exp_add,
      sub_add_cancel]

end Reading

variable {Z : Type*} [TopologicalSpace Z] {K : Z → ℝ → End ℝ (PairFields e)}
  {B : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : Z → PairPath M → PairPath M}

include hF hFl hFr hm in
/-- **The reading is a model of the framed operators.**  Near `z₀` the bordered equations are
operators on the closure of the readings, continuous in the parameter, if the lifts of the terms
in the order of the reading are; the late ends may depend on the parameter. -/
theorem exists_borderModel_nhds_movingReading (ha : 0 ≤ a) (hγ : 0 < γ)
    (hD : ∀ z, IsMovingOperator e F (K z) (D z))
    (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B z))
    (hlim : ∀ z, ∃ Bq μq, IsEndGap toCompletion (movingHessian e F a) Bq μq ∧
      ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B z t - Bq‖ ≤ C * Real.exp (-κ * t)) ∧
        ∀ t, t ≤ 0 → ‖B z t - Bm‖ ≤ C * Real.exp (κ * t))
    {n : ℕ} {B' Bw : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB'c : Continuous B')
    (hBw : ∀ z t, Bw z t =
      B z t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (hB' : ∀ z t x, ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (B' z t x) =
      (B z t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
        (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    (hQ : ∀ q ∈ evalForms M, ∃ ℓ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      ∀ u : orientationSubmodule e, q u = ℓ (movingReading hF hFl hFr hγ n u))
    {z₀ : Z} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (D z₀) (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝 z₀, ∃ R : Z →
        (LinearMap.range (movingReading hF hFl hFr hγ n)).topologicalClosure ×
            (Fin g.n → ℝ) →L[ℝ]
          (LinearMap.range (movingReading hF hFl hFr hγ n)).topologicalClosure × (Fin g.m → ℝ),
      ContinuousOn R V ∧ ∀ z ∈ V,
        IsBorderModel (D z) g (closureModel (movingReading hF hFl hFr hγ n)) (R z) := by
  have hmaps : ∀ z, ∀ u ∈ orientationSubmodule e, D z u ∈ orientationSubmodule e := fun z u hu =>
    (exists_movingOrders hF hFl hFr).elim fun As h =>
      (hD z).maps_orientation hF hFl hFr h.1 h.2 (hK z) u hu
  have hiff : ∀ z (u f : orientationSubmodule e), D z u = f ↔ IsWeakPath toCompletion
      (movingOrderHessian e F n) ⇑(B' z) ⇑(movingReading hF hFl hFr hγ n f)
      ⇑(movingReading hF hFl hFr hγ n u) := fun z => by
    obtain ⟨Bq, μq, hq, κ, hκ, C, hKp, hKm⟩ := hlim z
    exact (hD z).movingReading_eq_iff hF hFl hFr hγ (hB' z) (hK z) hκ hKp hKm hq hm
  refine exists_borderModel_nhds_of_model _ (injective_movingReading hF hFl hFr hγ n) hiff
    (fun z f w h => ?_) (continuous_movingOrderHessian e F hF n) hB'c (fun z z' u => ?_) hQ ?_ hg
  · obtain ⟨Bq, μq, hq, κ, hκ, C, hKp, hKm⟩ := hlim z
    obtain ⟨u, -, hu⟩ := (hD z).exists_movingReading_eq hF hFl hFr hγ (hB' z) (hK z) hκ hKp hKm
      hq hm f w h
    exact ⟨u, hu⟩
  · have h := (hiff z u ⟨_, hmaps z u u.2⟩).1 rfl
    have h' := (hiff z' u ⟨_, hmaps z' u u.2⟩).1 rfl
    exact ⟨_, (map_sub _ _ _).trans (sub_eq_mulOp_of_isWeakPath Completion.denseRange_coe h h')⟩
  · obtain ⟨Bq, μq, hq, κ, hκ, C, hKp, hKm⟩ := hlim z₀
    exact finiteDimensional_pathRightHandSides_order hF hFl hFr hγ (hB' z₀) hκ hKp hKm hq hm ha
      (hBw z₀)

include hF hFl hFr hp hm in
/-- **Every framing of a translate stays one nearby**, with continuous solutions, along a family
of moving operators whose terms have lifts continuous in the parameter and converge exponentially
to ends with a gap around zero late and one beside zero early. -/
theorem exists_mem_nhds_isContinuousFraming_shift (ha : 0 ≤ a)
    (hD : ∀ z, IsMovingOperator e F (K z) (D z))
    (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B z))
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t x, ((solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).inclusion ^ n) (Bn z t x) =
          B z t (((solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).inclusion ^ n) x))
    (hlim : ∀ z, ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B z t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B z t - Bm‖ ≤ C * Real.exp (κ * t))
    {x₀ : ℝ × Z} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (fun u => shift x₀.1 (D x₀.2 (shift (-x₀.1) u))) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝 x₀, IsContinuousFraming
      (fun (x : ℝ × Z) u => shift x.1 (D x.2 (shift (-x.1) u)))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  have hγ := hm.pos
  obtain ⟨n, hn, heval⟩ := exists_evalForms_embed (e := e) (isConnection_trivial (M := M))
  obtain ⟨Bn, hBn, hBnl⟩ := hlift n hn
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  obtain ⟨B', Bw, hB'c, hBw, hB'⟩ := exists_lifts_sub_rate hBn hBnl
    (isBddSmooth_deriv_weightExponent γ 0 0).continuous fun t => hCd t
  choose ev L hev using fun q : evalForms M => heval q.1 q.2
  choose Λ hΛc hΛ using fun q : evalForms M =>
    exists_evalForm_movingReading hF hFl hFr hγ hn (hev q)
  have hQ : ∀ q ∈ evalForms M, ∃ ℓ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      ∀ u : orientationSubmodule e, q u = ℓ (movingReading hF hFl hFr hγ n u) := fun q hq =>
    ⟨Λ ⟨q, hq⟩ 0, fun u => by rw [← hΛ ⟨q, hq⟩ 0 u, shift_zero]⟩
  obtain ⟨m, k, ψ, Q, N⟩ := g
  have hψ : ∀ r j, shift r (ψ j) ∈ orientationSubmodule e := fun r j =>
    shift_mem_orientationSubmodule r (hg.1 j)
  have hg₀ : Border.IsFraming
      (⟨m, k, fun j => shift (-x₀.1) (ψ j), fun u => Q (shift x₀.1 u), N⟩ :
        Border (PairPath M) (PairPath M)) (D x₀.2) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
    have h := isFraming_transport_shift (-x₀.1) (D' := D x₀.2)
      (fun u => by simp [shift_shift]) hg
    rwa [neg_neg] at h
  obtain ⟨V, hV, R, hRc, hR⟩ := exists_borderModel_nhds_movingReading hF hFl hFr hm ha hγ hD hK
    (fun z => ⟨Bp, μ, hp, hlim z⟩) hB'c hBw hB' hQ hg₀
  obtain ⟨S, hS, -, hfr, hsolve⟩ := exists_mem_nhds_movingBorder (x₀ := x₀) (M := N)
    (D := fun x : ℝ × Z => D x.2) (Φ := closureModel (movingReading hF hFl hFr hγ n))
    (ψ := fun x j => shift (-x.1) (ψ j)) (Q := fun x u => Q (shift x.1 u)) (R := fun x => R x.2)
    (Q0 := evalForms M) (continuous_snd.continuousAt.preimage_mem_nhds hV)
    (hRc.comp continuous_snd.continuousOn fun x hx => hx) (fun x hx => hR _ hx)
    (fun x j => hψ _ j)
    (fun j => ((continuous_movingReading_shift hF hFl hFr hγ hn ⟨ψ j, hg.1 j⟩).comp
      continuous_fst.neg).subtype_mk fun x => (closureModel (movingReading hF hFl hFr hγ n) ⟨_, hψ (-x.1) j⟩).2)
    (fun x i => comp_shift_mem_evalForms x.1 (hg.2.1 i))
    (L := fun x => ContinuousLinearMap.pi fun i => Λ ⟨_, hg.2.1 i⟩ x.1 ∘L (LinearMap.range (movingReading hF hFl hFr hγ n)).topologicalClosure.subtypeL)
    (continuous_pi fun i => (hΛc ⟨_, hg.2.1 i⟩).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun x u => funext fun i => hΛ ⟨_, hg.2.1 i⟩ x.1 u)
  have hframe : ∀ x ∈ S, Border.IsFraming (⟨m, k, ψ, Q, N⟩ : Border (PairPath M) (PairPath M))
      (fun u => shift x.1 (D x.2 (shift (-x.1) u))) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := fun x hx => by
    have h := isFraming_transport_shift x.1 (D' := fun u => shift x.1 (D x.2 (shift (-x.1) u)))
      (fun u => by simp [shift_shift]) (hfr x hx)
    simpa [SingularInstanton.Border.transport, shift_shift] using h
  refine ⟨S, hS, hframe, fun f hf y => ?_⟩
  obtain ⟨v, p, hv, hp', hval⟩ := hsolve
    (fun x => ⟨shift (-x.1) f, shift_mem_orientationSubmodule _ hf⟩) y
    (((continuous_movingReading_shift hF hFl hFr hγ hn ⟨f, hf⟩).comp
      continuous_fst.neg).subtype_mk fun x =>
        (closureModel (movingReading hF hFl hFr hγ n) ⟨_, shift_mem_orientationSubmodule (-x.1) hf⟩).2).continuousOn
  have key : ∀ x ∈ S, ∃ u : orientationSubmodule e, closureModel (movingReading hF hFl hFr hγ n) u = v x ∧
      Border.solve (fun u => shift x.1 (D x.2 (shift (-x.1) u)))
        (orientationSubmodule e : Set (PairPath M)) ψ Q N (f, y) =
          (shift x.1 (u : PairPath M), p x) := fun x hx => by
    obtain ⟨u, hu, hsu⟩ := hval x hx
    refine ⟨u, hu, Border.solve_eq ((hframe x hx).2.2.2.2 f hf y)
      ⟨shift_mem_orientationSubmodule _ u.2, ?_⟩⟩
    have h := (Border.solve_spec ((hfr x hx).2.2.2.2 _
      (shift_mem_orientationSubmodule (-x.1) hf) y).exists).2
    simp only [Border.ψ, Border.Q, Border.M] at h
    rw [hsu, Border.extend, Prod.mk.injEq] at h
    have h1 := congrArg (shiftEquiv M x.1) h.1
    simp only [map_add, map_sum, map_smul, shiftEquiv_apply, shift_shift, add_neg_cancel,
      shift_zero] at h1
    simp only [Border.extend, shift_shift, neg_add_cancel, shift_zero, Prod.mk.injEq]
    exact ⟨h1, h.2⟩
  refine ⟨hp'.congr fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨u, -, hu⟩ := key x hx
    exact congrArg Prod.snd hu
  · refine (((hΛc ⟨q, hq⟩).comp_continuousOn (continuous_fst.continuousOn.prodMk
      (continuous_subtype_val.comp_continuousOn hv))) :).congr fun x hx => ?_
    obtain ⟨u, huv, hu⟩ := key x hx
    simp only [Function.comp_apply, ← huv, coe_closureModel]
    exact (congrArg q (congrArg Prod.fst hu)).trans (hΛ ⟨q, hq⟩ x.1 u)

end FarTopology.InstantonClosed.Cylinder

end
