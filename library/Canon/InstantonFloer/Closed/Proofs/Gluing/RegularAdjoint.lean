/-
The adjoint equation along a regular trajectory of index one, up to one test path.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceDynamics
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex

/-!
# The adjoint equation along a regular trajectory

Along a regular trajectory `Z` of index one between points with injective Hessians the linearised
operator is onto the bounded paths, so has bounded solutions with a linear bound, and its kernel
on sections is the line of the velocity.  So the adjoint equation `u' + L u = g` has a decaying
solution for every smooth `g` with compact support orthogonal to the velocity, and by duality the
integral of the norm of the form of `u` is at most that bound times the integral of that of `g`.
A bump times the velocity absorbs the component along the velocity.

* `FarTopology.InstantonClosed.exists_adjointSolution_orthogonal_sections`: existence
  orthogonally to the kernel, and `exists_adjointSolution` along a trajectory of index one.
* `FarTopology.InstantonClosed.integral_formProj_le_of_solvable`: duality.
* `FarTopology.InstantonClosed.exists_adjoint_bound`: the adjoint solutions asked for uniqueness.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}

/-- Solvable for every bounded right hand side means solvable with a linear bound. -/
theorem exists_bound_of_rightHandSides_eq_top (h : rightHandSides i A B = ⊤) :
    ∃ C, 0 ≤ C ∧ ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A B f v ∧ ‖v‖ ≤ C * ‖f‖ := by
  set G := weakGraph i (fun _ => A) B
  have : CompleteSpace G :=
    (isClosed_weakGraph (A := fun _ => A) (fun _ => continuous_const) B).completeSpace_coe
  set π₁ : G →L[ℝ] (ℝ →ᵇ H) := ContinuousLinearMap.fst ℝ _ _ ∘L G.subtypeL
  obtain ⟨C, hC, hpre⟩ := π₁.exists_preimage_norm_le fun f => by
    obtain ⟨v, hv⟩ : f ∈ rightHandSides i A B := h ▸ Submodule.mem_top
    exact ⟨⟨(f, v), hv⟩, rfl⟩
  refine ⟨C, hC.le, fun f => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hpre f
  exact ⟨x.1.2, x.2, (norm_snd_le x.1).trans hx⟩

omit [CompleteSpace H] in
/-- Tested against a differentiable path of test vectors a weak solution is differentiable. -/
theorem hasDerivAt_inner_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] H) {v : ℝ → H} {q : ℝ → E} {q' : E} {d t : ℝ} (hv : ContinuousAt v t)
    (hd : HasDerivAt (fun s => ⟪v s, L (q t)⟫) d t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => ⟪v s, L (q s)⟫) (d + ⟪v t, L q'⟫) t := by
  have h2 : HasDerivAt (fun s => ⟪v s, L (q s) - L (q t)⟫) ⟪v t, L q'⟫ t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hv.tendsto.mono_left nhdsWithin_le_nhds).inner
      ((L.continuous.tendsto q').comp (hasDerivAt_iff_tendsto_slope.1 hq))).congr fun s => ?_
    simp [slope_def_module, inner_smul_right, map_sub]
  exact (hd.add h2).congr_of_eventuallyEq (.of_forall fun s => by simp [inner_sub_right])

/-- The square of the norm over the smoothed norm has almost the integral of the norm. -/
theorem integral_norm_sub_le {X : Type*} [NormedAddCommGroup X] {u : ℝ → X} (hu : Continuous u)
    {ε R R' : ℝ} (hε : 0 < ε)
    (hR : 0 ≤ R) (hR' : R ≤ R') :
    (∫ t in -R..R, ‖u t‖) - (R - -R) * ε ≤
      ∫ t in -R'..R', (√(‖u t‖ ^ 2 + ε ^ 2))⁻¹ * ‖u t‖ ^ 2 := by
  set w : ℝ → ℝ := fun t => √(‖u t‖ ^ 2 + ε ^ 2)
  have hw : ∀ t, 0 < w t := fun t => Real.sqrt_pos.2 (by positivity)
  have hwle : ∀ t, w t ≤ ‖u t‖ + ε := fun t =>
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (u t)]⟩
  have hwc : Continuous w := ((hu.norm.pow 2).add continuous_const).sqrt
  have hc : Continuous fun t => (w t)⁻¹ * ‖u t‖ ^ 2 :=
    (hwc.inv₀ fun t => (hw t).ne').mul (hu.norm.pow 2)
  have h := le_trans (intervalIntegral.integral_mono_on (μ := volume)
    (show -R ≤ R by linarith) ((hu.norm.sub continuous_const).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun t _ => show ‖u t‖ - ε ≤ (w t)⁻¹ * ‖u t‖ ^ 2 by
      rw [le_inv_mul_iff₀ (hw t)]
      rcases le_or_gt (‖u t‖ - ε) 0 with h | h
      · nlinarith [hw t, sq_nonneg ‖u t‖]
      · nlinarith [mul_le_mul_of_nonneg_right (hwle t) h.le])
    (intervalIntegral.integral_mono_interval (show -R' ≤ -R by linarith)
      (show -R ≤ R by linarith) hR'
      (ae_of_all _ fun t => mul_nonneg (inv_nonneg.2 (hw t).le) (sq_nonneg _))
        (hc.intervalIntegrable _ _))
  simp only [Pi.sub_apply] at h
  rwa [intervalIntegral.integral_sub (hu.norm.intervalIntegrable _ _)
    _root_.intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h

omit [CompleteSpace H] in
/-- **Duality.**  Where the smoothed sign of a path is `v'` plus the adjoint operator for bounded
`v`, the integral of the norm of the path is at most the bound times that of the right hand
side. -/
theorem integral_norm_le_of_duality {X : Type*} [NormedAddCommGroup X] {u : ℝ → X} {q g : ℝ → H}
    {C G R : ℝ} (hC : 0 ≤ C) (huc : Continuous u) (hgc : Continuous g)
    (hq : Tendsto (fun t => ‖q t‖) (cocompact ℝ) (𝓝 0))
    (hG : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖g t‖ ≤ G)
    (hv : ∀ ε > 0, ∃ v : ℝ → H, Continuous v ∧ (∀ t, ‖v t‖ ≤ C) ∧ ∀ t, HasDerivAt
      (fun s => ⟪v s, q s⟫) ((√(‖u t‖ ^ 2 + ε ^ 2))⁻¹ * ‖u t‖ ^ 2 + ⟪v t, g t⟫) t)
    (hR : 0 ≤ R) : ∫ t in -R..R, ‖u t‖ ≤ C * G := by
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  set ε := ζ / (2 * (2 * R + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨v, hvc, hv1, hder⟩ := hv ε hε
  set w : ℝ → ℝ := fun t => √(‖u t‖ ^ 2 + ε ^ 2)
  have hw : ∀ t, 0 < w t := fun t => Real.sqrt_pos.2 (by positivity)
  have hc : Continuous fun t => (w t)⁻¹ * ‖u t‖ ^ 2 :=
    ((((huc.norm.pow 2).add continuous_const).sqrt).inv₀ fun t => (hw t).ne').mul (huc.norm.pow 2)
  have hcg : Continuous fun t => ⟪v t, g t⟫ := hvc.inner hgc
  have hlim : Tendsto (fun R' => C * ‖q R'‖ + C * ‖q (-R')‖) atTop (𝓝 0) := by
    simpa using ((hq.comp (tendsto_id.mono_right atTop_le_cocompact)).const_mul C).add
      ((hq.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).const_mul C)
  obtain ⟨R', hR', hbd⟩ :=
    ((eventually_ge_atTop R).and (hlim.eventually_le_const (half_pos hζ))).exists
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R') (b := R')
    (fun t _ => hder t) ((hc.add hcg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hcg.intervalIntegrable _ _)] at hint
  have h1 := integral_norm_sub_le huc hε hR hR'
  have h2 : |∫ t in -R'..R', ⟪v t, g t⟫| ≤ C * G := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith) (hcg.abs.intervalIntegrable _ _)
      ((hgc.norm.const_mul C).intervalIntegrable _ _) fun t _ => ?_).trans ?_
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hv1 t) (norm_nonneg _))
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hG R' (hR.trans hR')) hC
  have h3 : ∀ t, |⟪v t, q t⟫| ≤ C * ‖q t‖ := fun t => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hv1 t) (norm_nonneg _))
  have hRε : (R - -R) * ε ≤ ζ / 2 := by
    simp only [ε]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith [(abs_le.1 (h3 R')).2, (abs_le.1 (h3 (-R'))).1, (abs_le.1 h2).1]

end Abstract

/-- The integral of a function that vanishes outside an interval. -/
theorem integral_eq_intervalIntegral_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {l r : ℝ} (hlr : l ≤ r) (h : ∀ t, t ∉ Icc l r → f t = 0) :
    ∫ t, f t = ∫ t in l..r, f t := by
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {Z : ℝ → Form M}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The velocity of a trajectory as the field of the vector field. -/
theorem toPair_vectorFieldForm_flowLine (hZ : IsFlowLine P π α β Z) (t : ℝ) :
    toPair (vectorFieldForm P π (hZ.1 t) : PairFields e) = velocity Z t := by
  rw [vectorFieldForm, toPair_toFormFields]
  exact Prod.ext rfl (funext fun a => funext fun x => (hZ.2.2.1 t a x).symm)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A decaying section is a bounded path. -/
theorem isBddPairPath_of_mem_sections {u : PairPath M} (hu : u ∈ sections e) :
    IsBddPairPath e u := by
  obtain ⟨h1, h2, hre, δ, hδ, hb⟩ := hu
  refine isBddPairPath_iff.2 ⟨⟨h1, h2⟩, hre, IsBoundedBy.mono (φ := fun t => Real.exp (-δ * |t|))
    hb (fun t _ => (Real.exp_pos _).le) fun t _ => Real.exp_le_one_iff.2 ?_⟩
  nlinarith [abs_nonneg t]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The derivative in time of a decaying section is one. -/
theorem timeDeriv_mem_sections {u : PairPath M} (hu : u ∈ sections e) :
    timeDeriv u ∈ sections e := by
  have h := (isBddPairPath_of_mem_sections hu).timeDeriv
  obtain ⟨-, -, -, δ, hδ, hb⟩ := hu
  refine ⟨h.smooth_fst, h.smooth_snd, h.re_eq_zero, δ, hδ, fun j w => ?_⟩
  simpa [Function.iterate_succ] using hb (j + 1) w

omit [T2Space M] [ConnectedSpace M] in
/-- The fields of a decaying section tend to zero. -/
theorem tendsto_norm_fieldPath_of_mem_sections {w : PairPath M} (hw : IsBddPairPath e w)
    (hws : w ∈ sections e) : Tendsto (fun t => ‖hw.fieldPath t‖) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨δ, hδ, hb⟩ := hws.2.2.2
  obtain ⟨C', hC'⟩ := hb 0 []
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun t =>
    2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * (|C'| * Real.exp (-δ * |t|))) (fun t => ?_) ?_
  · refine norm_fields_le _ (by positivity) fun x => ?_
    rw [IsBddPairPath.toPair_fieldPath]
    have h := mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos (-δ * |t|)).le
    exact ⟨((hC' t trivial x).1).trans h, fun a => ((hC' t trivial x).2 a).trans h⟩
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ))).const_mul |C'|).const_mul
          (2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)))

omit [ConnectedSpace M] in
/-- The velocity is bounded and continuous in square mean. -/
theorem exists_norm_vectorFieldForm_le (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) :
    (Continuous fun t => vectorFieldForm P π (hZ.1 t)) ∧
      ∃ S, 0 ≤ S ∧ ∀ t, ‖vectorFieldForm P π (hZ.1 t)‖ ≤ S := by
  have hu := (isBddPairPath_sub_of_isFlowLine hZ hα hβ hα).timeDeriv
  have he : ∀ t, (vectorFieldForm P π (hZ.1 t) : PairFields e) = hu.fieldPath t := fun t =>
    toPair_injective <| by
      rw [toPair_vectorFieldForm_flowLine hZ, IsBddPairPath.toPair_fieldPath]
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [timeDeriv, velocity, deriv_sub_const]
  refine ⟨continuous_induced_rng.2 ((continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_fields hu t).continuousAt).congr fun t => (he t).symm), ?_⟩
  obtain ⟨C, hC⟩ := hu.exists_bound 0 []
  refine ⟨|2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * max C 0|, abs_nonneg _, fun t => ?_⟩
  rw [Submodule.coe_norm, he]
  refine (norm_fields_le _ (le_max_right C 0) fun x => ?_).trans (le_abs_self _)
  rw [IsBddPairPath.toPair_fieldPath]
  exact ⟨(hC t x).1.trans (le_max_left _ _), fun a => ((hC t x).2 a).trans (le_max_left _ _)⟩

/-- **The adjoint equation.**  A smooth path with compact support orthogonal to the decaying
sections in the kernel of the linearised operator is `u' + L u` for a decaying section `u`. -/
theorem exists_adjointSolution_orthogonal_sections (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {g : PairPath M} (hg : g ∈ smoothPaths M)
    {R : ℝ} (hgR : ∀ t, R < |t| → g t = 0)
    (horth : ∀ v : sectionsSubmodule e, linearizedOperator P π Z v = 0 →
      ∫ t, ⟪smoothField e ⟨g, hg⟩ t,
        smoothField e ⟨v, sectionsSubmodule_le_smoothPaths v.2⟩ t⟫ = 0) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u), u ∈ sections e ∧ ∀ t,
      hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
        smoothField e ⟨g, hg⟩ t := by
  obtain ⟨⟨B₀, hdiff⟩, κ, hκ, C, hC, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_isFlowLine hα hZ hα hβ
  obtain ⟨B, hB, hD⟩ :=
    exists_isZeroOrderPath_linearized P π (fun t => hZ.1 (-t)) ⟨_, hdiff.reverse⟩
  set Zr : ℝ → Form M := fun t => Z (-t)
  have hKsymm : ∀ t u v, ⟪(extendedHessianEnd hα - hessianEnd P π (hZ.1 (-t)) :
      End ℝ (PairFields e)) u, v⟫ =
        ⟪u, (extendedHessianEnd hα - hessianEnd P π (hZ.1 (-t)) : End ℝ (PairFields e)) v⟫ :=
    fun t u v => ((isSymmetric_extendedHessianEnd hα).sub
      ((isSymmetric_extendedHessianEnd (hZ.1 (-t))).add
        (isSymmetric_gradientDerivEnd P π (hZ.1 (-t))))) u v
  obtain ⟨Bp, hBp, hBps, ιp, bp, ep, lamp, hie, hAe, hne, hfin⟩ :=
    exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨Bm, hBm, hBms, ιm, bm, em, lamm, hie', hAe', hne', hfin'⟩ :=
    exists_endBasis_hessian P π hα hβ hinjβ
  have hlim : ∀ {c : Form M} (hc : IsConnection c)
      {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hα u - hessianEnd P π hc u :
        PairFields e) : Completion (PairFields e))) → ∀ {t q : ℝ}, 0 ≤ q →
      (∀ u, ‖hessianEnd P π (hZ.1 (-t)) u - hessianEnd P π hc u‖ ≤ q * ‖u‖) →
        ‖B t - Bc‖ ≤ q := fun {c} hc {Bc} hBc {t q} hq0 hq => by
    refine norm_le_of_forall_coe hq0 fun u => ?_
    rw [sub_apply, hB.apply_coe, hBc, ← Completion.coe_sub, Completion.norm_coe,
      LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hq u
  have hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * |t|) := fun t ht => by
    rw [abs_of_nonneg ht]
    refine hlim hα hBp (by positivity) fun u => (hm (-t) (neg_nonpos.2 ht) u).trans_eq ?_
    rw [mul_neg, neg_mul]
  have hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (-κ * |t|) := fun t ht => by
    rw [abs_of_nonpos ht]
    exact hlim hβ hBm (by positivity) (hp (-t) (neg_nonneg.2 ht))
  obtain ⟨κ', hκ', hsol⟩ := hB.exists_solution_of_orthogonal (a := 0) (b := 0) hKsymm hBps hBms
    hie hAe hne hfin hie' hAe' hne' hfin' hκ hlimp hlimm hD
  -- the reversed right hand side
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  set f : smoothPaths M := ⟨fun t => -g (-t), (smoothPaths M).neg_mem
    (show (fun t => g (-t)) ∈ smoothPaths M from
      ⟨⟨hg.1.1.comp hneg, fun a => (hg.1.2 a).comp hneg⟩, fun t => hg.2 (-t)⟩)⟩
  have hfs : (f : PairPath M) ∈ sections e :=
    mem_sections_of_eq_zero f.2 (R := R) fun t ht => by simp [f, hgR (-t) (by rwa [abs_neg])]
  have hfb : IsBddPairPath e fun t => Real.exp (weightExponent 0 0 t) • (f : PairPath M) t := by
    simpa [weightExponent] using isBddPairPath_of_mem_sections hfs
  obtain ⟨u₀, hu₀, hDu₀⟩ := hsol f hfb fun w hw heq => by
    -- reversed it lies in the kernel
    have hwb : IsBddPairPath e fun t => Real.exp (weightExponent (-κ') κ' t) •
        (w : PairPath M) t := by simpa using hw
    have hws : (fun t => (w : PairPath M) (-t)) ∈ sections e := by
      refine mem_sections_iff.2 ⟨κ', hκ', ?_⟩
      convert hwb.reverse using 3 with t
      rw [weightExponent_apply_neg, neg_neg]
    have hv : (fun t => (w : PairPath M) (-t)) ∈ sectionsSubmodule e :=
      (Set.ext_iff.1 coe_sectionsSubmodule _).2 hws
    have h0 := horth ⟨_, hv⟩ (funext fun t => by
      have h1 := congrFun (iterate_timeDeriv_neg (w : PairPath M) 1) t
      simp only [Function.iterate_one, pow_one, Pi.smul_apply, neg_one_smul] at h1
      show timeDeriv _ t - _ = 0
      rw [h1, heq, LinearMap.sub_apply, sub_sub, sub_add_cancel_right (extendedHessianEnd hα _),
        map_neg, neg_neg, toPair_hessianEnd, toPair_smoothField, neg_neg, sub_self])
    refine ((integral_neg_eq_self _ _).symm.trans
      (integral_congr_ae (ae_of_all _ fun t => ?_))).trans
      ((integral_neg _).trans (neg_eq_zero.2 h0))
    show ⟪smoothField e f (-t), smoothField e w (-t)⟫ = _
    rw [show smoothField e f (-t) = -smoothField e ⟨g, hg⟩ t from toPair_injective (by simp [f]),
      inner_neg_left]
    exact congrArg Neg.neg (congrArg _ (toPair_injective (by simp)))
  -- it decays
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian hα hα hinjα hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian hα hβ hinjβ hBm
  have hweak := hB.isWeak_smoothField hα hD (u := u₀) (f := f) hu₀ hDu₀
  obtain ⟨hxc, Cx, hCx⟩ : Continuous (fun t => (smoothField e u₀ t : Completion (PairFields e))) ∧
      ∃ C, ∀ t, ‖(smoothField e u₀ t : Completion (PairFields e))‖ ≤ C := by
    obtain ⟨h1, C, h2⟩ := coe_smoothField_mem_weightedBounded hα hu₀
    exact ⟨h1, C, fun t => by simpa [weightExponent] using h2 t⟩
  obtain ⟨w, -, hDw⟩ := hB.exists_section_of_isWeak hα hD hκ
    (fun t ht => (hlimp t ht).trans_eq (by rw [abs_of_nonneg ht]))
    (fun t ht => (hlimm t ht).trans_eq (by rw [abs_of_nonpos ht, neg_mul_neg]))
    hgp hgm ⟨f, (Set.ext_iff.1 coe_sectionsSubmodule _).2 hfs⟩
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hxc Cx hCx) hweak
  have hws := mem_sections w
  set u : PairPath M := fun t => (w : PairPath M) (-t)
  have hu : IsBddPairPath e u := (isBddPairPath_of_mem_sections hws).reverse
  refine ⟨u, hu, ?_, fun t => toPair_injective ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hws
    refine mem_sections_iff.2 ⟨δ, hδ, ?_⟩
    convert hb.reverse using 3 with t
    rw [weightExponent_apply_neg, neg_neg]
  rw [map_add, IsBddPairPath.toPair_fieldPath, toPair_hessianEnd, IsBddPairPath.toPair_fieldPath,
    toPair_smoothField]
  have h1 := congrFun (iterate_timeDeriv_neg (w : PairPath M) 1) t
  simp only [Function.iterate_one, pow_one, Pi.smul_apply, neg_one_smul] at h1
  have h2 := congrFun hDw (-t)
  simp only [linearizedOperator, Zr, neg_neg, f, sub_eq_iff_eq_add] at h2
  rw [h1, h2]
  simp only [u]
  abel

/-- **The adjoint equation along a regular trajectory of index one**: orthogonality to the
velocity suffices. -/
theorem exists_adjointSolution (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hreg : IsRegular P π Z) (hone : HasIndexOne P π Z)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {g : PairPath M} (hg : g ∈ smoothPaths M)
    {R : ℝ} (hgR : ∀ t, R < |t| → g t = 0)
    (horth : ∫ t, ⟪smoothField e ⟨g, hg⟩ t,
      (vectorFieldForm P π (hZ.1 t) : PairFields e)⟫ = 0) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u), u ∈ sections e ∧ ∀ t,
      hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
        smoothField e ⟨g, hg⟩ t := by
  refine exists_adjointSolution_orthogonal_sections hZ hα hβ hinjα hinjβ hg hgR fun v hv => ?_
  obtain ⟨-, hspan⟩ := velocity_spans_kernel (hα := hα) (hβ := hβ) hZ hreg hone hinjα hinjβ
  obtain ⟨a, ha⟩ := hspan _ (mem_sections v) hv
  have hvV : ∀ t, smoothField e ⟨v, sectionsSubmodule_le_smoothPaths v.2⟩ t =
      a • (vectorFieldForm P π (hZ.1 t) : PairFields e) := fun t => toPair_injective <| by
    rw [toPair_smoothField, map_smul, toPair_vectorFieldForm_flowLine hZ]
    exact congrFun ha t
  simp only [hvV, real_inner_smul_right]
  rw [integral_const_mul, horth, mul_zero]

omit [ConnectedSpace M] in
/-- The pairing of a weak solution of the linearised equation with a bounded smooth path moves by
the pairing with the right hand side and with the adjoint operator on the path. -/
theorem hasDerivAt_inner_solution (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBu : ∀ t (q : PairFields e), B t q =
      ((extendedHessianEnd hα q - hessianEnd P π (hZ.1 t) q : PairFields e) :
        Completion (PairFields e)))
    (hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫) {f v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v) {u : PairPath M}
    (hu : IsBddPairPath e u) (t : ℝ) :
    HasDerivAt (fun s => ⟪v s, (hu.fieldPath s : Completion (PairFields e))⟫)
      (⟪f t, (hu.fieldPath t : Completion (PairFields e))⟫ + ⟪v t, ((hu.timeDeriv.fieldPath t +
        hessianEnd P π (hZ.1 t) (hu.fieldPath t) : PairFields e) :
          Completion (PairFields e))⟫) t := by
  set L : PairFields e →L[ℝ] Completion (PairFields e) :=
    (Completion.toComplₗᵢ : PairFields e →ₗᵢ[ℝ] _).toContinuousLinearMap
  have hL : ∀ q, L q = (q : Completion (PairFields e)) := fun q => rfl
  have hd := hv (hu.fieldPath t) t
  simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right,
    sub_neg_eq_add, hBs, ← hL] at hd
  have h := hasDerivAt_inner_test L v.continuous.continuousAt hd (hasDerivAt_fields hu t)
  simp only [hL] at h
  refine h.congr_deriv ?_
  simp only [hBu, Completion.coe_sub, Completion.coe_add, inner_sub_right, inner_add_right]
  ring

omit [ConnectedSpace M] in
/-- **Duality.**  Where the linearised equation has bounded solutions with the bound `C`, the
integral of the norm of the form of a decaying solution of the adjoint equation is at most `C`
times that of the right hand side. -/
theorem integral_formProj_le_of_solvable (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBu : ∀ t (q : PairFields e), B t q =
      ((extendedHessianEnd hα q - hessianEnd P π (hZ.1 t) q : PairFields e) :
        Completion (PairFields e)))
    (hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫) {C : ℝ} (hC : 0 ≤ C)
    (hsolve : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v ∧ ‖v‖ ≤ C * ‖f‖)
    {u : PairPath M} (hu : IsBddPairPath e u) (g : ℝ → formFields e) (G : ℝ)
    (hu0 : Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0)) (hg : Continuous g)
    (heq : ∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
      (g t : PairFields e))
    (hG : ∀ R, 0 ≤ R → ∫ t in -R..R, ‖g t‖ ≤ G) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ C * G := by
  have hufc : Continuous fun t => formProj (hu.fieldPath t) := ((formProj (e := e)).mkContinuous 1
    fun w => (norm_formProj_le w).trans_eq (one_mul _).symm).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_fields hu t).continuousAt)
  refine integral_norm_le_of_duality (q := fun t => (hu.fieldPath t : Completion (PairFields e)))
    (g := fun t => ((g t : PairFields e) : Completion (PairFields e))) hC hufc
    ((Completion.continuous_coe _).comp (continuous_subtype_val.comp hg))
    (by simpa only [Completion.norm_coe] using hu0)
    (by simpa only [Completion.norm_coe, ← Submodule.coe_norm] using hG) (fun ε hε => ?_) hR
  set w : ℝ → ℝ := fun t => √(‖formProj (hu.fieldPath t)‖ ^ 2 + ε ^ 2)
  have hw : ∀ t, 0 < w t := fun t => Real.sqrt_pos.2 (by positivity)
  have hwc : Continuous w := ((hufc.norm.pow 2).add continuous_const).sqrt
  set φ : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (((w t)⁻¹ • formProj (hu.fieldPath t) : formFields e) : PairFields e))
    ((Completion.continuous_coe _).comp (continuous_subtype_val.comp
      ((hwc.inv₀ fun t => (hw t).ne').smul hufc))) 1 fun t => by
        rw [Completion.norm_coe, ← Submodule.coe_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg (hw t).le, inv_mul_le_one₀ (hw t)]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  obtain ⟨v, hv, hvn⟩ := hsolve φ
  refine ⟨v, v.continuous, fun t => (v.norm_coe_le_norm t).trans (hvn.trans (mul_le_of_le_one_right
    hC (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _))), fun t => ?_⟩
  refine (hasDerivAt_inner_solution hZ hα hBu hBs hv hu t).congr_deriv ?_
  rw [← heq]
  refine congrArg₂ (· + ·) ?_ rfl
  show ⟪((((w t)⁻¹ • formProj (hu.fieldPath t) : formFields e) : PairFields e) :
    Completion (PairFields e)), _⟫ = _
  rw [Completion.inner_coe, real_inner_comm, ← inner_formProj, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- **Duality along a regular trajectory.**  The integral of the norm of the form of a decaying
solution of the adjoint equation is bounded by that of the right hand side. -/
theorem exists_integral_formProj_le (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hreg : IsRegular P π Z)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∃ C, 0 ≤ C ∧ ∀ {u : PairPath M} (hu : IsBddPairPath e u) (g : ℝ → formFields e) (G : ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) → Continuous g →
      (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
        (g t : PairFields e)) →
      (∀ R, 0 ≤ R → ∫ t in -R..R, ‖g t‖ ≤ G) →
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ C * G := by
  obtain ⟨⟨B₀, hdiff⟩, κ, hκ, Ce, -, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_isFlowLine hα hZ hα hβ
  obtain ⟨B, hB, hD⟩ := exists_isZeroOrderPath_linearized P π hZ.1 ⟨_, hdiff⟩
  have hsymm : ∀ t, (extendedHessianEnd hα - hessianEnd P π (hZ.1 t) :
      End ℝ (PairFields e)).IsSymmetric := fun t => (isSymmetric_extendedHessianEnd hα).sub
    ((isSymmetric_extendedHessianEnd (hZ.1 t)).add (isSymmetric_gradientDerivEnd P π (hZ.1 t)))
  have hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫ := fun t =>
    inner_extension (fun u => hB.apply_coe t u) (hsymm t)
  have hend : ∀ {c : Form M} (hc : IsConnection c)
      {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hα u - hessianEnd P π hc u :
        PairFields e) : Completion (PairFields e))) → ∀ {t q : ℝ}, 0 ≤ q →
      (∀ u, ‖hessianEnd P π (hZ.1 t) u - hessianEnd P π hc u‖ ≤ q * ‖u‖) →
        ‖B t - Bc‖ ≤ q := fun {c} hc {Bc} hBc {t q} hq0 hq => by
    refine norm_le_of_forall_coe hq0 fun u => ?_
    rw [sub_apply, hB.apply_coe, hBc, ← Completion.coe_sub, Completion.norm_coe,
      LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
    exact hq u
  obtain ⟨C, hC, hsolve⟩ := exists_bound_of_rightHandSides_eq_top
    (rightHandSides_eq_top_of_isRegular hα hZ hα hβ hreg hinjα hinjβ hB hBs hD hκ (C := max Ce 0)
      (fun Bc hBc t ht => hend hβ hBc (by positivity) fun u => (hp t ht u).trans (by
        gcongr; exact le_max_left _ _))
      fun Bc hBc t ht => hend hα hBc (by positivity) fun u => (hm t ht u).trans (by
        gcongr; exact le_max_left _ _))
  exact ⟨C, hC, fun {u} hu g G hu0 hg heq hG R hR =>
    integral_formProj_le_of_solvable hZ hα (fun t q => hB.apply_coe t q) hBs hC hsolve hu g G hu0
      hg heq hG hR⟩

/-- **The adjoint solutions asked for uniqueness** along a regular trajectory of index one between
points with injective Hessians, with one bump times the velocity as the test path. -/
theorem exists_adjoint_bound (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hreg : IsRegular P π Z) (hone : HasIndexOne P π Z)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {ρ₀ : ℝ → ℝ} (hρ₀ : ContDiff ℝ ∞ ρ₀)
    {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (hρ₀s : ∀ t, t ∉ Icc a₀ b₀ → ρ₀ t = 0)
    (hJ : ∫ t, ρ₀ t * ‖vectorFieldForm P π (hZ.1 t)‖ ^ 2 ≠ 0) :
    ∃ c, 0 ≤ c ∧ ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : Unit → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
          ((∑ i, m i • ρ₀ t • vectorFieldForm P π (hZ.1 t) - ρ t • f : formFields e) :
            PairFields e)) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖ := by
  obtain ⟨hVc, S, hS0, hS⟩ := exists_norm_vectorFieldForm_le hZ hα hβ
  obtain ⟨C, hC0, hC⟩ := exists_integral_formProj_le hZ hα hβ hreg hinjα hinjβ
  set V : ℝ → formFields e := fun t => vectorFieldForm P π (hZ.1 t)
  set J := ∫ t, ρ₀ t * ‖V t‖ ^ 2
  set J₁ := ∫ t in a₀..b₀, ‖ρ₀ t • V t‖
  have hJ₁ : 0 ≤ J₁ := intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  refine ⟨C * (S / |J| * J₁ + 1), by positivity, fun ρ f l r hlr hρ hρs => ?_⟩
  set m := (∫ t, ρ t * ⟪f, V t⟫) / J with hm
  have hg₁ : (fun t => ρ₀ t • velocity Z t) ∈ smoothPaths M := by
    obtain ⟨h1, h2, hre, -⟩ := velocity_mem_sections hZ
    exact ⟨isSmoothPairPath_smul ⟨h1, h2⟩ hρ₀, fun t x =>
      ⟨by simp [(hre t x).1], fun a => by simp [(hre t x).2 a]⟩⟩
  have hg₂ : (fun t => ρ t • toPair (f : PairFields e)) ∈ smoothPaths M := by
    obtain ⟨hf1, hfr, hf2⟩ := isSmoothPair_toPair (f : PairFields e)
    exact ⟨isSmoothPairPath_smul ⟨hf1.comp contMDiff_snd, fun a => (hf2 a).1.comp contMDiff_snd⟩ hρ,
      fun t x => ⟨by simp [hfr x], fun a => by simp [(hf2 a).2 x]⟩⟩
  set g : smoothPaths M := m • ⟨_, hg₁⟩ - ⟨_, hg₂⟩
  have hfield : ∀ t, smoothField e ⟨(g : PairPath M), g.2⟩ t =
      ((m • ρ₀ t • V t - ρ t • f : formFields e) : PairFields e) := fun t => toPair_injective <| by
    rw [toPair_smoothField]
    show m • ρ₀ t • velocity Z t - ρ t • toPair (f : PairFields e) =
      toPair (m • ρ₀ t • (V t : PairFields e) - ρ t • (f : PairFields e))
    simp only [V, map_sub, map_smul, toPair_vectorFieldForm_flowLine hZ]
  have hgR : ∀ t, |a₀| + |b₀| + |l| + |r| < |t| → (g : PairPath M) t = 0 := fun t ht => by
    have h1 : ρ₀ t = 0 := hρ₀s t fun h => ht.not_ge
      (abs_le.2 ⟨by linarith [h.1, neg_abs_le a₀, abs_nonneg b₀, abs_nonneg l, abs_nonneg r],
        by linarith [h.2, le_abs_self b₀, abs_nonneg a₀, abs_nonneg l, abs_nonneg r]⟩)
    have h2 : ρ t = 0 := hρs t fun h => ht.not_ge
      (abs_le.2 ⟨by linarith [h.1, neg_abs_le l, abs_nonneg b₀, abs_nonneg a₀, abs_nonneg r],
        by linarith [h.2, le_abs_self r, abs_nonneg a₀, abs_nonneg l, abs_nonneg b₀]⟩)
    show m • ρ₀ t • velocity Z t - ρ t • toPair (f : PairFields e) = 0
    rw [h1, h2, zero_smul, zero_smul, smul_zero, sub_zero]
  have hρc := hρ.continuous
  have hρ₀c := hρ₀.continuous
  have hi₀ : Integrable fun t => ρ₀ t * ‖V t‖ ^ 2 :=
    (hρ₀c.mul (hVc.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := a₀) (b := b₀)) fun t ht => by simp [hρ₀s t ht])
  have hi₁ : Integrable fun t => ρ t * ⟪f, V t⟫ :=
    (hρc.mul (continuous_const.inner hVc)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := l) (b := r)) fun t ht => by simp [hρs t ht])
  obtain ⟨u, hu, hus, heq⟩ := exists_adjointSolution hZ hα hβ hreg hone hinjα hinjβ g.2 hgR (by
    simp only [hfield]
    have hpair : ∀ t, ⟪((m • ρ₀ t • V t - ρ t • f : formFields e) : PairFields e),
        (V t : PairFields e)⟫ = m * (ρ₀ t * ‖V t‖ ^ 2) - ρ t * ⟪f, V t⟫ := fun t => by
      rw [← Submodule.coe_inner, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    show ∫ t, ⟪((m • ρ₀ t • V t - ρ t • f : formFields e) : PairFields e),
      (V t : PairFields e)⟫ = 0
    simp only [hpair]
    rw [integral_sub (hi₀.const_mul m) hi₁, integral_const_mul, hm, div_mul_cancel₀ _ hJ,
      sub_self])
  have hdec : ∀ {w : PairPath M} (hw : IsBddPairPath e w), w ∈ sections e →
      Tendsto (fun t => ‖hw.fieldPath t‖) (cocompact ℝ) (𝓝 0) :=
    tendsto_norm_fieldPath_of_mem_sections
  refine ⟨u, hu, fun _ => m, hdec hu hus, hdec hu.timeDeriv ?_, fun t => ?_, ?_⟩
  · exact timeDeriv_mem_sections hus
  · rw [heq, hfield]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl
  set I := ∫ t in l..r, ‖ρ t • f‖
  have hgc : Continuous fun t => m • ρ₀ t • V t - ρ t • f :=
    ((hρ₀c.smul hVc).const_smul m).sub (hρc.smul continuous_const)
  refine fun R hR => (hC hu _ ((S / |J| * J₁ + 1) * I) (hdec hu hus) hgc
    (fun t => (heq t).trans (hfield t)) ?_ R hR).trans_eq (by ring)
  intro R' hR'
  have habs : |∫ t, ρ t * ⟪f, V t⟫| ≤ S * I := by
    rw [integral_eq_intervalIntegral_of_forall hlr fun t ht => by rw [hρs t ht, zero_mul],
      ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hlr).trans
      (intervalIntegral.integral_mono_on hlr
        ((hρc.mul (continuous_const.inner hVc)).abs.intervalIntegrable _ _)
        (((hρc.smul continuous_const).norm.const_mul S).intervalIntegrable _ _) fun t _ => ?_)
    rw [abs_mul, norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm S, mul_assoc, mul_comm S]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _))) (abs_nonneg _)
  have hmb : |m| ≤ S / |J| * I := by
    rw [hm, abs_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right habs (abs_nonneg J)
  have hi : ∀ {k : ℝ → formFields e} {p q : ℝ}, Continuous k → p ≤ q →
      (∀ t, t ∉ Icc p q → k t = 0) → ∫ t in -R'..R', ‖k t‖ ≤ ∫ t in p..q, ‖k t‖ :=
    fun {k p q} hk hpq h => by
      rw [← integral_eq_intervalIntegral_of_forall hpq fun t ht => by rw [h t ht, norm_zero],
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral (hk.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_Icc fun t ht => by rw [h t ht, norm_zero]))
        (ae_of_all _ fun t => norm_nonneg _)
  have hc₀ : Continuous fun t => ρ₀ t • V t := hρ₀c.smul hVc
  have hc₁ : Continuous fun t => ρ t • f := hρc.smul continuous_const
  calc ∫ t in -R'..R', ‖m • ρ₀ t • V t - ρ t • f‖
      ≤ ∫ t in -R'..R', (|m| * ‖ρ₀ t • V t‖ + ‖ρ t • f‖) :=
        intervalIntegral.integral_mono_on (by linarith) (hgc.norm.intervalIntegrable _ _)
          (((hc₀.norm.const_mul _).add hc₁.norm).intervalIntegrable _ _) fun t _ =>
            (norm_sub_le _ _).trans_eq (by rw [norm_smul m, Real.norm_eq_abs])
    _ ≤ |m| * J₁ + I := by
        rw [intervalIntegral.integral_add ((hc₀.norm.const_mul _).intervalIntegrable _ _)
          (hc₁.norm.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hi hc₀ hab fun t ht => by
          rw [hρ₀s t ht, zero_smul]) (abs_nonneg m)) (hi hc₁ hlr fun t ht => by
            rw [hρs t ht, zero_smul])
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hmb hJ₁
        linarith

end FarTopology.InstantonClosed

end
