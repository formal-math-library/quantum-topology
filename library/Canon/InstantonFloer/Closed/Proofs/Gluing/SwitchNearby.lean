/-
Along a segment of paths the framings of the operators of the pieces stay framings nearby.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FramingNearby
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchStable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign

/-!
# The pieces along segments of paths

Between two paths with the same ends the Hessians differ by a path of order zero which stays one
times an exponential late.  So the operators of the pieces of the switch square, the linearised and
the complex linear one, differ along the segment by terms which gain a rate late, and on the
sections of the orientations their framings stay framings.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isZeroOrderPath_weightedDiff`: the difference.
* `FarTopology.InstantonClosed.eventually_isPathFraming_segment`,
  `FarTopology.InstantonClosed.eventually_isPathComplexFraming_segment`: the pieces.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A B : ℝ → Form M}

namespace Cylinder

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Two paths which stay bounded near one value times a weight give a bounded path. -/
theorem exists_weightedSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F G : ℝ →ᵇ E)
    (c : E) {φ : ℝ → ℝ} (hφ : Continuous φ) {C C' : ℝ}
    (hF : ∀ t, ‖Real.exp (φ t) • (F t - c)‖ ≤ C) (hG : ∀ t, ‖Real.exp (φ t) • (G t - c)‖ ≤ C') :
    ∃ B : ℝ →ᵇ E, ∀ t, B t = Real.exp (φ t) • (G t - F t) :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Real.exp (φ t) • (G t - F t))
    ((Real.continuous_exp.comp hφ).smul (G.continuous.sub F.continuous)) (C' + C) fun t => by
      rw [← sub_sub_sub_cancel_right (G t) (F t) c, smul_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hG t) (hF t)), fun _ => rfl⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A lift of a multiple of a difference is that of the lifts. -/
theorem apply_smul_sub_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι F G F' G' : E →L[ℝ] E} (hF : ∀ x, ι (F' x) = F (ι x)) (hG : ∀ x, ι (G' x) = G (ι x))
    (a : ℝ) (x : E) : ι ((a • (F' - G')) x) = (a • (F - G)) (ι x) := by
  rw [smul_apply, sub_apply, map_smul, map_sub, hF, hG, smul_apply, sub_apply]

/-- **The difference of the Hessians of two paths stays of order zero times a weight** with which
both stay bounded near one connection. -/
theorem exists_isZeroOrderPath_weightedDiff {A₀ c : Form M} (hA₀ : IsConnection A₀)
    (hc : IsConnection c) {A A' : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hA' : ∀ t, IsConnection (A' t)) (hp : IsBddPairPath e fun t => (0, A t - A₀))
    (hp' : IsBddPairPath e fun t => (0, A' t - A₀)) {φ d : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
    (hw : IsBddPairPath e fun t => Real.exp (φ t) • (0, A t - c))
    (hw' : IsBddPairPath e fun t => Real.exp (φ t) • (0, A' t - c)) :
    ∃ B, IsZeroOrderPath hA₀
      (fun t => Real.exp (φ t) • (hessianEnd P π (hA' t) - hessianEnd P π (hA t))) B := by
  obtain ⟨B, hB, hBv, hBw⟩ := exists_pathTerms P π hA₀ hA hp
  obtain ⟨B', hB', hBv', hBwt⟩ := exists_pathTerms P π hA₀ hA' hp'
  obtain ⟨⟨C, hC⟩, hl⟩ := hBw c hc φ d hφ hd hw
  obtain ⟨⟨C', hC'⟩, hl'⟩ := hBwt c hc φ d hφ hd hw'
  obtain ⟨Bw, hBw'⟩ := exists_weightedSub B B' _
    (continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt) hC hC'
  refine ⟨Bw,
    fun t u => ?_, fun n t => if hn : 2 ≤ n then Real.exp (φ t) • (SolvableOperator.scaleMap
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA' t)).isScaleBounded hA₀ hn) -
      SolvableOperator.scaleMap
        ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).isScaleBounded hA₀ hn)) else 0,
    fun n hn j => ?_, fun n hn t x => ?_⟩
  · rw [hBw']
    rw [smul_apply, sub_apply, hB'.apply_coe, hB.apply_coe, ← Completion.coe_sub,
      ← Completion.coe_smul]
    simp
  · simp only [dif_pos hn]
    refine Eq.mp ?_ ((hl' n hn j).sub (hl n hn j))
    congr 1
    funext t
    rw [← smul_sub, sub_sub_sub_cancel_right]
  · simp only [dif_pos hn]
    rw [hBw', hBv, hBv']
    exact apply_smul_sub_lift
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA' t)).inclusion_pow_scaleMap hA₀ hn)
      ((isJetBounded_hessianEnd_sub hA₀ P π (hA t)).inclusion_pow_scaleMap hA₀ hn) _ x

omit [ConnectedSpace M] in
/-- The weighted difference of the deformed operators of two paths. -/
theorem exists_isZeroOrderPath_deformedDiff {A₀ : Form M} {hA₀ : IsConnection A₀}
    {A A' : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (hA' : ∀ t, IsConnection (A' t))
    {φ : ℝ → ℝ} {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hA₀
      (fun t => Real.exp (φ t) • (hessianEnd P π (hA' t) - hessianEnd P π (hA t))) B) (σ : ℝ) :
    ∃ B', IsZeroOrderPath hA₀ (fun t => Real.exp (φ t) •
      (deformedTerm P π hA₀ (hA' t) σ - deformedTerm P π hA₀ (hA t) σ)) B' := by
  obtain ⟨_, hJ⟩ := hB.exists_comp_left (isJetBounded_pairIEnd (e := e))
  obtain ⟨_, hJJ⟩ := hJ.exists_comp_right (isJetBounded_pairIEnd (e := e))
  obtain ⟨_, h1⟩ := hB.exists_smul (s := fun _ => σ / 2 - 1) fun j => isBddSmooth_const _ j
  obtain ⟨_, h2⟩ := hJJ.exists_smul (s := fun _ => σ / 2) fun j => isBddSmooth_const _ j
  obtain ⟨B', hB'⟩ := h1.exists_add h2
  refine ⟨B', ?_⟩
  convert hB' using 1
  funext t
  refine LinearMap.ext fun u => ?_
  simp only [deformedTerm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, complexPart_apply, map_sub, map_smul, smul_smul]
  module

/-- A path of order zero times an exponential weight adds the weight. -/
theorem isBddPairPath_add_weight {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)} {δ : ℝ}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hA₀ (fun t => Real.exp (weightExponent 0 δ t) • K t) B)
    {u : smoothPaths M} {η r : ℝ}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent η r t) • (u : PairPath M) t) :
    IsBddPairPath e fun t =>
      Real.exp (weightExponent η (r + δ) t) • toPair (K t (smoothField e u t)) := by
  have h := isBddPairPath_toPair hA₀ (hB.isBddFieldPath hA₀ (hu.isBddFieldPath_fieldPath hA₀))
  convert h using 1
  funext t
  rw [show weightExponent η (r + δ) t = weightExponent 0 δ t + weightExponent η r t by
      rw [← weightExponent_add, zero_add, add_comm δ],
    fieldPath_exp_smul hu, LinearMap.smul_apply, map_smul, map_smul, map_smul, smul_smul,
    ← Real.exp_add]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A segment of paths stays bounded near a form with a weight of both. -/
theorem isBddPairPath_segment_weight {c : Form M} {δ : ℝ} (τ : ℝ)
    (hA : IsBddPairPath e fun t => Real.exp (weightExponent 0 δ t) • ((0 : M → ℍ[ℝ]), A t - c))
    (hB : IsBddPairPath e fun t => Real.exp (weightExponent 0 δ t) • ((0 : M → ℍ[ℝ]), B t - c)) :
    IsBddPairPath e fun t =>
      Real.exp (weightExponent 0 δ t) • ((0 : M → ℍ[ℝ]), (1 - τ) • A t + τ • B t - c) := by
  have h1 : ((1 - τ) • (fun t => ((0 : M → ℍ[ℝ]), A t - c)) +
      τ • fun t => ((0 : M → ℍ[ℝ]), B t - c)) ∈ weightedPaths e 0 δ :=
    (weightedPaths e 0 δ).add_mem ((weightedPaths e 0 δ).smul_mem _ hA)
      ((weightedPaths e 0 δ).smul_mem _ hB)
  rw [show (fun t => Real.exp (weightExponent 0 δ t) •
      ((0 : M → ℍ[ℝ]), (1 - τ) • A t + τ • B t - c)) = fun t => Real.exp (weightExponent 0 δ t) •
      ((1 - τ) • (fun t => ((0 : M → ℍ[ℝ]), A t - c)) +
        τ • fun t => ((0 : M → ℍ[ℝ]), B t - c) : PairPath M) t from funext fun t => by
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk]
    module]
  exact h1

/-- **Framings of the deformed operators stay framings along a segment** between two paths with
the same ends, where the deformed Hessians at the ends have gaps of weights beside zero. -/
theorem eventually_isFraming_segment (hA : IsEndPath e α β A) (hB : IsEndPath e α β B)
    (hα : IsConnection α) (hβ : IsConnection β) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {γp γm : ℝ}
    (hp : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hα))
      (Bp - γp • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γp)
    (hm : IsEndGap (toCompletion : PairFields e →ₗ[ℝ] _)
      (-((toCompletion : PairFields e →ₗ[ℝ] _) ∘ₗ extendedHessianEnd hα))
      (Bm - γm • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γm)
    (hBp : ∀ u : PairFields e, Bp u = (deformedTerm P π hα hβ σ u : Completion (PairFields e)))
    (hBm : ∀ u : PairFields e, Bm u = (deformedTerm P π hα hα σ u : Completion (PairFields e)))
    {τ₀ : ℝ} {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming
      (pathOperator (fun t => hessian P π ((1 - τ₀) • A t + τ₀ • B t)) fun _ => σ)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∀ᶠ τ in 𝓝 τ₀, g.IsFraming
      (pathOperator (fun t => hessian P π ((1 - τ) • A t + τ • B t)) fun _ => σ)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) := by
  have hseg := fun τ => hA.segment hB hα hβ τ
  have hends := fun τ => exists_hessianEnd_sub_le_of_ends (P := P) (π := π) hα (hseg τ).1
    (hseg τ).2.1 (hseg τ).2.2.1 (hseg τ).2.2.2 hα hβ
  have hbdd := fun τ => isBddPairPath_sub_of_ends (hseg τ).1 (hseg τ).2.1 (hseg τ).2.2.1
    (hseg τ).2.2.2 hα hβ hα
  obtain ⟨δA, hδA, -, hwA⟩ := exists_weight_sub_of_ends hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ
  obtain ⟨δB, hδB, -, hwB⟩ := exists_weight_sub_of_ends hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hα hβ
  set δ := min δA δB
  have hw := fun τ => isBddPairPath_segment_weight τ
    (isBddPairPath_exp_smul_of_le le_rfl (min_le_left δA δB) hwA)
    (isBddPairPath_exp_smul_of_le le_rfl (min_le_right δA δB) hwB)
  obtain ⟨B', hK, hlift⟩ := exists_deformedFamily hα (A := fun τ t => (1 - τ) • A t + τ • B t)
    (fun τ => (hseg τ).1) (fun τ => (hends τ).1)
    (fun n hn => exists_segmentLifts P π hα
      (isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ hα)
      (isBddPairPath_sub_of_ends hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hα hβ hα)
      (fun τ => (hseg τ).1) hn) (s := fun _ => σ) fun j => isBddSmooth_const σ j
  have hq : Continuous fun τ : ℝ => ((τ, 0, 0) : ℝ × ℝ × ℝ) := by fun_prop
  refine IsZeroOrderPath.eventually_isFraming_orientation (δ := δ) (fun τ => hK (τ, 0, 0))
    (fun τ u t => ?_) (fun τ => isLinearMap_pathOperator (hseg τ).1 _
      orientationSubmodule_le_smoothPaths)
    (fun n hn => ?_) (fun τ => ?_) hp hm (lt_min hδA hδB) (fun τ τ' u η r hu => ?_) hg
  · simp only [sub_zero]
    exact pathOperator_eq_deformedTerm P π hα (hseg τ).1 (fun _ => σ) u t
  · obtain ⟨Bn, hBn, hBl⟩ := hlift n hn
    exact ⟨fun τ => Bn (τ, 0, 0), hBn.comp hq, fun τ => hBl (τ, 0, 0)⟩
  · obtain ⟨κ, hκ, C, hC, hcp, hcm⟩ := (hends τ).2
    refine ⟨κ, hκ, C, fun t ht => ?_, fun t ht => ?_⟩
    all_goals
      refine norm_le_of_forall_coe (by positivity) fun u => ?_
      rw [sub_apply, (hK (τ, 0, 0)).apply_coe]
      simp only [sub_zero]
    · rw [hBp, ← Completion.coe_sub, Completion.norm_coe]
      exact norm_deformedTerm_sub_le P π _ _ hσ (hcp t ht) u
    · rw [hBm, ← Completion.coe_sub, Completion.norm_coe]
      exact norm_deformedTerm_sub_le P π _ _ hσ (hcm t ht) u
  · obtain ⟨_, h0⟩ := exists_isZeroOrderPath_weightedDiff (P := P) (π := π) hα hβ (hseg τ).1
      (hseg τ').1 (hbdd τ) (hbdd τ')
      (fun t => ((contDiff_weightExponent 0 δ).differentiable (by simp) t).hasDerivAt)
      (isBddSmooth_deriv_weightExponent 0 δ) (hw τ) (hw τ')
    obtain ⟨_, h1⟩ := exists_isZeroOrderPath_deformedDiff (hseg τ).1 (hseg τ').1 h0 σ
    refine Eq.mp ?_ (isBddPairPath_add_weight h1 hu)
    congr 1
    funext t
    simp only [Pi.sub_apply, pathOperator_eq_deformedTerm P π hα (hseg τ).1 (fun _ => σ) u t,
      pathOperator_eq_deformedTerm P π hα (hseg τ').1 (fun _ => σ) u t, LinearMap.sub_apply,
      map_sub]
    congr 1
    abel

end Cylinder

/-- **The framings of the linearised operators stay framings along a segment** between paths with
the same ends of injective Hessians. -/
theorem eventually_isPathFraming_segment (hA : IsEndPath e α β A) (hB : IsEndPath e α β B)
    {hα : IsConnection α} {hβ : IsConnection β}
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) {τ₀ : ℝ}
    {b : Border (PairPath M) (PairPath M)}
    (hb : IsPathFraming e (fun t => hessian P π ((1 - τ₀) • A t + τ₀ • B t)) b) :
    ∀ᶠ τ in 𝓝 τ₀, IsPathFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) b := by
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hα hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨μp, hμp, hgp⟩ := exists_isEndGap_hessian hα hβ hinjβ hBp
  obtain ⟨μm, hμm, hgm⟩ := exists_isEndGap_hessian hα hα hinjα hBm
  have h := eventually_isFraming_segment (σ := 0) hA hB hα hβ (left_mem_Icc.2 zero_le_one)
    (hgp.beside (half_pos hμp) (by linarith)) (hgm.beside (half_pos hμm) (by linarith))
    (fun u => by rw [hBp]; simp [deformedTerm]) (fun u => by rw [hBm]; simp [deformedTerm]) hb.2
  exact h.mono fun τ hτ => ⟨hb.1, hτ⟩

/-- **The complex framings stay complex framings along a segment** between paths with the same
ends. -/
theorem eventually_isPathComplexFraming_segment (hA : IsEndPath e α β A)
    (hB : IsEndPath e α β B) (hα : IsConnection α) (hβ : IsConnection β) {τ₀ : ℝ}
    {c : Border (PairPath M) (PairPath M)}
    (hc : IsPathComplexFraming e (fun t => hessian P π ((1 - τ₀) • A t + τ₀ • B t)) c) :
    ∀ᶠ τ in 𝓝 τ₀,
      IsPathComplexFraming e (fun t => hessian P π ((1 - τ) • A t + τ • B t)) c := by
  obtain ⟨k, l, ψ, Q, N, hcdef, hQ, hfr⟩ := hc
  obtain ⟨γp, hγp, hlp⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hβ).toRegularOperator
  obtain ⟨γm, hγm, hlm⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hα).toRegularOperator
  obtain ⟨Bp, -, -, hBp, hgapp⟩ := exists_isEndGap_complexEnd P π hβ hα
  obtain ⟨Bm, -, -, hBm, hgapm⟩ := exists_isEndGap_complexEnd P π hα hα
  have hterm : ∀ {η : Form M} (hη : IsConnection η) (u : PairFields e),
      deformedTerm P π hα hη 1 u = extendedHessianEnd hα u -
        complexPart (pairIEnd e) (hessianEnd P π hη) u + pairIEnd e u := fun hη u => by
    simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, one_smul]
    abel
  have h := eventually_isFraming_segment (σ := 1) hA hB hα hβ (right_mem_Icc.2 zero_le_one)
    (hgapp γp γp hγp fun ν u h h0 => by
      rw [show -ν - γp = -(ν + γp) by ring, abs_neg]
      exact (hlp ν u h h0).2)
    (hgapm γm γm hγm fun ν u h h0 => by
      rw [show -ν - γm = -(ν + γm) by ring, abs_neg]
      exact (hlm ν u h h0).2)
    (fun u => by rw [hBp, hterm hβ u]) (fun u => by rw [hBm, hterm hα u]) hfr
  exact h.mono fun τ hτ => ⟨k, l, ψ, Q, N, hcdef, hQ, hτ⟩

end FarTopology.InstantonClosed

end
