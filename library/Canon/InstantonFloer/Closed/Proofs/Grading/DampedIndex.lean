/-
The index of the damped equation of interpolating data in flows to its ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexZero
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleArrival
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDampedPath

/-!
# The index with damped ends

With a damping the ends of the equation of interpolating data are Hessians shifted in the
functions.  Their Green operators exist where these are injective, so the index is the sum of the
indices from each end to a small shift of the extended Hessian at the trivial connection.  Each of
these is minus the flow along any path of shifted Hessians that the two operators reach without a
kernel.

## Main results

* `FarTopology.InstantonClosed.index_eq_neg_flow_of_path`: an index as a flow along a path.
* `FarTopology.InstantonClosed.index_damped_leave`: the side that leaves a damped end.
* `FarTopology.InstantonClosed.index_damped_arrive`: the side that arrives at one.
* `FarTopology.InstantonClosed.exists_pathIndex_damped_eq_add`: the index is their sum.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator RegularOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section Path

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- The derivative of the gradient is homogeneous in the perturbation. -/
theorem gradientDerivEnd_smul_element (c : ℝ) {A : Form M} (hA : IsConnection A) :
    gradientDerivEnd P (c • π) hA = c • gradientDerivEnd P π hA := by
  refine LinearMap.ext fun u => toPair_injective ?_
  have hb := (isSmoothPair_toPair u).2.2
  simp only [gradientDerivEnd, LinearMap.smul_apply, map_smul, toPair_liftPairMap, Prod.smul_mk,
    smul_zero, Prod.mk.injEq, true_and]
  funext a x
  refine ((((hasDerivAt_gradient_zero P π hA hb a x).const_smul c)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)).deriv
  simp [gradient_smul_element P c π (hA.add (hb.smul s))]

/-- **An index as a flow.**  The index from `Ta` to `Tb` is minus the flow along a path of shifted
Hessians which both reach along segments without a kernel. -/
theorem index_eq_neg_flow_of_path {Ta Tb : End ℝ (PairFields e)} (hTa : SolvableOperator Ta)
    (hTb : SolvableOperator Tb) {c : Form M} (hc : IsConnection c)
    (hJ : IsJetBounded (hessianEnd P π hc - Ta))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Ba Bb : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBa : ∀ u : PairFields e, Ba u =
      ((extendedHessianEnd isConnection_trivial u - Ta u : PairFields e) :
        Completion (PairFields e)))
    (hBb : ∀ u : PairFields e, Bb u =
      ((extendedHessianEnd isConnection_trivial u - Tb u : PairFields e) :
        Completion (PairFields e)))
    (hm : Tendsto B atBot (𝓝 Ba)) (hp : Tendsto B atTop (𝓝 Bb))
    {G : ℝ → Form M} (hG : ∀ t, IsConnection (G t))
    (hGc : ∀ i, Continuous fun p : ℝ × M => G p.1 i p.2)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hsega : ∀ u ∈ Icc (0 : ℝ) 1,
      RegularOperator ((1 - u) • Ta + u • shiftedHessianEnd P π (hG 0) (a 0) (b 0)) ∧
        Function.Injective ((1 - u) • Ta + u • shiftedHessianEnd P π (hG 0) (a 0) (b 0) :
          End ℝ (PairFields e)))
    (hsegb : ∀ u ∈ Icc (0 : ℝ) 1,
      RegularOperator ((1 - u) • Tb + u • shiftedHessianEnd P π (hG 1) (a 1) (b 1)) ∧
        Function.Injective ((1 - u) • Tb + u • shiftedHessianEnd P π (hG 1) (a 1) (b 1) :
          End ℝ (PairFields e)))
    {m : ℤ} (hflow : SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π (hG t) (a t) (b t)).toPMap ⊤) 0 1 m) :
    Cylinder.index toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial)) B = -m := by
  have hia : Function.Injective Ta := by
    simpa using (hsega 0 (left_mem_Icc.2 zero_le_one)).2
  have hib : Function.Injective Tb := by
    simpa using (hsegb 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨E, K, hEc, hEs, hEi, hET, hKs, hK, hind⟩ := exists_index_eq_neg_segmentFlow hTa hia
    hTb hib (isSymmetric_extendedHessianEnd isConnection_trivial) (i := toCompletion)
    (fun _ => rfl) hBa hBb hm hp
  obtain ⟨⟨L, hLc, hLs, hLT⟩, -⟩ := exists_shiftedPathTerms P π hc 0 hG hGc ha hb
  have h00 : shiftedHessianEnd P π hc 0 0 = hessianEnd P π hc := by simp [shiftedHessianEnd]
  rw [hind, segmentFlow_eq_of_regular_path (S := PairFields e) hEc hEs hEi hET hKs
    (L := fun t => L t + hJ.extension) (hLc.add continuous_const)
    (fun t x y => by
      rw [add_apply, add_apply, inner_add_left, inner_add_right, hLs,
        IsJetBounded.inner_extension _ ((solvableOperator_hessianEnd P π hc).isSymmetric.sub
          hTa.isSymmetric)])
    (T' := fun t => shiftedHessianEnd P π (hG t) (a t) (b t))
    (fun t => (solvableOperator_shiftedHessianEnd (hG t) (a t) (b t)).toRegularOperator)
    (fun t u => by
      rw [add_apply, hLT, h00, IsJetBounded.extension_coe, LinearMap.sub_apply, Completion.coe_sub]
      abel)
    hK hsega hsegb hflow]

/-- The segment from the extended Hessian less `c` to the Hessian of the shift `c`, both at the
trivial connection. -/
theorem regular_and_injective_trivial_segment {c : ℝ}
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (hessianEnd P (s • π)
      (isConnection_trivial (M := M)) - c • LinearMap.id : End ℝ (PairFields e)))
    {A : Form M} (hA : IsConnection A) (h0 : A = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    RegularOperator ((1 - u) •
        (extendedHessianEnd (e := e) isConnection_trivial - c • LinearMap.id) +
        u • shiftedHessianEnd P π hA (-c) (-c) : End ℝ (PairFields e)) ∧
      Function.Injective ((1 - u) •
        (extendedHessianEnd (e := e) isConnection_trivial - c • LinearMap.id) +
        u • shiftedHessianEnd P π hA (-c) (-c) : End ℝ (PairFields e)) := by
  subst h0
  rw [← shiftedEnd_eq_shiftedHessianEnd, shiftedEnd,
    show ((1 - u) • (extendedHessianEnd (e := e) isConnection_trivial - c • LinearMap.id) +
      u • (hessianEnd P π hA - c • LinearMap.id) : End ℝ (PairFields e)) =
      hessianEnd P (u • π) hA - c • LinearMap.id by
      simp only [hessianEnd, gradientDerivEnd_smul_element]
      module]
  exact ⟨regularOperator_sub_smul_id (solvableOperator_hessianEnd P _ hA).toRegularOperator c,
    hgap u hu⟩

/-- The flow of the Hessians shifted by `c` read as a path of shifted Hessians. -/
theorem isSpectralFlow_shiftedHessianEnd_of_shiftedHessian {α β : Form M} {γ : ℝ → Form M}
    (hγ : IsPath α β γ) {c : ℝ} {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π c (γ t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π (hγ.2.2.1 t) (-c) (-c)).toPMap ⊤) 0 1 n := by
  obtain ⟨m, hm⟩ := (exists_shiftedPathTerms P π (hγ.2.2.1 0) 0 hγ.2.2.1
    (continuous_of_isPath hγ) (a := fun _ => -c) (b := fun _ => -c) continuous_const
    continuous_const).2
  have h := SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq (S := PairFields e) (V := Pair M)
    (toPair (e := e)) (toPair_injective (e := e))
    (T := fun t => (shiftedHessianEnd P π (hγ.2.2.1 t) (-c) (-c)).toPMap ⊤)
    (D := fun t => shiftedHessian P π c (γ t))
    (fun t μ => by
      rw [← shiftedEnd_eq_shiftedHessianEnd]
      exact eigenspace_shiftedHessian P π c (hγ.2.2.1 t) μ) hm
  rwa [h.unique hn] at hm

variable [ConnectedSpace M] {α : Form M} (hα : IsConnection α) (hαn : IsNondegenerate P π α)
  {p c : ℝ} (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (hessianEnd P (s • π)
    (isConnection_trivial (M := M)) - c • LinearMap.id : End ℝ (PairFields e)))
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

include hgap in
omit [ConnectedSpace M] in
/-- **The side that leaves a damped end** has the flow from the trivial connection as index, if the
segment from the damping to the shift has no kernel. -/
theorem index_damped_leave
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hα ((1 - u) * p + u * -c) (u * -c)))
    (hm : Tendsto B atBot (𝓝 (shiftedEndTerm P π hα p)))
    (hp : Tendsto B atTop (𝓝 (c • ContinuousLinearMap.id ℝ (Completion (PairFields e)))))
    {γ : ℝ → Form M} (hγ : IsPath 0 α γ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π c (γ t)) 0 1 n) :
    Cylinder.index toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial)) B = n := by
  have hγ' := isPath_segment hα (isConnection_trivial (M := M))
  obtain ⟨m, hm'⟩ := exists_isSpectralFlow_shiftedHessian P π c hγ'
  have hnm := eq_neg_of_isSpectralFlow_reverse P π hγ hγ' hn hm'
  rw [index_eq_neg_flow_of_path P π (solvableOperator_shiftedHessianEnd hα p 0)
    (solvableOperator_sub_smul_id (solvableOperator_extendedHessianEnd isConnection_trivial) c) hα
    (c := α) (by
      rw [show hessianEnd P π hα - shiftedHessianEnd P π hα p 0 =
        (-p) • (functionEnd : End ℝ (PairFields e)) by simp [shiftedHessianEnd, neg_smul]]
      exact isJetBounded_functionEnd.smul _)
    (shiftedEndTerm_coe hα p) (Bb := c • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (fun u => by simp [← Completion.coe_smul]) hm hp hγ'.2.2.1 (continuous_of_isPath hγ')
    continuous_const continuous_const
    (fun u hu => regular_and_injective_segment P π hα (hγ'.2.2.1 0) hγ'.1 p _ _ u (hseg u hu))
    (fun u hu => regular_and_injective_trivial_segment P π hgap (hγ'.2.2.1 1) hγ'.2.1 hu)
    (isSpectralFlow_shiftedHessianEnd_of_shiftedHessian P π hγ' hm')]
  omega

omit [ConnectedSpace M] in
include hgap in
/-- **The side that arrives at a damped end** has minus the flow along a path of shifted Hessians
from the shift at the trivial connection as index. -/
theorem index_damped_arrive {β : Form M} (hβ : IsConnection β)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : Bm = c • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (hm : Tendsto B atBot (𝓝 Bm)) (hp : Tendsto B atTop (𝓝 (shiftedEndTerm P π hβ p)))
    {G : ℝ → Form M} (hG : ∀ t, IsConnection (G t))
    (hGc : ∀ i, Continuous fun p : ℝ × M => G p.1 i p.2) (h0 : G 0 = 0) (h1 : G 1 = β)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (ha0 : a 0 = -c) (hb0 : b 0 = -c)
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (shiftedHessianEnd P π hβ ((1 - u) * p + u * a 1) (u * b 1)))
    {m : ℤ} (hflow : SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π (hG t) (a t) (b t)).toPMap ⊤) 0 1 m) :
    Cylinder.index toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial)) B = -m :=
  index_eq_neg_flow_of_path P π
    (solvableOperator_sub_smul_id (solvableOperator_extendedHessianEnd isConnection_trivial) c)
    (solvableOperator_shiftedHessianEnd hβ p 0) isConnection_trivial (by
      rw [show (hessianEnd P π (isConnection_trivial (M := M)) -
        (extendedHessianEnd isConnection_trivial - c • LinearMap.id) : End ℝ (PairFields e)) =
        gradientDerivEnd P π isConnection_trivial + c • LinearMap.id by
          simp only [hessianEnd]
          abel]
      exact (isJetBounded_gradientDerivEnd P π _).add (IsJetBounded.one.smul c))
    (Ba := Bm) (fun u => by simp [hBm, ← Completion.coe_smul]) (shiftedEndTerm_coe hβ p) hm hp hG
    hGc ha hb
    (fun u hu => by rw [ha0, hb0]; exact regular_and_injective_trivial_segment P π hgap _ h0 hu)
    (fun u hu => regular_and_injective_segment P π hβ (hG 1) h1 p _ _ u (hseg u hu)) hflow

end Path

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [ConnectedSpace M] in
/-- **The Green operators of the damped ends.** -/
theorem exists_isEndOperator_dampedEnds {α β : Form M} {hα : IsConnection α} {hβ : IsConnection β}
    {dm dp : ℝ} (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
    (hβi : Function.Injective (shiftedHessianEnd P' π' hβ dp 0)) :
    ∃ Gp Gm, IsEndOperator toCompletion (movingHessian e H.frame 1)
        (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp)) Gp ∧
      IsEndOperator toCompletion (movingHessian e H.frame 0) (shiftedEndTerm P π hα dm) Gm := by
  obtain ⟨μp, μm, hgp, hgm⟩ := exists_isEndGap_dampedEnds H hαn hβn hαi hβi
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hgm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  rw [show movingHessian e H.frame (-1) = movingHessian e H.frame 0 by
    rw [movingHessian, movingHessian, H.frame_left (-1) (by norm_num), H.frame_left 0 le_rfl]]
    at hGm
  exact ⟨Gp, Gm, hGp, hGm⟩

/-- **The index with damped ends is the sum over the ends** for every small shift. -/
theorem exists_pathIndex_damped_eq_add (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {α β : Form M} {hα : IsConnection α} {hβ : IsConnection β} {dm dp : ℝ}
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β)
    (hαi : Function.Injective (shiftedHessianEnd P π hα dm 0))
    (hβi : Function.Injective (shiftedHessianEnd P' π' hβ dp 0))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hm : Tendsto B atBot (𝓝 (shiftedEndTerm P π hα dm)))
    (hp : Tendsto B atTop
      (𝓝 (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp)))) :
    ∃ c₀ > 0, ∀ c ∈ Ioc (0 : ℝ) c₀,
      pathIndex toCompletion (movingHessian e H.frame) B =
        Cylinder.index toCompletion
            (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial))
            (stepPath (shiftedEndTerm P π hα dm) (c • ContinuousLinearMap.id ℝ _)) +
          Cylinder.index toCompletion (movingHessian e H.frame 1)
            (stepPath (c • ContinuousLinearMap.id ℝ _)
              (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ dp))) := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_gap_frameHessian hM H.frame H.smooth_frame
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨Gp, Gm, hGp, hGm⟩ := exists_isEndOperator_dampedEnds H hαn hβn hαi hβi
  rw [show (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial)) =
    movingHessian e H.frame 0 by rw [movingHessian, H.frame_left 0 le_rfl, frameHessian_self]]
  refine pathIndex_eq_add_of_rest (inner_movingHessian H.frame)
    (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame)
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [movingHessian, movingHessian, H.frame_right t ht, H.frame_right 1 le_rfl])
    (fun σ hσ φ hφ => ?_) hGp hGm hp hm (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
  have h0 : (frameHessian e (H.frame σ) - c • LinearMap.id : End ℝ (PairFields e)) φ = 0 := by
    refine Completion.coe_injective (PairFields e) ?_
    simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply] at hφ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
      Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
    exact neg_add_eq_zero.1 hφ
  rw [hgap σ hσ c hc.1.ne' (by rw [abs_of_pos hc.1]; exact hc.2) (h0.trans (map_zero _).symm),
    map_zero]

end FarTopology.InstantonClosed

end
