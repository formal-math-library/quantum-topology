/-
The index at the two ends of a continuation path through the trivial connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameEnds
import Canon.InstantonFloer.Closed.Proofs.Grading.ScaledFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCompletion
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCongr

/-!
# Indices at the trivial connection

Let the shift `c` keep the Hessians at the trivial connection of `s • π`, less `c`,
injective for `s` in `[0, 1]`.  The equation of the extended Hessian at the trivial connection with
terms that go from the Hessian of an irreducible critical point `α` to the number `c` then has the
flow from the trivial connection to `α` as index.  With terms that go from `c` to the Hessian of
`β` it has minus the flow to `β`, also when it is read through the fields of another frame.

## Main results

* `FarTopology.InstantonClosed.index_eq_flow`: the side that leaves `α`.
* `FarTopology.InstantonClosed.index_eq_neg_flow`: the side that arrives at `β`.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- A solvable operator less a multiple of the identity is solvable. -/
theorem solvableOperator_sub_smul_id {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) (c : ℝ) :
    SolvableOperator (T - c • LinearMap.id : End ℝ S) where
  toRegularOperator := regularOperator_sub_smul_id hT.toRegularOperator c
  exists_tendsto_source μ f u hu hw := hT.exists_tendsto_source (μ + c) f u hu fun v => by
    simpa [add_smul, sub_sub, add_comm] using hw v

omit [T2Space M] in
/-- The zero perturbation leaves the extended Hessian. -/
theorem hessianEnd_zero {A : Form M} (hA : IsConnection A) :
    hessianEnd P (0 : P.Element) hA = extendedHessianEnd hA := by
  refine LinearMap.ext fun u => ?_
  have h := gradientDerivEnd_add_element P 0 0 hA u
  rw [add_zero] at h
  rw [hessianEnd, LinearMap.add_apply, add_eq_left]
  exact left_eq_add.1 h

/-- The flow from the trivial connection to a point and the flow back cancel. -/
theorem eq_neg_of_isSpectralFlow_reverse {α : Form M} {γ γ' : ℝ → Form M} (hγ : IsPath 0 α γ)
    (hγ' : IsPath α 0 γ') {δ : ℝ} {n m : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n)
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ' t)) 0 1 m) :
    n = -m := by
  have hC := isPath_segment (M := M) isConnection_trivial isConnection_trivial
  obtain ⟨k, hk⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  have h0 := hk.unique (isSpectralFlow_shiftedHessian_add P π δ hC hC hC hk hk)
  have h1 := hk.unique (isSpectralFlow_shiftedHessian_add P π δ hγ hγ' hC hn hm)
  omega

/-- One number below a shift serves as shift and as gap at the trivial connection, and so does
every smaller positive one. -/
theorem exists_shift_gap [ConnectedSpace M] (hπ : IsSmall P π) {δ : ℝ} (hδ : IsShift P π δ) :
    ∃ c₀ > 0, ∀ c ∈ Ioc 0 c₀, IsShift P π c ∧ ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective
      (hessianEnd P (s • π) (isConnection_trivial (M := M)) - c • LinearMap.id :
        End ℝ (PairFields e)) := by
  obtain ⟨c₁, hc₁, h⟩ := exists_gap_hessianEnd_trivial P hπ
  exact ⟨min c₁ δ, lt_min hc₁ hδ.1, fun c hc =>
    ⟨isShift_of_le P π hδ hc.1 (hc.2.trans (min_le_right _ _)), fun s hs => h s hs c hc.1.ne'
      (by rw [abs_of_pos hc.1]; exact hc.2.trans (min_le_left _ _))⟩⟩

omit [T2Space M] in
/-- The equation of the moving Hessian at a frame, read in the fields of that frame. -/
theorem exists_index_movingHessian_eq (e' : OrientedFrame o) {F : ℝ → OrientedFrame o} {t : ℝ}
    (ht : F t = e) {B : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e'))}
    {Lm Lp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hm : Tendsto B atBot (𝓝 Lm)) (hp : Tendsto B atTop (𝓝 Lp))
    {Lm' Lp' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hLm : ∀ v : PairFields e, Lm (Cylinder.frameFields e' e v : Completion (PairFields e')) =
      Cylinder.completionCongr (Cylinder.frameFields e' e) (Lm' v))
    (hLp : ∀ v : PairFields e, Lp (Cylinder.frameFields e' e v : Completion (PairFields e')) =
      Cylinder.completionCongr (Cylinder.frameFields e' e) (Lp' v)) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Tendsto B' atBot (𝓝 Lm') ∧ Tendsto B' atTop (𝓝 Lp') ∧
      Cylinder.index Cylinder.toCompletion (Cylinder.movingHessian e' F t) B =
        Cylinder.index Cylinder.toCompletion
          (-(Cylinder.toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial)) B' := by
  set U := Cylinder.completionCongr (Cylinder.frameFields e' e) with hU
  set u : Completion (PairFields e) →L[ℝ] Completion (PairFields e') :=
    U.toContinuousLinearEquiv.toContinuousLinearMap with hu
  set w : Completion (PairFields e') →L[ℝ] Completion (PairFields e) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap with hw
  have hcongr : Continuous fun L : Completion (PairFields e') →L[ℝ] Completion (PairFields e') =>
      w ∘L L ∘L u := by fun_prop
  have hlim : ∀ {L : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
      {L' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      (∀ v : PairFields e, L (Cylinder.frameFields e' e v : Completion (PairFields e')) =
        U (L' v)) → w ∘L L ∘L u = L' := fun h =>
    ContinuousLinearMap.ext fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v => simp [hu, hw, hU, h]
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun s => w ∘L B s ∘L u)
    (hcongr.comp B.continuous) (‖w‖ * (‖B‖ * ‖u‖)) (fun s =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
          (B.norm_coe_le_norm s) (norm_nonneg _))) (norm_nonneg _))),
    hlim hLm ▸ (hcongr.tendsto _).comp hm, hlim hLp ▸ (hcongr.tendsto _).comp hp, ?_⟩
  exact Cylinder.index_congr U (Cylinder.frameFields e' e).symm
    (Cylinder.frameFields e' e).symm.surjective (fun φ => by simp [hU])
    (fun φ => by simp [hU, Cylinder.movingHessian, ht, Cylinder.frameHessian_apply])
    (fun s x => by simp [hu, hw])

variable {α β : Form M} {c : ℝ} (e' : OrientedFrame o) {F : ℝ → OrientedFrame o} {t : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e'))}

/-- **The side that leaves `α`** has the flow from the trivial connection to `α` as index. -/
theorem index_eq_flow (ht : F t = e) (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hcs : IsShift P π c) (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (hessianEnd P (s • π)
      (isConnection_trivial (M := M)) - c • LinearMap.id : End ℝ (PairFields e)))
    {Bm : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBm : ∀ v : PairFields e, Bm (Cylinder.frameFields e' e v : Completion (PairFields e')) =
      (Cylinder.frameFields e' e (extendedHessianEnd isConnection_trivial v -
        hessianEnd P π hα.1.1 v) : Completion (PairFields e')))
    (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 (c • ContinuousLinearMap.id ℝ (Completion (PairFields e')))))
    {γ : ℝ → Form M} (hγ : IsPath 0 α γ) {δ : ℝ} (hδ : IsShift P π δ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n) :
    Cylinder.index Cylinder.toCompletion (Cylinder.movingHessian e' F t) B = n := by
  have hn' := isSpectralFlow_shiftedHessian_shift P π hγ (.inl rfl) (.inr hα) hδ hcs hn
  have hJ := ((Cylinder.isJetBounded_hessianEnd_sub isConnection_trivial P π hα.1.1).add
    (Cylinder.isJetBounded_gradientDerivEnd P π isConnection_trivial)).neg
  obtain ⟨B', hm', hp', hcong⟩ := exists_index_movingHessian_eq e' ht hm hp
    (Lm' := hJ.extension) (Lp' := c • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    (fun v => by
      rw [hBm, Cylinder.IsJetBounded.extension_coe, Cylinder.completionCongr_coe]
      congr 2
      simp only [hessianEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply]
      abel)
    (fun v => by simp)
  have hinjα : Function.Injective (hessianEnd P π hα.1.1) := by
    simpa using injective_hessianEnd_sub P π hα.1.1 hcs hα (c := 0) (left_mem_Icc.2 hcs.1.le)
  obtain ⟨D, K, hDc, hDs, hDi, hDT, hKs, hK, hind⟩ :=
    Cylinder.exists_index_eq_neg_segmentFlow (solvableOperator_hessianEnd P π hα.1.1) hinjα
      (solvableOperator_sub_smul_id (solvableOperator_extendedHessianEnd isConnection_trivial) c)
      (by simpa [hessianEnd_zero] using hgap 0 (left_mem_Icc.2 zero_le_one))
      (isSymmetric_extendedHessianEnd isConnection_trivial) (i := Cylinder.toCompletion)
      (fun _ => rfl)
      (fun v => by
        rw [Cylinder.IsJetBounded.extension_coe]
        congr 1
        simp only [hessianEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply]
        abel)
      (fun v => by simp [← Completion.coe_smul]) hm' hp'
  have hγ' := isPath_segment hα.1.1 (isConnection_trivial (M := M))
  have hflow := isSpectralFlow_shiftedHessian_segmentFlow_scaled P π hα.1.1 isConnection_trivial
    hγ' (d := c) (ra := 1) (ca := 0) (rb := 0) (cb := c)
    (fun u hu => injective_scaled_of_isShift P π hα.1.1 hcs hα (right_mem_Icc.2 hcs.1.le)
      (left_mem_Icc.2 hcs.1.le) hu)
    (fun u hu => by simpa [← add_mul] using hgap (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩)
    hDc hDs hDi (fun v => by simpa using hDT v) hKs
    (fun v => by simpa [hessianEnd_zero] using hK v)
  rw [hcong, hind, eq_neg_of_isSpectralFlow_reverse P π hγ hγ' hn' hflow]

/-- **The side that arrives at `β`** has minus the flow from the trivial connection to `β` as
index. -/
theorem index_eq_neg_flow (ht : F t = e) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    (hcs : IsShift P π c) (hgap : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (hessianEnd P (s • π)
      (isConnection_trivial (M := M)) - c • LinearMap.id : End ℝ (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ v : PairFields e, Bp (Cylinder.frameFields e' e v : Completion (PairFields e')) =
      (Cylinder.frameFields e' e (extendedHessianEnd isConnection_trivial v -
        hessianEnd P π hβ.1.1 v) : Completion (PairFields e')))
    (hm : Tendsto B atBot (𝓝 (c • ContinuousLinearMap.id ℝ (Completion (PairFields e')))))
    (hp : Tendsto B atTop (𝓝 Bp)) {γ : ℝ → Form M} (hγ : IsPath 0 β γ) {δ : ℝ}
    (hδ : IsShift P π δ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n) :
    Cylinder.index Cylinder.toCompletion (Cylinder.movingHessian e' F t) B = -n := by
  have hJ := ((Cylinder.isJetBounded_hessianEnd_sub isConnection_trivial P π hβ.1.1).add
    (Cylinder.isJetBounded_gradientDerivEnd P π isConnection_trivial)).neg
  obtain ⟨B', hm', hp', hcong⟩ := exists_index_movingHessian_eq e' ht hm hp
    (Lm' := c • ContinuousLinearMap.id ℝ (Completion (PairFields e))) (Lp' := hJ.extension)
    (fun v => by simp)
    (fun v => by
      rw [hBp, Cylinder.IsJetBounded.extension_coe, Cylinder.completionCongr_coe]
      congr 2
      simp only [hessianEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply]
      abel)
  have hinjβ : Function.Injective (hessianEnd P π hβ.1.1) := by
    simpa using injective_hessianEnd_sub P π hβ.1.1 hcs hβ (c := 0) (left_mem_Icc.2 hcs.1.le)
  obtain ⟨D, K, hDc, hDs, hDi, hDT, hKs, hK, hind⟩ :=
    Cylinder.exists_index_eq_neg_segmentFlow
      (solvableOperator_sub_smul_id (solvableOperator_extendedHessianEnd isConnection_trivial) c)
      (by simpa [hessianEnd_zero] using hgap 0 (left_mem_Icc.2 zero_le_one))
      (solvableOperator_hessianEnd P π hβ.1.1) hinjβ
      (isSymmetric_extendedHessianEnd isConnection_trivial) (i := Cylinder.toCompletion)
      (fun _ => rfl) (fun v => by simp [← Completion.coe_smul])
      (fun v => by
        rw [Cylinder.IsJetBounded.extension_coe]
        congr 1
        simp only [hessianEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply]
        abel)
      hm' hp'
  have hflow := isSpectralFlow_shiftedHessian_segmentFlow_scaled P π isConnection_trivial
    hβ.1.1 hγ (d := c) (ra := 0) (ca := c) (rb := 1) (cb := 0)
    (fun u hu => by simpa [← add_mul] using hgap (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩)
    (fun u hu => injective_scaled_of_isShift P π hβ.1.1 hcs hβ (right_mem_Icc.2 hcs.1.le)
      (left_mem_Icc.2 hcs.1.le) hu)
    hDc hDs hDi (fun v => by simpa [hessianEnd_zero] using hDT v) hKs
    (fun v => by simpa [hessianEnd_zero] using hK v)
  rw [hcong, hind,
    (isSpectralFlow_shiftedHessian_shift P π hγ (.inl rfl) (.inr hβ) hδ hcs hn).unique hflow]

end FarTopology.InstantonClosed
