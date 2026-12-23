/-
The flow of the shifted Hessians with the perturbation and the shift scaled at the ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.EndTerms
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.InstantonFloer.Closed.Proofs.Spectral.CompactFlowBridge
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade

/-!
# Flows with scaled ends

The Hessians along a path may carry a multiple `r • π` of the perturbation and a shift `c` that
move with the time.  If their ends stay injective while `(1, d)` is moved to `(ra, ca)` at the
start and to `(rb, cb)` at the end, the flow of the Hessians shifted by `d` is the flow through a
compact inverse from the scaled operator at the start to that at the end.  For a small
perturbation the trivial connection allows the move from `(1, d)` to `(0, c)`.

## Main results

* `FarTopology.InstantonClosed.isSpectralFlow_shiftedHessian_segmentFlow_scaled`: the flow.
* `FarTopology.InstantonClosed.injective_scaled_of_isShift`,
  `FarTopology.InstantonClosed.exists_injective_scaled_trivial`: the ends.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

omit [T2Space M] in
/-- The extensions of operators of order zero that move continuously move continuously. -/
theorem continuous_extension_of_eventually_le {X : Type*} [TopologicalSpace X]
    {K : X → End ℝ (PairFields e)}
    (hK : ∀ t, IsJetBounded (K t)) (hc : ∀ t, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 t, ∀ u : PairFields e,
      ‖K s u - K t u‖ ≤ ε * ‖u‖) : Continuous fun t => (hK t).extension := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc t (ε / 2) (half_pos hε)] with s hs
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
      Completion.norm_coe, Completion.norm_coe]
    exact hs u

/-- The Hessians with a moving multiple of the perturbation and a moving shift move continuously
in square mean. -/
theorem eventually_norm_scaledEnd_sub_le {X : Type*} [TopologicalSpace X] {θ κ : X → ℝ}
    (hθ : Continuous θ) (hκ : Continuous κ) {B : X → Form M} (hB : ∀ x, IsConnection (B x))
    (hc : ∀ i, Continuous fun p : X × M => B p.1 i p.2) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ v : PairFields e,
      ‖(hessianEnd P (θ y • π) (hB y) - κ y • LinearMap.id : End ℝ (PairFields e)) v -
        (hessianEnd P (θ x • π) (hB x) - κ x • LinearMap.id : End ℝ (PairFields e)) v‖ ≤
          ε * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_norm P
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P (θ x • π)
  have hρ : 0 < ε / 3 / (C + 1) := by positivity
  have h1 : Tendsto (fun y => K * ‖(θ y - θ x) • π‖) (𝓝 x) (𝓝 0) := by
    have h : Continuous fun y => K * ‖(θ y - θ x) • π‖ := by fun_prop
    simpa using h.tendsto x
  have h2 : Tendsto (fun y => |κ y - κ x|) (𝓝 x) (𝓝 0) := by
    have h : Continuous fun y => |κ y - κ x| := by fun_prop
    simpa using h.tendsto x
  filter_upwards [eventually_forall_norm_sub_le hc x hρ,
    h1.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε / 3)),
    h2.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε / 3))] with y hy hy1 hy2 v
  have he : (hessianEnd P (θ y • π) (hB y) - κ y • LinearMap.id : End ℝ (PairFields e)) v -
      (hessianEnd P (θ x • π) (hB x) - κ x • LinearMap.id : End ℝ (PairFields e)) v =
      gradientDerivEnd P ((θ y - θ x) • π) (hB y) v +
        (hessianEnd P (θ x • π) (hB y) v - hessianEnd P (θ x • π) (hB x) v) -
          (κ y - κ x) • v := by
    rw [sub_smul (θ y), ← hessianEnd_sub_element]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((hK _ (hB y) v).trans (mul_le_mul_of_nonneg_right hy1 (norm_nonneg v)))
      (hC (hB x) (hB y) _ hρ hy v))) ?_).trans_eq
        (b := ε / 3 * ‖v‖ + C * (ε / 3 / (C + 1)) * ‖v‖ + ε / 3 * ‖v‖) rfl) |>.trans ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hy2 (norm_nonneg v)
  · have h : C * (ε / 3 / (C + 1)) ≤ ε / 3 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

/-- **The flow with scaled ends.**  If the ends stay injective while the multiple of the
perturbation and the shift move from `(1, d)` to `(ra, ca)` and to `(rb, cb)`, the flow of the
Hessians shifted by `d` is that through the inverse of the scaled operator at the start. -/
theorem isSpectralFlow_shiftedHessian_segmentFlow_scaled {a b : Form M} (ha : IsConnection a)
    (hb : IsConnection b) {B : ℝ → Form M} (hB : IsPath a b B) {d ra rb ca cb : ℝ}
    (hinja : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective
      (hessianEnd P ((1 - u + u * ra) • π) ha - ((1 - u) * d + u * ca) • LinearMap.id :
        End ℝ (PairFields e)))
    (hinjb : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective
      (hessianEnd P ((1 - u + u * rb) • π) hb - ((1 - u) * d + u * cb) • LinearMap.id :
        End ℝ (PairFields e)))
    {D K : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (hDc : IsCompactOperator D)
    (hDs : (D : End ℝ (Completion (PairFields e))).IsSymmetric) (hDi : Function.Injective D)
    (hDT : ∀ u : PairFields e, D ((hessianEnd P (ra • π) ha - ca • LinearMap.id :
      End ℝ (PairFields e)) u : Completion (PairFields e)) = (u : Completion (PairFields e)))
    (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hK : ∀ u : PairFields e, K (u : Completion (PairFields e)) =
      ((hessianEnd P (rb • π) hb - cb • LinearMap.id : End ℝ (PairFields e)) u :
        Completion (PairFields e)) -
      ((hessianEnd P (ra • π) ha - ca • LinearMap.id : End ℝ (PairFields e)) u :
        Completion (PairFields e))) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π d (B t)) 0 1
      (SpectralFlow.segmentFlow D
        (fun L => ContinuousLinearMap.id ℝ (Completion (PairFields e)) + L ∘L D) 0 K) := by
  set T : ℝ → ℝ → End ℝ (PairFields e) := fun u t =>
    hessianEnd P ((1 - u + u * ((1 - t) * ra + t * rb)) • π) (hB.2.2.1 t) -
      ((1 - u) * d + u * ((1 - t) * ca + t * cb)) • LinearMap.id with hT
  have hreg : ∀ u t, SpectralFlow.RegularOperator (T u t) := fun u t =>
    regularOperator_sub_smul_id (solvableOperator_hessianEnd P _ _).toRegularOperator _
  have hzero : ∀ t, T 0 t = shiftedEnd P π d (hB.2.2.1 t) := fun t => by
    simp [hT, shiftedEnd]
  have hends : ∀ u, T u 0 = (hessianEnd P ((1 - u + u * ra) • π) ha -
      ((1 - u) * d + u * ca) • LinearMap.id : End ℝ (PairFields e)) ∧
      T u 1 = (hessianEnd P ((1 - u + u * rb) • π) hb -
      ((1 - u) * d + u * cb) • LinearMap.id : End ℝ (PairFields e)) := fun u => by
    constructor <;> simp only [hT, hB.1, hB.2.1, sub_zero, one_mul, zero_mul, add_zero, sub_self,
      zero_add]
  obtain ⟨n, hn⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (S := PairFields e) (V := PairFields e) (T := fun t => T 0 t)
    (D := fun t => (T 0 t).toPMap ⊤) zero_le_one LinearMap.id
    Function.injective_id (fun t _ μ => (Submodule.map_id _).symm) (fun t _ => hreg 0 t)
    fun t _ ε hε => by
      simp only [hzero]
      exact (eventually_norm_shiftedEnd_sub_le P π d hB.2.2.1 (continuous_of_isPath hB)
        t hε).filter_mono nhdsWithin_le_nhds
  have hcont : ∀ (q : ℝ × ℝ), ∀ ε > (0 : ℝ), ∀ᶠ p in 𝓝 q, ∀ v : PairFields e,
      ‖T p.1 p.2 v - T q.1 q.2 v‖ ≤ ε * ‖v‖ := fun q ε hε =>
    eventually_norm_scaledEnd_sub_le P π
      (θ := fun p : ℝ × ℝ => 1 - p.1 + p.1 * ((1 - p.2) * ra + p.2 * rb))
      (κ := fun p : ℝ × ℝ => (1 - p.1) * d + p.1 * ((1 - p.2) * ca + p.2 * cb)) (by fun_prop)
      (by fun_prop) (B := fun p : ℝ × ℝ => B p.2) (fun p => hB.2.2.1 p.2)
      (fun i => (continuous_of_isPath hB i).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) q hε
  have hcount : ∀ {S' : End ℝ (PairFields e)}, Function.Injective S' →
      SpectralFlow.eigenCount (S'.toPMap ⊤) {0} = 0 := fun {S'} hS' => by
    have he : SpectralFlow.eigenspace (S'.toPMap ⊤) 0 = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v hv => hS' (by
        rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul] at hv
        rw [map_zero]; exact hv)
    rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, he, finrank_bot]
  have h1 : SpectralFlow.IsSpectralFlow (fun t => (T 1 t).toPMap ⊤) 0 1 n := by
    refine SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_one LinearMap.id
      Function.injective_id (D := fun u t => (T u t).toPMap ⊤) (T := T)
      (fun u _ t _ μ => (Submodule.map_id _).symm) (fun u _ t _ => hreg u t)
      (fun u _ t _ ε hε => ?_) (fun u hu => ?_) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) hn
    · exact ((hcont (u, t) ε hε).filter_mono nhdsWithin_le_nhds).mono fun p hp v =>
        (hp v).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)
    · have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
      refine ⟨?_, ?_⟩
      · rw [hcount ((hends u).1 ▸ hinja u hu), hcount ((hends 0).1 ▸ hinja 0 h0)]
      · rw [hcount ((hends u).2 ▸ hinjb u hu), hcount ((hends 0).2 ▸ hinjb 0 h0)]
  have hone := right_mem_Icc.2 (zero_le_one' ℝ)
  have hTa : T 1 0 = (hessianEnd P (ra • π) ha - ca • LinearMap.id : End ℝ (PairFields e)) := by
    simp [(hends 1).1]
  have hTb : T 1 1 = (hessianEnd P (rb • π) hb - cb • LinearMap.id : End ℝ (PairFields e)) := by
    simp [(hends 1).2]
  have hJ : ∀ t, IsJetBounded (T 1 t - T 1 0) := fun t => by
    simp only [hT, sub_self, zero_add, one_mul, zero_mul, sub_zero, add_zero]
    set r := (1 - t) * ra + t * rb
    have hsplit : (hessianEnd P (r • π) (hB.2.2.1 t) -
        ((1 - t) * ca + t * cb) • LinearMap.id : End ℝ (PairFields e)) -
        (hessianEnd P (ra • π) (hB.2.2.1 0) - ca • LinearMap.id) =
        (hessianEnd P (r • π) (hB.2.2.1 t) - hessianEnd P (r • π) (hB.2.2.1 0)) +
          gradientDerivEnd P (r • π - ra • π) (hB.2.2.1 0) +
            (-((1 - t) * ca + t * cb - ca)) • (1 : End ℝ (PairFields e)) :=
      LinearMap.ext fun v => by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply, Module.End.one_apply, ← hessianEnd_sub_element]
        module
    rw [hsplit]
    exact ((isJetBounded_hessianEnd_sub (hB.2.2.1 0) P _ (hB.2.2.1 t)).add
      (isJetBounded_gradientDerivEnd P _ _)).add (IsJetBounded.one.smul _)
  have hLc : Continuous fun t => (hJ t).extension :=
    continuous_extension_of_eventually_le hJ fun t ε hε => by
      have hline : Continuous fun s : ℝ => ((1 : ℝ), s) := by fun_prop
      filter_upwards [(hline.tendsto t).eventually (hcont (1, t) ε hε)] with s hs v
      simpa [LinearMap.sub_apply] using hs v
  have hsym : ∀ u t, (T u t).IsSymmetric := fun u t => (hreg u t).isSymmetric
  rw [segmentFlow_eq_of_regular_path (S := PairFields e) hDc hDs hDi hDT hKs hLc
    (fun t => IsJetBounded.inner_extension _ ((hsym 1 t).sub (hsym 1 0))) (fun t => hreg 1 t)
    (fun t u => by rw [IsJetBounded.extension_coe, LinearMap.sub_apply, Completion.coe_sub, hTa])
    hK (fun u _ => by
      rw [← hTa, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨hreg 1 0, (hends 1).1 ▸ hinja 1 hone⟩)
    (fun u _ => by
      rw [← hTb, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨hreg 1 1, (hends 1).2 ▸ hinjb 1 hone⟩) h1]
  simp only [hzero] at hn
  exact SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq (S := PairFields e) (V := Pair M)
    (toPair (e := e)) (toPair_injective (e := e))
    (T := fun t => (shiftedEnd P π d (hB.2.2.1 t)).toPMap ⊤)
    (fun t μ => eigenspace_shiftedHessian P π d (hB.2.2.1 t) μ) hn

omit [T2Space M] in
/-- An irreducible critical point allows every move of the shift up to one that it sees. -/
theorem injective_scaled_of_isShift {A : Form M} (hA : IsConnection A) {δ d c : ℝ}
    (hδ : IsShift P π δ) (hend : A ∈ criticalSet P π ∧ IsIrreducible e A) (hd : d ∈ Icc 0 δ)
    (hc : c ∈ Icc 0 δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (hessianEnd P ((1 - u + u * 1) • π) hA -
      ((1 - u) * d + u * c) • LinearMap.id : End ℝ (PairFields e)) := by
  rw [mul_one, sub_add_cancel, one_smul]
  exact injective_hessianEnd_sub P π hA hδ hend
    ⟨add_nonneg (mul_nonneg (by linarith [hu.2]) hd.1) (mul_nonneg hu.1 hc.1),
      by nlinarith [hd.2, hc.2, hu.1, hu.2]⟩

/-- **The move at the trivial connection.**  For a small perturbation one number `c₀ > 0` allows
the move of the multiple and the shift from `(1, c)` to `(0, c)` for all `c` in `(0, c₀]`. -/
theorem exists_injective_scaled_trivial [ConnectedSpace M] (hπ : IsSmall P π) :
    ∃ c₀ > 0, ∀ c ∈ Ioc 0 c₀, ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective
      (hessianEnd P ((1 - u + u * 0) • π) (isConnection_trivial (M := M)) -
        ((1 - u) * c + u * c) • LinearMap.id : End ℝ (PairFields e)) := by
  obtain ⟨c₀, hc₀, h⟩ := exists_gap_hessianEnd_trivial P hπ
  refine ⟨c₀, hc₀, fun c hc u hu => ?_⟩
  rw [mul_zero, add_zero, show (1 - u) * c + u * c = c by ring]
  exact h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ c hc.1.ne'
    (by rw [abs_of_pos hc.1]; exact hc.2)

end FarTopology.InstantonClosed
