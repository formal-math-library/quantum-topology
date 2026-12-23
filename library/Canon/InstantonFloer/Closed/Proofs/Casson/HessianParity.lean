/-
The parity of the flow of shifted Hessians from finite borders.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOpen
import Canon.InstantonFloer.Closed.Proofs.Spectral.CompactFlowBridge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.RegularParity

/-!
# The parity of a spectral flow of shifted Hessians

Borders of the shifted Hessians along a continuous path of connections and perturbations, given on
smooth pairs, turn the parity of the spectral flow into the signs of two finite Schur complements.

## Main results

* `FarTopology.InstantonClosed.Casson.parity_shiftedHessian_of_borders`: the parity.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {B : ℝ → Form M} {p : ℝ → P.Element}

/-- A shifted Hessian is solvable. -/
theorem solvableOperator_shiftedEnd (π : P.Element) (δ : ℝ) {A : Form M} (hA : IsConnection A) :
    SpectralFlow.SolvableOperator (shiftedEnd P π δ hA) :=
  solvableOperator_sub_smul (solvableOperator_hessianEnd P π hA)
    (regularOperator_shiftedEnd P π δ hA)

/-- Hessians at two connections for two perturbations differ by a term of order zero. -/
theorem isJetBounded_hessianEnd_sub_element {a A : Form M} (ha : IsConnection a)
    (π q : P.Element) (hA : IsConnection A) :
    IsJetBounded (hessianEnd P q hA - hessianEnd P π ha) := by
  have h : hessianEnd P q hA - hessianEnd P π ha =
      (hessianEnd P q hA - hessianEnd P q ha) + gradientDerivEnd P (q - π) ha :=
    LinearMap.ext fun u => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, ← hessianEnd_sub_element]
      abel
  rw [h]
  exact (isJetBounded_hessianEnd_sub ha P q hA).add (isJetBounded_gradientDerivEnd P (q - π) ha)

/-- The extension of that difference moves continuously with connection and perturbation. -/
theorem continuous_extension_hessianEnd_sub_element {a : Form M} (ha : IsConnection a)
    (π : P.Element) (hB : ∀ t, IsConnection (B t))
    (hc : ∀ i, Continuous fun q : ℝ × M => B q.1 i q.2) (hp : Continuous p) :
    Continuous fun t => (isJetBounded_hessianEnd_sub_element ha π (p t) (hB t)).extension := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le_add (P := P) (p t)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hρ : 0 < ε / (4 * (C + 1)) := by positivity
  filter_upwards [eventually_forall_norm_sub_le hc t hρ,
    Metric.tendsto_nhds.1 (hp.tendsto t) _ hρ] with s hs hs'
  rw [dist_eq_norm] at hs'
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
      Completion.norm_coe, Completion.norm_coe, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_sub_sub_cancel_right]
    refine (hC (p s) (hB t) (hB s) _ hρ hs u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc C * (ε / (4 * (C + 1)) + ‖p s - p t‖) ≤ C * (2 * (ε / (4 * (C + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
      _ ≤ ε / 2 := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith

/-- **The parity of the flow of shifted Hessians**: if borders `U`, `V`, `N` leave no kernel along
a continuous path of connections and perturbations and `G` solves `L G = U` at its ends, where the
shifted Hessians have no kernel, the flow is even exactly if the determinants of `N - V G` have
one sign at the ends. -/
theorem parity_shiftedHessian_of_borders {α β δ : ℝ} (hαβ : α ≤ β)
    (hB : ∀ t, IsConnection (B t)) (hc : ∀ i, Continuous fun q : ℝ × M => B q.1 i q.2)
    (hp : Continuous p) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : ℝ → W →ₗ[ℝ] PairFields e} (hU : ∀ w, Continuous fun t => U t w)
    {V : ℝ → PairFields e →L[ℝ] W} (hV : Continuous V) {N : ℝ → W →L[ℝ] W} (hN : Continuous N)
    (hinj : ∀ t ∈ Icc α β, ∀ u w, shiftedEnd P (p t) δ (hB t) u + U t w = 0 →
      V t u + N t w = 0 → u = 0 ∧ w = 0)
    (hα : Function.Injective (shiftedEnd P (p α) δ (hB α)))
    (hβ : Function.Injective (shiftedEnd P (p β) δ (hB β)))
    {Ga Gb : W →ₗ[ℝ] PairFields e} (hGa : ∀ w, shiftedEnd P (p α) δ (hB α) (Ga w) = U α w)
    (hGb : ∀ w, shiftedEnd P (p β) δ (hB β) (Gb w) = U β w)
    {n : ℤ} (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P (p t) δ (B t)) α β n) :
    0 < (-1 : ℝ) ^ n *
      (LinearMap.det ((N α : W →ₗ[ℝ] W) - (V α : PairFields e →ₗ[ℝ] W) ∘ₗ Ga) *
        LinearMap.det ((N β : W →ₗ[ℝ] W) - (V β : PairFields e →ₗ[ℝ] W) ∘ₗ Gb)) := by
  set T' : ℝ → Module.End ℝ (PairFields e) := fun t => shiftedEnd P (p t) δ (hB t)
  have hT' : ∀ t, SpectralFlow.SolvableOperator (T' t) := fun t =>
    solvableOperator_shiftedEnd (p t) δ (hB t)
  obtain ⟨D, hDc, hDs, hDi, hDT⟩ := exists_completion_inverse (hT' α) hα
  set L := fun t => (isJetBounded_hessianEnd_sub_element (hB α) (p α) (p t) (hB t)).extension
  have hLT : ∀ t (u : PairFields e), L t (u : Completion (PairFields e)) =
      (T' t u : Completion (PairFields e)) - (T' α u : Completion (PairFields e)) := fun t u => by
    rw [IsJetBounded.extension_coe, ← Completion.coe_sub]
    simp only [T', shiftedEnd, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  have hLc : Continuous L := continuous_extension_hessianEnd_sub_element (hB α) (p α) hB hc hp
  obtain ⟨m, hm⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (S := PairFields e) (V := PairFields e) (T := T') (D := fun t => (T' t).toPMap ⊤) hαβ
    LinearMap.id Function.injective_id (fun t _ μ => (Submodule.map_id _).symm)
    (fun t _ => (hT' t).toRegularOperator)
    fun t _ ε hε => by
      filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.1 (hLc.tendsto t)).eventually
        (Iio_mem_nhds hε)).filter_mono nhdsWithin_le_nhds] with s hs v
      have h := (L s - L t).le_opNorm (v : Completion (PairFields e))
      rw [sub_apply, hLT, hLT, sub_sub_sub_cancel_right, ← Completion.coe_sub,
        Completion.norm_coe, Completion.norm_coe] at h
      exact h.trans (mul_le_mul (le_of_lt hs) (le_add_of_nonneg_right (norm_nonneg _))
        (norm_nonneg _) hε.le)
  obtain rfl : n = m := hn.unique (SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq
    (S := PairFields e) (V := Pair M) (toPair (e := e)) (toPair_injective (e := e))
    (T := fun t => (T' t).toPMap ⊤)
    (fun t μ => eigenspace_shiftedHessian P (p t) δ (hB t) μ) hm)
  exact flow_parity_of_regular_path hDc hDs hDi hDT hT' hLc
    (fun t => IsJetBounded.inner_extension _ ((solvableOperator_hessianEnd P (p t)
      (hB t)).isSymmetric.sub (solvableOperator_hessianEnd P (p α) (hB α)).isSymmetric))
    hLT hU hV hN hαβ hinj hα hβ hGa hGb hm

end FarTopology.InstantonClosed.Casson
