/-
The energy of a trajectory is fixed by its index.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.InstantonFloer.Closed.Proofs.Spectral.Conjugation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger

/-!
# Energy against index

A gauge transformation shifts the perturbed functional by its degree and, by hypothesis, the flow
along a loop is eight times the degree.  So along paths between two fixed classes the flow plus
eight times the drop of the functional is constant.  Two trajectories between these classes have
energies that differ by `2π² k` and flows that differ by `8 k`, and trajectories of one index have
one energy.

## Main results

* `FarTopology.InstantonClosed.flow_add_drop_eq`: flow plus eight times the drop is constant.
* `FarTopology.InstantonClosed.exists_int_energy_eq_add`: the energies of two trajectories.
* `FarTopology.InstantonClosed.exists_energy_eq_of_flow_eq`: equal flows give equal energies.
-/

open Set MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

variable {δ : ℝ}
  (flow_gauge : ∀ g ∈ gaugeGroup M, ∀ L, IsPath 0 (gaugeTransform e g 0) L → ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (L t)) 0 1 n ∧
      (n : ℝ) = 8 * gaugeDegree e g)

include flow_gauge

/-- The flow from a connection to its transform is eight times the degree. -/
theorem flow_eq_mul_gaugeDegree {A : Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {B : ℝ → Form M} (hB : IsPath A (gaugeTransform e g A) B) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    (n : ℝ) = 8 * gaugeDegree e g := by
  have hL := isPath_segment isConnection_trivial
    (isConnection_gaugeTransform e hg isConnection_trivial)
  obtain ⟨m, hm, hdeg⟩ := flow_gauge g hg _ hL
  rw [h.unique (isSpectralFlow_loop P π δ hg hB hL hm), hdeg]

/-- **The flow plus eight times the drop of the functional does not change** if both ends move by
gauge transformations. -/
theorem flow_add_drop_eq {α β : Form M} {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hh : h ∈ gaugeGroup M) {B B' : ℝ → Form M} (hB : IsPath α β B)
    (hB' : IsPath (gaugeTransform e g α) (gaugeTransform e h β) B') {n m : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n)
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B' t)) 0 1 m) :
    (m : ℝ) + 8 * (perturbedChernSimons P π (gaugeTransform e g α) -
        perturbedChernSimons P π (gaugeTransform e h β)) =
      n + 8 * (perturbedChernSimons P π α - perturbedChernSimons P π β) := by
  have hα : IsConnection α := hB.1 ▸ hB.2.2.1 0
  have hβ : IsConnection β := hB.2.1 ▸ hB.2.2.1 1
  have hgβ := isConnection_gaugeTransform e hg hβ
  have hhβ := isConnection_gaugeTransform e hh hβ
  -- the segments from `β` to its two transforms and between these
  obtain ⟨k₁, hk₁⟩ := exists_isSpectralFlow_shiftedHessian P π δ (isPath_segment hβ hgβ)
  obtain ⟨k₂, hk₂⟩ := exists_isSpectralFlow_shiftedHessian P π δ (isPath_segment hβ hhβ)
  obtain ⟨k, hk⟩ := exists_isSpectralFlow_shiftedHessian P π δ (isPath_segment hgβ hhβ)
  have h2 := hk₂.unique (isSpectralFlow_shiftedHessian_add P π δ (isPath_segment hβ hgβ)
    (isPath_segment hgβ hhβ) (isPath_segment hβ hhβ) hk₁ hk)
  have hsum := hm.unique (isSpectralFlow_shiftedHessian_add P π δ (isPath_gaugeTransform hg hB)
    (isPath_segment hgβ hhβ) hB' (isSpectralFlow_gaugeTransform P π δ hg hB.2.2.1 hn) hk)
  have e₁ := flow_eq_mul_gaugeDegree P π flow_gauge hg (isPath_segment hβ hgβ) hk₁
  have e₂ := flow_eq_mul_gaugeDegree P π flow_gauge hh (isPath_segment hβ hhβ) hk₂
  rw [h2] at e₂
  rw [perturbedChernSimons_gaugeTransform P π hα hg,
    perturbedChernSimons_gaugeTransform P π hβ hh, hsum]
  push_cast at e₂ ⊢
  linarith

/-- **Two trajectories between the same pair of classes**: the energies differ by `2π² k` and the
flows along them by `8 k`. -/
theorem exists_int_energy_eq_add {α β : Form M} {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hh : h ∈ gaugeGroup M) {A A' : ℝ → Form M} (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π (gaugeTransform e g α) (gaugeTransform e h β) A')
    {B B' : ℝ → Form M} (hB : IsPath α β B)
    (hB' : IsPath (gaugeTransform e g α) (gaugeTransform e h β) B') {n m : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n)
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B' t)) 0 1 m) :
    ∃ k : ℤ, m = n - 8 * k ∧
      ∫ t, l2Inner e (formVelocity A' t) (formVelocity A' t) =
        (∫ t, l2Inner e (formVelocity A t) (formVelocity A t)) + 2 * Real.pi ^ 2 * k := by
  have hα : IsConnection α := hB.1 ▸ hB.2.2.1 0
  have hβ : IsConnection β := hB.2.1 ▸ hB.2.2.1 1
  have key := flow_add_drop_eq P π flow_gauge hg hh hB hB' hn hm
  obtain ⟨i, hi⟩ := exists_int_gaugeDegree_eq (e := e) hg
  obtain ⟨j, hj⟩ := exists_int_gaugeDegree_eq (e := e) hh
  rw [perturbedChernSimons_gaugeTransform P π hα hg,
    perturbedChernSimons_gaugeTransform P π hβ hh, hi, hj] at key
  refine ⟨i - j, Int.cast_injective (α := ℝ) (by push_cast; linarith), ?_⟩
  rw [(integral_energy hA hα hβ).2, (integral_energy hA' (isConnection_gaugeTransform e hg hα)
    (isConnection_gaugeTransform e hh hβ)).2, perturbedChernSimons_gaugeTransform P π hα hg,
    perturbedChernSimons_gaugeTransform P π hβ hh, hi, hj]
  push_cast
  ring

/-- **Trajectories of index one from one class to another have one energy**, if the flows along
them are equal. -/
theorem exists_energy_eq_of_flow_eq (d : OrientationData P π) (a b : IrreducibleCriticalClass P π)
    {c : ℤ} (hindex : ∀ p ∈ indexOneTrajectories d a b, ∀ B,
      IsPath (d.rep a) (gaugeTransform e p.2 (d.rep b)) B →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 c) :
    ∃ E : ℝ, ∀ p ∈ indexOneTrajectories d a b,
      ∫ t, l2Inner e (formVelocity p.1 t) (formVelocity p.1 t) = E := by
  rcases (indexOneTrajectories d a b).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · exact ⟨0, fun p hp => absurd (h ▸ hp) (Set.notMem_empty p)⟩
  refine ⟨2 * Real.pi ^ 2 * (perturbedChernSimons P π (d.rep a) -
    perturbedChernSimons P π (gaugeTransform e q.2 (d.rep b))), fun p hp => ?_⟩
  have hconn : ∀ a', IsConnection (d.rep a') := fun a' => by
    obtain ⟨x, hx, -⟩ := (d.representative a').2
    exact (show x.1 = d.rep a' from hx) ▸ x.2.1.1
  have h1 : ∀ A : Form M, gaugeTransform e (fun _ => (1 : ℍ[ℝ])) A = A := fun A =>
    funext fun i => funext fun x => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hSp := isPath_segment (hconn a) (isConnection_gaugeTransform e hp.1 (hconn b))
  have hSq := isPath_segment (hconn a) (isConnection_gaugeTransform e hq.1 (hconn b))
  have hS := isPath_segment (hconn a) (hconn b)
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hS
  have hfp := flow_add_drop_eq P π flow_gauge one_mem_gaugeGroup hp.1 hS (by rw [h1]; exact hSp) hn
    (hindex p hp _ hSp)
  have hfq := flow_add_drop_eq P π flow_gauge one_mem_gaugeGroup hq.1 hS (by rw [h1]; exact hSq) hn
    (hindex q hq _ hSq)
  rw [h1] at hfp hfq
  rw [(integral_energy hp.2.1 (hconn a) (isConnection_gaugeTransform e hp.1 (hconn b))).2,
    show perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b)) =
      perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e q.2 (d.rep b)) by linarith]

end FarTopology.InstantonClosed

end
