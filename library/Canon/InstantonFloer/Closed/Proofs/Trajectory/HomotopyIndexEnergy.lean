/-
The drop of the functional against the grading for interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ChainIndex

/-!
# Drop against grading for interpolating data

For interpolating data from `(P, π)` to `(P', π')` a solution from `α` to `β` has as index the flow
from the trivial connection to `α` less the one to `β`, and its energy is governed by the drop of
the functional from `α` to `β`.  Both ends may move by gauge transformations: the drop changes by
an integer `k` and the index by `8 k`.  Along a broken solution each lost unit of the drop costs
eight, so nothing is lost below the index eight.

## Main results

* `FarTopology.InstantonClosed.exists_int_continuation_drop`: the two ends moved by gauge.
* `FarTopology.InstantonClosed.exists_int_continuation_chain`: the index along a broken solution.
* `FarTopology.InstantonClosed.continuation_chain_lossless`: nothing is lost below the index eight.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) (P' : PerturbationFamily e') (π' : P'.Element) {δ δ' : ℝ}
  (flow_gauge : ∀ g ∈ gaugeGroup M, ∀ L, IsPath 0 (gaugeTransform e g 0) L → ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (L t)) 0 1 n ∧
      (n : ℝ) = 8 * gaugeDegree e g)
  (flow_gauge' : ∀ g ∈ gaugeGroup M, ∀ L, IsPath 0 (gaugeTransform e' g 0) L → ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (L t)) 0 1 n ∧
      (n : ℝ) = 8 * gaugeDegree e' g)

include flow_gauge in
/-- The flow from the trivial connection to a transform exceeds the one to the connection by eight
times the degree. -/
theorem flow_gaugeTransform_eq_add {α : Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    {C C' : ℝ → Form M} (hC : IsPath 0 α C) (hC' : IsPath 0 (gaugeTransform e g α) C') {n m : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n)
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C' t)) 0 1 m) :
    (m : ℝ) = n + 8 * gaugeDegree e g := by
  have hα : IsConnection α := hC.2.1 ▸ hC.2.2.1 1
  have hS := isPath_segment hα (isConnection_gaugeTransform e hg hα)
  obtain ⟨s, hs⟩ := exists_isSpectralFlow_shiftedHessian P π δ hS
  rw [hm.unique (isSpectralFlow_shiftedHessian_add P π δ hC hS hC' hn hs), Int.cast_add,
    flow_eq_mul_gaugeDegree P π flow_gauge hg hS hs]

include flow_gauge flow_gauge' in
/-- **Both ends moved by gauge transformations**: the drop changes by an integer `k`, the index by
`8 k`. -/
theorem exists_int_continuation_drop {α β : Form M} {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hh : h ∈ gaugeGroup M) {C C₁ D D₁ : ℝ → Form M} (hC : IsPath 0 α C)
    (hC₁ : IsPath 0 (gaugeTransform e g α) C₁) (hD : IsPath 0 β D)
    (hD₁ : IsPath 0 (gaugeTransform e' h β) D₁) {a a₁ b b₁ : ℤ}
    (ha : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 a)
    (ha₁ : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C₁ t)) 0 1 a₁)
    (hb : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (D t)) 0 1 b)
    (hb₁ : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (D₁ t)) 0 1 b₁) :
    ∃ k : ℤ, perturbedChernSimons P π (gaugeTransform e g α) -
          perturbedChernSimons P' π' (gaugeTransform e' h β) =
        perturbedChernSimons P π α - perturbedChernSimons P' π' β + k ∧
      a₁ - b₁ = a - b + 8 * k := by
  have hα : IsConnection α := hC.2.1 ▸ hC.2.2.1 1
  have hβ : IsConnection β := hD.2.1 ▸ hD.2.2.1 1
  obtain ⟨i, hi⟩ := exists_int_gaugeDegree_eq (e := e) hg
  obtain ⟨j, hj⟩ := exists_int_gaugeDegree_eq (e := e') hh
  have h1 := flow_gaugeTransform_eq_add P π flow_gauge hg hC hC₁ ha ha₁
  have h2 := flow_gaugeTransform_eq_add P' π' flow_gauge' hh hD hD₁ hb hb₁
  rw [hi] at h1
  rw [hj] at h2
  refine ⟨i - j, ?_, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩
  rw [perturbedChernSimons_gaugeTransform P π hα hg,
    perturbedChernSimons_gaugeTransform P' π' hβ hh, hi, hj]
  push_cast
  ring

variable {α β p q : Form M} (hα : IsConnection α) (hβ : IsConnection β) (hp : IsConnection p)
  (hq : IsConnection q) {m m' : ℕ} {γ γ' η η' : ℕ → Form M}
  {c : ℕ → SeparationQuotient (GaugeSpace e)} {c' : ℕ → SeparationQuotient (GaugeSpace e')}
  (hchain : ∀ i < m, ∃ (h : IsConnection (γ i)) (h' : IsConnection (γ' i)),
    GaugeSpace.point (γ i) h = c i ∧ GaugeSpace.point (γ' i) h' = c (i + 1))
  (hchain' : ∀ i < m', ∃ (h : IsConnection (η i)) (h' : IsConnection (η' i)),
    GaugeSpace.point (η i) h = c' i ∧ GaugeSpace.point (η' i) h' = c' (i + 1))
  (hstart : GaugeSpace.point α hα = c 0) (hend : GaugeSpace.point p hp = c m)
  (hstart' : GaugeSpace.point q hq = c' 0) (hend' : GaugeSpace.point β hβ = c' m')
  {Cα Cp Cq Cβ : ℝ → Form M} (hCα : IsPath 0 α Cα) (hCp : IsPath 0 p Cp) (hCq : IsPath 0 q Cq)
  (hCβ : IsPath 0 β Cβ) {a a' b b' : ℤ}
  (ha : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (Cα t)) 0 1 a)
  (ha' : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (Cp t)) 0 1 a')
  (hb' : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (Cq t)) 0 1 b')
  (hb : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (Cβ t)) 0 1 b)
  {f f' : ℕ → ℤ}
  (hf : ∀ i < m, ∃ C, IsPath (γ i) (γ' i) C ∧
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 (f i))
  (hf' : ∀ i < m', ∃ C, IsPath (η i) (η' i) C ∧
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 (f' i))

include flow_gauge flow_gauge' hchain hchain' hstart hend hstart' hend' hCα hCp hCq hCβ ha ha'
  hb' hb hf hf'

/-- **The index along a broken solution**: trajectories of `(P, π)` from `α` to `p`, a solution
from `p` to `q` and trajectories of `(P', π')` from `q` to `β`.  The index from `α` to `β` is the
sum of the indices and eight times the lost drop, which is an integer. -/
theorem exists_int_continuation_chain : ∃ k : ℤ,
    perturbedChernSimons P π α - perturbedChernSimons P' π' β =
      (∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i))) +
      (perturbedChernSimons P π p - perturbedChernSimons P' π' q) +
      (∑ i ∈ Finset.range m',
        (perturbedChernSimons P' π' (η i) - perturbedChernSimons P' π' (η' i))) + k ∧
      a - b = -(∑ i ∈ Finset.range m, f i) + (a' - b') - (∑ i ∈ Finset.range m', f' i) + 8 * k := by
  have hS := isPath_segment hα hp
  have hS' := isPath_segment hq hβ
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hS
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P' π' δ' hS'
  have h1 := ha'.unique (isSpectralFlow_shiftedHessian_add P π δ hCα hS hCp ha hn)
  have h2 := hb.unique (isSpectralFlow_shiftedHessian_add P' π' δ' hCq hS' hCβ hb' hn')
  obtain ⟨k, hk, hsum⟩ :=
    exists_int_chain_flow P π flow_gauge hα hp hchain hstart hend hS hn hf
  obtain ⟨k', hk', hsum'⟩ :=
    exists_int_chain_flow P' π' flow_gauge' hq hβ hchain' hstart' hend' hS' hn' hf'
  exact ⟨k + k', by push_cast; linarith, by omega⟩

/-- **Nothing is lost below the index eight** if the solution has index at least zero, the
trajectories at least one, here more by `w i` and `w' i`, and the broken solution gains no drop.
In particular a limit for the index zero is a single solution of index zero. -/
theorem continuation_chain_lossless {w w' : ℕ → ℕ} (hle : ∀ i < m, f i + w i ≤ -1)
    (hle' : ∀ i < m', f' i + w' i ≤ -1) (hmid : b' ≤ a')
    (hlost : (∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i))) +
      (perturbedChernSimons P π p - perturbedChernSimons P' π' q) +
      (∑ i ∈ Finset.range m',
        (perturbedChernSimons P' π' (η i) - perturbedChernSimons P' π' (η' i))) ≤
      perturbedChernSimons P π α - perturbedChernSimons P' π' β)
    (h8 : a - b < 8) :
    (∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i))) +
      (perturbedChernSimons P π p - perturbedChernSimons P' π' q) +
      (∑ i ∈ Finset.range m',
        (perturbedChernSimons P' π' (η i) - perturbedChernSimons P' π' (η' i))) =
      perturbedChernSimons P π α - perturbedChernSimons P' π' β ∧
    (m : ℤ) + (∑ i ∈ Finset.range m, (w i : ℤ)) + (a' - b') + m' +
      (∑ i ∈ Finset.range m', (w' i : ℤ)) ≤ a - b := by
  obtain ⟨k, hk, hsum⟩ := exists_int_continuation_chain P π P' π' flow_gauge flow_gauge' hα hβ hp
    hq hchain hchain' hstart hend hstart' hend' hCα hCp hCq hCβ ha ha' hb' hb hf hf'
  have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
  have hbound : ∀ {r : ℕ} {f : ℕ → ℤ} {w : ℕ → ℕ}, (∀ i < r, f i + w i ≤ -1) →
      (∑ i ∈ Finset.range r, f i) + (r + ∑ i ∈ Finset.range r, (w i : ℤ)) ≤ 0 ∧
        0 ≤ ∑ i ∈ Finset.range r, (w i : ℤ) := by
    intro r f w hfw
    have hle' : ∑ i ∈ Finset.range r, (f i + w i) ≤ ∑ i ∈ Finset.range r, (-1 : ℤ) :=
      Finset.sum_le_sum fun i hi => hfw i (Finset.mem_range.1 hi)
    rw [Finset.sum_add_distrib] at hle'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one] at hle'
    exact ⟨by omega, Finset.sum_nonneg fun i _ => Int.natCast_nonneg _⟩
  obtain ⟨h1, h1'⟩ := hbound hle
  obtain ⟨h2, h2'⟩ := hbound hle'
  obtain rfl : k = 0 := by omega
  exact ⟨by rw [hk]; simp, by omega⟩

end FarTopology.InstantonClosed

end
