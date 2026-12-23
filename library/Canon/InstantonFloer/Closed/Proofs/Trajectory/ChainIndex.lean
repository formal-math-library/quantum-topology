/-
The flows along the pieces of a broken chain.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.IndexEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit

/-!
# A lost unit of the functional costs eight

The flow plus eight times the drop of the functional comes from a potential on connections that is
invariant under gauge transformations, hence it adds along chains through gauge classes.  If a
chain from `α` to `β` loses `k` units of the drop, the flows along its pieces add up to the flow
from `α` to `β` plus `8 k`.  When each piece has flow at most minus one, a chain for a flow above
minus eight loses nothing, and one for the flow minus one is a single piece.

## Main results

* `FarTopology.InstantonClosed.exists_flow_potential`: the potential.
* `FarTopology.InstantonClosed.exists_int_chain_flow`: the flows along a chain.
* `FarTopology.InstantonClosed.chain_lossless`: nothing is lost above the flow minus eight.
* `FarTopology.InstantonClosed.chain_single`: the flow minus one gives a single piece.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {δ : ℝ}
  (flow_gauge : ∀ g ∈ gaugeGroup M, ∀ L, IsPath 0 (gaugeTransform e g 0) L → ∃ n : ℤ,
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (L t)) 0 1 n ∧
      (n : ℝ) = 8 * gaugeDegree e g)

include flow_gauge

/-- **The flow plus eight times the drop has a gauge invariant potential.** -/
theorem exists_flow_potential : ∃ ψ : Form M → ℝ,
    (∀ A, IsConnection A → ∀ g ∈ gaugeGroup M, ψ (gaugeTransform e g A) = ψ A) ∧
      ∀ A A' B (n : ℤ), IsPath A A' B →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') =
            ψ A' - ψ A := by
  classical
  choose σ hσ using fun (A : Form M) (hA : IsConnection A) =>
    exists_isSpectralFlow_shiftedHessian P π δ (isPath_segment isConnection_trivial hA)
  set ψ : Form M → ℝ := fun A =>
    if hA : IsConnection A then (σ A hA : ℝ) - 8 * perturbedChernSimons P π A else 0
  have hadd : ∀ A A' B (n : ℤ), IsPath A A' B →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') =
          ψ A' - ψ A := by
    intro A A' B n hB hn
    have hA : IsConnection A := hB.1 ▸ hB.2.2.1 0
    have hA' : IsConnection A' := hB.2.1 ▸ hB.2.2.1 1
    have h := (hσ A' hA').unique (isSpectralFlow_shiftedHessian_add P π δ
      (isPath_segment isConnection_trivial hA) hB (isPath_segment isConnection_trivial hA')
      (hσ A hA) hn)
    simp only [ψ, dif_pos hA, dif_pos hA', h, Int.cast_add]
    ring
  refine ⟨ψ, fun A hA g hg => ?_, hadd⟩
  have hgA := isConnection_gaugeTransform e hg hA
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ (isPath_segment hA hgA)
  have h := hadd _ _ _ n (isPath_segment hA hgA) hn
  rw [flow_eq_mul_gaugeDegree P π flow_gauge hg (isPath_segment hA hgA) hn,
    perturbedChernSimons_gaugeTransform P π hA hg] at h
  linarith

variable {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {m : ℕ}
  {γ γ' : ℕ → Form M} {c : ℕ → SeparationQuotient (GaugeSpace e)}
  (hchain : ∀ i < m, ∃ (h : IsConnection (γ i)) (h' : IsConnection (γ' i)),
    GaugeSpace.point (γ i) h = c i ∧ GaugeSpace.point (γ' i) h' = c (i + 1))
  (hstart : GaugeSpace.point α hα = c 0) (hend : GaugeSpace.point β hβ = c m)
  {B : ℝ → Form M} (hB : IsPath α β B) {n : ℤ}
  (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) {f : ℕ → ℤ}
  (hf : ∀ i < m, ∃ C, IsPath (γ i) (γ' i) C ∧
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 (f i))

include hchain hstart hend hB hn hf

/-- **A lost unit costs eight**: the flows along a chain add up to the flow from its start to its
end plus eight times the lost drop, which is an integer. -/
theorem exists_int_chain_flow : ∃ k : ℤ,
    perturbedChernSimons P π α - perturbedChernSimons P π β =
      (∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i))) + k ∧
      ∑ i ∈ Finset.range m, f i = n + 8 * k := by
  obtain ⟨ψ, hψ, hadd⟩ := exists_flow_potential P π flow_gauge
  set D : ℕ → ℝ := fun i => perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i)
  have hsame : ∀ (X Y : Form M) (hX : IsConnection X) (hY : IsConnection Y),
      GaugeSpace.point (e := e) X hX = GaugeSpace.point Y hY →
        ψ Y = ψ X ∧ ∃ k : ℤ, perturbedChernSimons P π Y = perturbedChernSimons P π X + k := by
    intro X Y hX hY h
    obtain ⟨g, hg, rfl⟩ := exists_gauge_of_point_eq hX hY h
    obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq (e := e) hg
    exact ⟨hψ X hX g hg, k, by rw [perturbedChernSimons_gaugeTransform P π hX hg, hk]⟩
  have key : ∀ j ≤ m, ∀ (X : Form M) (hX : IsConnection X), GaugeSpace.point X hX = c j →
      ψ X - ψ α = ∑ i ∈ Finset.range j, ((f i : ℝ) + 8 * D i) ∧ ∃ k : ℤ,
        perturbedChernSimons P π α - perturbedChernSimons P π X =
          (∑ i ∈ Finset.range j, D i) + k := by
    intro j
    induction j with
    | zero =>
      intro _ X hX hXc
      obtain ⟨hψX, k, hk⟩ := hsame α X hα hX (hstart.trans hXc.symm)
      exact ⟨by simp [hψX], -k, by push_cast [Finset.range_zero, Finset.sum_empty]; linarith⟩
    | succ j ih =>
      intro hj X hX hXc
      obtain ⟨h, h', hγ, hγ'⟩ := hchain j hj
      obtain ⟨hψX, l, hl⟩ := hsame _ X h' hX (hγ'.trans hXc.symm)
      obtain ⟨hsum, k, hk⟩ := ih (by omega) _ h hγ
      obtain ⟨C, hC, hfC⟩ := hf j hj
      have := hadd _ _ C _ hC hfC
      refine ⟨?_, k - l, ?_⟩
      · rw [Finset.sum_range_succ, hψX]
        simp only [D] at hsum ⊢
        linarith
      · rw [Finset.sum_range_succ]
        push_cast
        simp only [D] at hk ⊢
        linarith
  obtain ⟨hsum, k, hk⟩ := key m le_rfl β hβ hend
  refine ⟨k, hk, Int.cast_injective (α := ℝ) ?_⟩
  have := hadd α β B n hB hn
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  push_cast
  simp only [D] at hsum hk
  linarith

/-- **Nothing is lost above the flow minus eight** if the pieces have flows at most minus one, here
less by `w i`, and the chain does not gain drop. -/
theorem chain_lossless {w : ℕ → ℕ} (hle : ∀ i < m, f i + w i ≤ -1)
    (hlost : ∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i)) ≤
      perturbedChernSimons P π α - perturbedChernSimons P π β)
    (hn8 : -8 < n) :
    ∑ i ∈ Finset.range m, (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i)) =
        perturbedChernSimons P π α - perturbedChernSimons P π β ∧
      ∑ i ∈ Finset.range m, f i = n ∧ (m : ℤ) + ∑ i ∈ Finset.range m, (w i : ℤ) ≤ -n := by
  obtain ⟨k, hk, hsum⟩ := exists_int_chain_flow P π flow_gauge hα hβ hchain hstart hend hB hn hf
  have hk0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
  have hle' : ∑ i ∈ Finset.range m, (f i + w i) ≤ ∑ i ∈ Finset.range m, (-1 : ℤ) :=
    Finset.sum_le_sum fun i hi => hle i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, hsum] at hle'
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one] at hle'
  have hw : 0 ≤ ∑ i ∈ Finset.range m, (w i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  obtain rfl : k = 0 := by omega
  exact ⟨by rw [hk]; simp, by omega, by omega⟩

/-- **A chain for the flow minus one is a single piece** of flow minus one, with the whole drop. -/
theorem chain_single {w : ℕ → ℕ} (hle : ∀ i < m, f i + w i ≤ -1)
    (hlost : ∑ i ∈ Finset.range m,
        (perturbedChernSimons P π (γ i) - perturbedChernSimons P π (γ' i)) ≤
      perturbedChernSimons P π α - perturbedChernSimons P π β)
    (hn1 : n = -1) :
    m = 1 ∧ f 0 = -1 ∧ w 0 = 0 ∧
      perturbedChernSimons P π (γ 0) - perturbedChernSimons P π (γ' 0) =
        perturbedChernSimons P π α - perturbedChernSimons P π β := by
  obtain ⟨hdrop, hsum, hlen⟩ := chain_lossless P π flow_gauge hα hβ hchain hstart hend hB hn hf hle
    hlost (by omega)
  have hw : 0 ≤ ∑ i ∈ Finset.range m, (w i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  rcases m with _ | _ | m
  · simp only [Finset.range_zero, Finset.sum_empty] at hsum
    omega
  · simp only [Finset.range_one, Finset.sum_singleton, zero_add] at hsum hdrop hlen
    exact ⟨rfl, by omega, by omega, hdrop⟩
  · push_cast at hlen
    omega

end FarTopology.InstantonClosed

end
