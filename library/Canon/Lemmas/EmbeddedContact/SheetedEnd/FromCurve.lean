/-
Holomorphic curves near the cylinder over a closed orbit as graphs of functions with several values.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FromFibres

/-!
# Curves near a closed orbit

A holomorphic curve with multiplicities that stays near the cylinder over a closed orbit is the
graph of a function with several values in a fibred chart.

## Main results

* `EmbeddedContact.IsWeightedCurve.exists_isSheetedOn`: for the heights in an interval.
* `EmbeddedContact.IsWeightedCurve.exists_isSheeted`: for a curve that tends to the orbit.
-/

open Filter Topology Function Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- **A curve over given heights** near a closed orbit is the graph of a function with several
values. -/
theorem IsWeightedCurve.exists_isSheetedOn {Ω : Set (ℝ × M)} {m : ℝ × M → ℕ}
    (hm : IsWeightedCurve X Ω m) (hΦ : Ends.IsFibredChart α X σ C K Φ) {S : Set ℝ} (hS : IsOpen S)
    (hSc : IsPreconnected S) {r : ℝ} (hr : r ≤ 1) (h0 : ∀ s ∈ S, ∀ (t : ℝ) (z : ℂ), ‖z‖ < r →
      Φ (s, t, z) ∈ Ω ∧ (m (Φ (s, t, z)) ≠ 0 → ‖z‖ ≤ r / 2)) :
    ∃ (n : ℕ) (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      Ends.IsSheetedOn K S y y' ∧
      (∀ x : ℝ × ℝ, x.1 ∈ S → {z | ‖z‖ < r ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x)) ∧
      ∀ (x : ℝ × ℝ) (i : Fin n), x.1 ∈ S → Injective (y x) → ∀ᶠ p in 𝓝 (x.1, x.2, y x i),
        m (Φ p) ≠ 0 → m (Φ p) = m (Φ (x.1, x.2, y x i)) := by
  let μ (p : ℝ × ℝ × ℂ) : ℕ := m (Φ p)
  have hb (x : ℝ × ℝ) (hx : x.1 ∈ S) (z : ℂ) (hz : ‖z‖ < r) :
      ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
        Ends.IsBranches K μ (x.1, x.2, z) f k :=
    hΦ.exists_isBranches hm (hz.trans_le hr) (h0 x.1 hx x.2 z hz).1
  have hr2 (x : ℝ × ℝ) (hx : x.1 ∈ S) : ∀ᶠ x' in 𝓝 x, ∀ z ∈ Ends.fibre μ r x', ‖z‖ ≤ r / 2 := by
    filter_upwards [(hS.preimage continuous_fst).mem_nhds hx] with x' hx' z hz
    exact (h0 x'.1 hx' x'.2 z hz.1).2 hz.2
  choose! l B h1 h2 h3 h4 using fun (x : ℝ × ℝ) (hx : x.1 ∈ S) =>
    hΦ.exists_isSheetsAt (hb x hx) (hr2 x hx)
  have hA (s t : ℝ) : Ends.fibre μ r (s, t + 1) = Ends.fibre μ r (s, t) := by
    ext z
    have h5 := hΦ.map_add_one (s, t, z)
    simp only [Prod.mk_add_mk, add_zero] at h5
    simp only [Ends.fibre, μ, mem_ofPred_eq, h5]
  have hε (x : ℝ × ℝ) (ε : ℝ) (hx : x.1 ∈ S) (hε : 0 < ε) :
      ∀ᶠ x' in 𝓝 x, ∀ z' ∈ Ends.fibre μ r x', ∃ z ∈ Ends.fibre μ r x, ‖z' - z‖ < ε := by
    refine Ends.eventually_exists_of_fibre (hb x hx) (hr2 x hx)
      (P := fun q => ∃ z ∈ Ends.fibre μ r x, ‖q.2.2 - z‖ < ε) fun z hz => ?_
    have h5 : Tendsto (fun q : ℝ × ℝ × ℂ => ‖q.2.2 - z‖) (𝓝 (x.1, x.2, z)) (𝓝 0) := by
      have h6 : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2 - z‖ := by fun_prop
      simpa using h6.tendsto (x.1, x.2, z)
    exact (h5.eventually_lt_const hε).mono fun q h6 _ => ⟨z, hz, h6⟩
  obtain ⟨n, y, y', h5, h6⟩ := Ends.exists_isSheetedOn_of_isSheetsAt hS hSc hA (fun x hx =>
    ⟨hΦ.finite_fibre (hb x hx) (hr2 x hx).self_of_nhds, h1 x hx, h2 x hx⟩) hε h4
  refine ⟨n, y, y', h5, fun x hx => (h6 x hx).1, fun x i hx h7 => ?_⟩
  obtain ⟨h8, h9⟩ := h6 x hx
  refine h3 x hx ?_ (y x i) (h8 ▸ mem_range_self i)
  rw [h9, h8, ← image_univ, ncard_image_of_injective _ h7, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **A curve near a closed orbit** is the graph of a function with several values. -/
theorem IsWeightedCurve.exists_isSheeted {m : ℝ × M → ℕ} (hm : IsWeightedCurve X univ m)
    (hΦ : Ends.IsFibredChart α X σ C K Φ) (h0 : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ),
      ‖z‖ < 1 → m (Φ (s, t, z)) ≠ 0 → ‖z‖ < ε) :
    ∃ (n : ℕ) (s₀ : ℝ) (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ),
      Ends.IsSheeted K s₀ y y' ∧
      (∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x)) ∧
      ∀ (x : ℝ × ℝ) (i : Fin n), s₀ < x.1 → Injective (y x) → ∀ᶠ p in 𝓝 (x.1, x.2, y x i),
        m (Φ p) ≠ 0 → m (Φ p) = m (Φ (x.1, x.2, y x i)) := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h0 (1 / 2) (by norm_num))
  obtain ⟨n, y, y', h1, h2, h3⟩ := hm.exists_isSheetedOn hΦ (isOpen_Ioi (a := s₀))
    isPreconnected_Ioi le_rfl fun s hs t z hz => ⟨trivial, fun h => (hs₀ s hs.le t z hz h).le⟩
  refine ⟨n, s₀, y, y', ⟨h1, ?_⟩, h2, h3⟩
  refine tendsto_pi_nhds.2 fun i => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [tendsto_comap.eventually (h0 ε hε),
    tendsto_comap.eventually (eventually_gt_atTop s₀)] with x h4 h5
  have h6 : y x i ∈ {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} := h2 x h5 ▸ mem_range_self i
  simpa using h4 x.2 _ h6.1 h6.2

end EmbeddedContact
