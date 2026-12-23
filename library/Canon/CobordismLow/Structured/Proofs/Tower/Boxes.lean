import Canon.CobordismLow.Structured.Proofs.Tower.Open
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.DisjointCover

/-!
# Colourings over small boxes

Let a compact space map to `ℝⁿ` with totally disconnected fibres and let open sets cover it.  Then
there is a size so that the part over each box of at most this size has a locally constant
colouring by the open sets, each point inside the set of its colour.

## Main results

* `CobordismLow.Tower.exists_colouring_fibre`, `exists_colouring_of_small_box`.
-/

open Set Filter TopologicalSpace
open scoped Topology

namespace CobordismLow.Tower

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {V : ι → Set X}

/-- A compact totally disconnected set covered by open sets has a locally constant colouring by
them. -/
theorem exists_colouring_fibre {F : Set X} (hF : IsCompact F) (hFd : IsTotallyDisconnected F)
    (hV : ∀ i, IsOpen (V i)) (hcov : F ⊆ ⋃ i, V i) :
    ∃ c : F → ι, IsLocallyConstant c ∧ ∀ z, z.1 ∈ V (c z) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  have : TotallyDisconnectedSpace F := totallyDisconnectedSpace_subtype_iff.2 hFd
  have hU : IsOpenCover fun i ↦ (⟨_, (hV i).preimage continuous_subtype_val⟩ : Opens F) :=
    .of_sets (fun i ↦ (hV i).preimage continuous_subtype_val) <| eq_univ_of_forall fun z ↦ by
      simpa using hcov z.2
  obtain ⟨n, W, hW, hWcov, hdis⟩ := hU.exists_finite_nonempty_disjoint_clopen_cover
  choose j hj using fun z ↦ mem_iUnion.1 (hWcov (mem_univ z))
  choose i hi using fun j ↦ (hW j).2
  refine ⟨i ∘ j, ((IsLocallyConstant.iff_eventually_eq j).2 fun z ↦ ?_).comp i,
    fun z ↦ hi (j z) (hj z)⟩
  filter_upwards [(W (j z)).2.isOpen.mem_nhds (hj z)] with y hy
  by_contra hne
  exact disjoint_left.1 (Clopens.coe_disjoint.2 (hdis hne)) (hj y) hy

/-- **Small boxes.** When the fibres of a compact space over `ℝⁿ` are totally disconnected, the
part over every box of small size has a locally constant colouring by a given open cover. -/
theorem exists_colouring_of_small_box [CompactSpace X] [Finite ι] {n : ℕ} {t : X → Fin n → ℝ}
    (ht : Continuous t) (hV : ∀ i, IsOpen (V i)) (hcov : ⋃ i, V i = univ)
    (hF : ∀ y, IsTotallyDisconnected (t ⁻¹' {y})) :
    ∃ δ, 0 < δ ∧ ∀ lo hi : Fin n → ℝ, (∀ j, hi j - lo j ≤ δ) →
      ∃ c : ↥(t ⁻¹' Icc lo hi) → ι, IsLocallyConstant c ∧ ∀ z, z.1 ∈ V (c z) := by
  have key : ∀ y : range t, ∃ r > 0, ∃ c : ↥(t ⁻¹' Metric.ball y.1 r) → ι,
      IsLocallyConstant c ∧ ∀ z, z.1 ∈ V (c z) := fun y ↦ by
    obtain ⟨c, hc, hcV⟩ := exists_colouring_fibre (F := univ ∩ t ⁻¹' {y.1})
      ((isClosed_singleton.preimage ht).isCompact.inter_left isClosed_univ)
      (by simpa using hF y.1) hV (by simp [hcov])
    obtain ⟨O, hO, d, hd, hdV⟩ := exists_colouring_nhds ht isCompact_univ hV hc hcV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
    exact ⟨r, hr, fun z ↦ d ⟨z.1, mem_univ _, hball z.2⟩,
      hd.comp_continuous (continuous_subtype_val.subtype_mk _), fun z ↦ hdV _⟩
  choose r hr c hc hcV using key
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range ht)
    (c := fun y : range t ↦ Metric.ball y.1 (r y)) (fun _ ↦ Metric.isOpen_ball)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr _)⟩
  refine ⟨δ / 2, half_pos hδ, fun lo hi hd ↦ ?_⟩
  by_cases hne : (t ⁻¹' Icc lo hi).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y, hy⟩ := hleb _ (mem_range_self x₀)
    have hsub : t ⁻¹' Icc lo hi ⊆ t ⁻¹' Metric.ball y.1 (r y) := fun x hx ↦ hy <| by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hd j, hx.1 j, hx.2 j, hx₀.1 j, hx₀.2 j]
    exact ⟨_, (hc y).comp_continuous (continuous_inclusion hsub), fun z ↦ hcV y _⟩
  · exact ⟨fun z ↦ absurd ⟨z.1, z.2⟩ hne,
      (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦ absurd ⟨z.1, z.2⟩ hne,
      fun z ↦ absurd ⟨z.1, z.2⟩ hne⟩

end CobordismLow.Tower
