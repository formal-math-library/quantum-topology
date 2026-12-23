/-
Closed sets of a 3-manifold with half-space charts along their frontiers.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# Sides with half-space charts

A closed set of a compact 3-manifold which is a half space in a chart about each point of its
frontier has a closed surface as frontier, and that surface has a collar with the set at the
nonnegative heights.

## Main definitions

* `CyclicSurgery.HasHalfCharts`: the charts.

## Main results

* `CyclicSurgery.HasHalfCharts.hasPlaneCharts_frontier`: the frontier is a surface;
* `CyclicSurgery.HasHalfCharts.exists_collar`: its collar.
-/

open Set Filter Topology

noncomputable section

namespace CyclicSurgery

variable {W : Type*} [TopologicalSpace W] {X : Set W}

/-- About each point of the frontier a chart takes the set to the upper half space. -/
def HasHalfCharts (X : Set W) : Prop :=
  ∀ x ∈ frontier X, ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ),
    x ∈ Φ.source ∧ ∀ y ∈ Φ.source, y ∈ X ↔ 0 ≤ (Φ y).2

variable {Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ)}
  (hΦ : ∀ y ∈ Φ.source, y ∈ X ↔ 0 ≤ (Φ y).2) {y : W} (hy : y ∈ Φ.source)
include hΦ hy

/-- In a half-space chart the interior is the part of positive height. -/
theorem mem_interior_iff_of_halfChart : y ∈ interior X ↔ 0 < (Φ y).2 := by
  refine ⟨fun h => ?_, fun h => mem_interior.2 ⟨Φ.source ∩ Φ ⁻¹' {p | 0 < p.2},
    fun z hz => (hΦ z hz.1).2 hz.2.le,
    Φ.isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd), hy, h⟩⟩
  refine lt_of_le_of_ne ((hΦ y hy).1 (interior_subset h)) fun h0 => ?_
  let w : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t => ((Φ y).1, t)
  have hw : Continuous w := by fun_prop
  have hw0 : w 0 = Φ y := Prod.ext rfl h0
  have h1 : Tendsto (fun t => Φ.symm (w t)) (𝓝 0) (𝓝 y) := by
    have := (Φ.continuousAt_symm (Φ.map_source hy)).tendsto.comp (hw0 ▸ hw.continuousAt.tendsto)
    rwa [Φ.left_inv hy] at this
  obtain ⟨t, ⟨ht, htt⟩, ht0⟩ :=
    ((((h1.mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds h)).and
      (((hw.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (Φ.open_target.mem_nhds (hw0.symm ▸ Φ.map_source hy)))).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
  have := (hΦ _ (Φ.map_target htt)).1 (interior_subset ht)
  rw [Φ.right_inv htt] at this
  exact absurd (show (0 : ℝ) ≤ t from this) (not_le.2 ht0)

/-- In a half-space chart the frontier is the part of height zero. -/
theorem mem_frontier_iff_of_halfChart (hX : IsClosed X) : y ∈ frontier X ↔ (Φ y).2 = 0 := by
  rw [hX.frontier_eq, Set.mem_sdiff, hΦ y hy, mem_interior_iff_of_halfChart hΦ hy, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

omit hΦ hy

namespace HasHalfCharts

variable [T2Space W] [SecondCountableTopology W] (h : HasHalfCharts X) (hX : IsClosed X)
  (hW : Canon.manifoldInterior 3 W = univ)
include h hX

/-- The frontier is a properly embedded surface. -/
theorem isProperlyEmbeddedSurface_frontier : Canon.IsProperlyEmbeddedSurface (frontier X) :=
  Canon.isProperlyEmbeddedSurface_of_charts isClosed_frontier fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
    refine ⟨Φ.trans ((Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)),
      by simp [hxΦ, Canon.euclideanToHalfSpace], fun y hy => ?_⟩
    have hy' : y ∈ Φ.source := by simpa using hy.1
    exact mem_frontier_iff_of_halfChart hΦ hy' hX

include hW

/-- The frontier has no boundary. -/
theorem manifoldInterior_frontier : Canon.manifoldInterior 2 (frontier X) = univ :=
  Canon.manifoldBoundary_eq_empty_iff.1 (image_eq_empty.1
    ((h.isProperlyEmbeddedSurface_frontier hX).boundary_eq.trans
      (by rw [Canon.manifoldBoundary_eq_empty_iff.2 hW, inter_empty])))

/-- The frontier has plane charts. -/
theorem hasPlaneCharts_frontier : Canon.HasPlaneCharts (frontier X) :=
  Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (h.manifoldInterior_frontier hX hW)

/-- The frontier has a collar with the set at the nonnegative heights. -/
theorem exists_collar [CompactSpace W] :
    ∃ C : Canon.TwoSidedCut W, C.surface = frontier X ∧
      ∀ s t, C.collar (s, t) ∈ X ↔ 0 ≤ t := by
  have hint := h.manifoldInterior_frontier hX hW
  choose e he using fun x : frontier X =>
    (hint ▸ mem_univ x : x ∈ Canon.manifoldInterior 2 (frontier X))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier X) :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hclos : frontier X ⊆ closure (interior X) := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
    refine mem_closure_iff.2 fun o ho hxo => ?_
    have h0 := (mem_frontier_iff_of_halfChart hΦ hxΦ hX).1 hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (Φ.isOpen_image_of_subset_source (ho.inter Φ.open_source) inter_subset_right) _
      ⟨x, ⟨hxo, hxΦ⟩, rfl⟩
    obtain ⟨y, ⟨hyo, hyΦ⟩, hye⟩ := hball (a := ((Φ x).1, ε / 2)) (by
      simp [Prod.dist_eq, h0, abs_of_pos hε, hε])
    exact ⟨y, hyo, (mem_interior_iff_of_halfChart hΦ hyΦ).2 (by rw [hye]; simpa using hε)⟩
  have hclos' : frontier X ⊆ closure Xᶜ := by
    rw [frontier_eq_closure_inter_closure]
    exact inter_subset_right
  have hdisj : Disjoint (interior X) Xᶜ := disjoint_compl_right.mono_left interior_subset
  have hcov : (frontier X)ᶜ ⊆ interior X ∪ Xᶜ := fun x hx => by
    rw [hX.frontier_eq, mem_compl_iff, Set.mem_sdiff, not_and_not_right] at hx
    exact (Classical.em (x ∈ X)).imp hx id
  obtain ⟨C₀, hC₀⟩ := (Canon.isTwoSided_of_sides hW isClosed_frontier.isCompact
    (h.isProperlyEmbeddedSurface_frontier hX).isLocallyBicollared isOpen_interior hX.isOpen_compl
    hdisj (disjoint_left.2 fun x h1 h2 => h2.2 h1)
    (disjoint_left.2 fun x h1 h2 => h1 (hX.frontier_subset h2))
    (by
      convert isOpen_univ
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ frontier X
      exacts [.inl (.inr hx), (hcov hx).imp Or.inl id])
    hclos hclos').exists_twoSidedCut isClosed_frontier.isCompact
  obtain ⟨C, hC, hup, hdown⟩ := exists_sided_twoSidedCut C₀ isOpen_interior hX.isOpen_compl hdisj
    (hC₀.symm ▸ hcov) (hC₀.symm ▸ hclos) (hC₀.symm ▸ hclos')
  refine ⟨C, hC.trans hC₀, fun s t => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact iff_of_false (hdown s t ht) (not_le.2 ht)
  · exact iff_of_true (hX.frontier_subset (by rw [C.collar_zero, ← hC₀, ← hC]; exact s.2)) le_rfl
  · exact iff_of_true (interior_subset (hup s t ht)) ht.le

end HasHalfCharts

end CyclicSurgery
