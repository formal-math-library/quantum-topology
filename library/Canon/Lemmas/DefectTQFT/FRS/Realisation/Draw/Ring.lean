/-
The enlarged fixed parts of a model and their frontiers.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Outer

/-!
# Rings around the zones of a model

Slightly enlarged, the zones of a model stay in their charts and in any given neighbourhood, so
the enlarged fixed part is open, and its frontier consists of a level of the depth and of circles
and lies in the fringe.

## Main results

* `DefectTQFT.FRS.Model.eventually_ring`: thin rings stay near the zone.
* `DefectTQFT.FRS.Model.frontier_inside_subset`: the frontier of the enlarged fixed part.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Model

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D) {b : X.Bulk}

/-- Zones avoid the boundary line of their charts. -/
theorem radius_lt_centre (b : X.Bulk) : (P.zone b).radius < (P.zone b).centre 0 := by
  refine (P.zone b).centred.resolve_left fun h0 => ?_
  have hi := P.zone_interior b ((P.zone b).openPart_subset_carrier (P.zone b).centrePt_mem_openPart)
  rw [← ModelWithCorners.compl_boundary] at hi
  exact hi ((Net.isBoundaryPoint_iff_zero _ (P.zone b).centrePt_mem_source).2
    (by rw [show (P.zone b).chart.extend (𝓡∂ 2) (P.zone b).centrePt = (P.zone b).centre from
      (P.zone b).coord_centrePt]; exact h0))

theorem ring_mono {S T : Set ℝ} (h : S ⊆ T) : P.ring b S ⊆ P.ring b T :=
  inter_subset_inter_right _ (preimage_mono h)

/-- **Thin rings stay near the zone.** -/
theorem eventually_ring (b : X.Bulk) {U : Set X.carrier} (hU : IsOpen U)
    (hsub : (P.zone b).carrier ⊆ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      closedBall (P.zone b).centre ((P.zone b).radius + δ) ⊆ (P.zone b).coord.target ∧
        P.ring b (Iic ((P.zone b).radius + δ)) ⊆ U := by
  set Z := P.zone b with hZ
  obtain ⟨V, hV, hVeq⟩ :=
    (continuousOn_iff'.1 (Z.chart.continuousOn_extend_symm (I := 𝓡∂ 2))) U hU
  obtain ⟨T, hT, hTeq⟩ : ∃ T : Set Net.Plane, IsOpen T ∧ Z.coord.target = T ∩ Net.upper := by
    refine ⟨(𝓡∂ 2).symm ⁻¹' Z.chart.target,
      Z.chart.open_target.preimage (𝓡∂ 2).continuous_symm, ?_⟩
    rw [← Net.range_model]
    exact Z.chart.extend_target
  have hball : closedBall Z.centre Z.radius ⊆ T ∩ V ∩ {z | 0 < z 0} := fun z hz => by
    have hz0 : 0 < z 0 := by
      have h := PiLp.dist_apply_le (p := 2) z Z.centre 0
      rw [Real.dist_eq] at h
      linarith [neg_abs_le (z 0 - Z.centre 0), P.radius_lt_centre b, mem_closedBall.1 hz]
    have ht := Z.mem_target hz hz0.le
    refine ⟨⟨(hTeq ▸ ht).1, ?_⟩, hz0⟩
    have hU' : Z.coord.symm z ∈ U := hsub ⟨Z.coord_source ▸ Z.coord.map_target ht,
      by rw [mem_preimage, Z.coord.right_inv ht]; exact hz⟩
    exact ((Set.ext_iff.1 hVeq z).1 ⟨hU', ht⟩).1
  obtain ⟨η, hη, hηsub⟩ := (isCompact_closedBall Z.centre Z.radius).exists_cthickening_subset_open
    ((hT.inter hV).inter (isOpen_lt continuous_const (by fun_prop))) hball
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ
  rw [cthickening_closedBall hη.le Z.radius_pos.le] at hηsub
  have hmem : ∀ z ∈ closedBall Z.centre (Z.radius + δ), z ∈ Z.coord.target ∧
      Z.coord.symm z ∈ U := fun z hz => by
    obtain ⟨⟨hzT, hzV⟩, hz0⟩ := hηsub (closedBall_subset_closedBall (by linarith [hδ.2]) hz)
    have ht : z ∈ Z.coord.target := by
      rw [hTeq]
      exact ⟨hzT, le_of_lt (show (0 : ℝ) < z 0 from hz0)⟩
    exact ⟨ht, ((Set.ext_iff.1 hVeq z).2 ⟨hzV, ht⟩).1⟩
  refine ⟨fun z hz => (hmem z hz).1, fun x hx => ?_⟩
  have h := (hmem (Z.coord x) (mem_closedBall.2 hx.2)).2
  rwa [Z.coord.left_inv (by rw [Z.coord_source]; exact hx.1)] at h

/-- A closed ring inside the chart is compact. -/
theorem isCompact_ring_Iic {ρ : ℝ}
    (hρ : closedBall (P.zone b).centre ρ ⊆ (P.zone b).coord.target) :
    IsCompact (P.ring b (Iic ρ)) := by
  have h : P.ring b (Iic ρ) = (P.zone b).coord.symm '' closedBall (P.zone b).centre ρ := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      exact ⟨(P.zone b).coord x, mem_closedBall.2 hd,
        (P.zone b).coord.left_inv (by rw [(P.zone b).coord_source]; exact hx)⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(P.zone b).coord_source ▸ (P.zone b).coord.map_target (hρ hz), ?_⟩
      rw [mem_preimage, (P.zone b).coord.right_inv (hρ hz)]
      exact mem_closedBall.1 hz
  rw [h]
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((P.zone b).chart.continuousOn_extend_symm.mono hρ)

/-- A ring of an open set of radii is open. -/
theorem isOpen_ring {S : Set ℝ} (hS : IsOpen S) : IsOpen (P.ring b S) := by
  rw [ring, ← (P.zone b).coord_source]
  exact ((continuous_id.dist continuous_const).comp_continuousOn
    (P.zone b).chart.continuousOn_extend).isOpen_inter_preimage
    (P.zone b).chart.isOpen_extend_source hS

theorem openPart_eq_ring : (P.zone b).openPart = P.ring b (Iio (P.zone b).radius) :=
  rfl

theorem isOpen_inside (ε : ℝ) : IsOpen (P.inside ε) :=
  (isOpen_lt P.continuous_depth continuous_const).union
    (isOpen_iUnion fun _ => P.isOpen_ring isOpen_Iio)

theorem isOpen_fringe (ε : ℝ) : IsOpen (P.fringe ε) :=
  ((isOpen_lt continuous_const P.continuous_depth).inter
    (isOpen_lt P.continuous_depth continuous_const)).union
    (isOpen_iUnion fun _ => P.isOpen_ring isOpen_Ioo)

/-- The closure of the enlarged fixed part. -/
theorem closure_inside_subset {ε : ℝ}
    (htarget : ∀ b, closedBall (P.zone b).centre ((P.zone b).radius + ε) ⊆
      (P.zone b).coord.target) :
    closure (P.inside ε) ⊆
      {x | P.depth x ≤ 1 / 2 + ε} ∪ ⋃ b, P.ring b (Iic ((P.zone b).radius + ε)) :=
  closure_minimal
    (union_subset_union (fun x (hx : P.depth x < 1 / 2 + ε) => le_of_lt hx)
      (iUnion_mono fun _ => P.ring_mono Iio_subset_Iic_self))
    ((isClosed_le P.continuous_depth continuous_const).union
      (isClosed_iUnion_of_finite fun b => (P.isCompact_ring_Iic (htarget b)).isClosed))

/-- **The frontier of the enlarged fixed part.** -/
theorem frontier_inside_subset {ε : ℝ}
    (htarget : ∀ b, closedBall (P.zone b).centre ((P.zone b).radius + ε) ⊆
      (P.zone b).coord.target) :
    frontier (P.inside ε) ⊆
      {x | P.depth x = 1 / 2 + ε} ∪ ⋃ b, P.ring b {(P.zone b).radius + ε} := by
  intro x hx
  rw [(P.isOpen_inside ε).frontier_eq] at hx
  rcases P.closure_inside_subset htarget hx.1 with h | h
  · exact Or.inl (le_antisymm h (not_lt.1 fun hlt => hx.2 (Or.inl hlt)))
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨b, hb.1, le_antisymm hb.2
      (not_lt.1 fun hlt => hx.2 (Or.inr (mem_iUnion.2 ⟨b, hb.1, hlt⟩)))⟩)

/-- The frontier of the enlarged fixed part lies in the fringe. -/
theorem frontier_inside_subset_fringe {ε : ℝ} (hε : 0 < ε)
    (htarget : ∀ b, closedBall (P.zone b).centre ((P.zone b).radius + ε) ⊆
      (P.zone b).coord.target) :
    frontier (P.inside ε) ⊆ P.fringe ε := by
  intro x hx
  rcases P.frontier_inside_subset htarget hx with (h : P.depth x = _) | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 h
    have hd : dist ((P.zone b).coord x) (P.zone b).centre = (P.zone b).radius + ε := hb.2
    refine Or.inr (mem_iUnion.2 ⟨b, hb.1, ?_, ?_⟩)
    · show (P.zone b).radius < dist ((P.zone b).coord x) (P.zone b).centre
      linarith
    · show dist ((P.zone b).coord x) (P.zone b).centre < (P.zone b).radius + 2 * ε
      linarith

end DefectTQFT.FRS.Model

end
