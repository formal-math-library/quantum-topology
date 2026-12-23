/-
The polygons of a PLCW decomposition of an oriented surface and their sides.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Transition

/-!
# The polygons of a PLCW decomposition

The 2-cells of a PLCW decomposition of an oriented surface have polygons that keep the orientation.
Every point of an open edge comes from inner points of sides along that edge.

## Main definitions

* `BordismPresentation.StringNets.Polygons`: polygons of the 2-cells.
* `BordismPresentation.StringNets.Polygons.edge`, `Polygons.path`: the edge of a side and the path
  along it.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Polygons for the 2-cells of a PLCW decomposition that keep the orientation. -/
structure Polygons (σ : SurfaceOrientation S) (P : Set S) (𝒜 𝒞 : Set (Set S)) where
  isPLCW : IsPLCWDecomposition P 𝒜 𝒞
  /-- The number of sides. -/
  sides : 𝒞 → ℕ
  /-- The polygon of a 2-cell. -/
  map : 𝒞 → ℂ → S
  isCellMap : ∀ c, IsCellMap P 𝒜 c.1 (sides c) (map c)
  positive : ∀ c, ∀ z ∈ openUnitSquare, σ.IsPositiveAt (map c) z

variable {σ : SurfaceOrientation S} {P : Set S} {𝒜 𝒞 : Set (Set S)}

/-- A PLCW decomposition has polygons that keep the orientation. -/
theorem IsPLCWDecomposition.nonempty_polygons (h : IsPLCWDecomposition P 𝒜 𝒞) :
    Nonempty (Polygons σ P 𝒜 𝒞) := by
  choose n g hg using fun c : 𝒞 => h.exists_map c.1 c.2
  choose g' hg' hpos using fun c : 𝒞 => (hg c).exists_positive (σ := σ)
  exact ⟨⟨h, n, g', hg', hpos⟩⟩

namespace Polygons

variable (K : Polygons σ P 𝒜 𝒞)

/-- The sides of the polygons. -/
abbrev Side : Type s := Σ c : 𝒞, Fin (K.sides c)

instance : Finite K.Side :=
  haveI := K.isPLCW.finite_cells.to_subtype
  inferInstance

/-- The edge along which a side runs. -/
noncomputable def edge (s : K.Side) : 𝒜 :=
  ⟨((K.isCellMap s.1).exists_edge s.2).choose, ((K.isCellMap s.1).exists_edge s.2).choose_spec.1⟩

/-- The time of the rim at the time `t` of a side. -/
noncomputable def time (s : K.Side) (t : ℝ) : ℝ := (s.2 + t) / K.sides s.1

/-- The path along a side. -/
noncomputable def path (s : K.Side) (t : ℝ) : S := K.map s.1 (rim (K.time s t))

/-- The path of a side runs along its edge. -/
theorem isEdgePath (s : K.Side) : IsEdgePath P (K.edge s).1 (K.path s) :=
  ((K.isCellMap s.1).exists_edge s.2).choose_spec.2

theorem sides_pos (c : 𝒞) : (0 : ℝ) < K.sides c := by
  exact_mod_cast (K.isCellMap c).pos

theorem time_mem (s : K.Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : K.time s t ∈ Icc (0 : ℝ) 1 :=
  side_time_mem s.2 ht

theorem time_lt_one (s : K.Side) {t : ℝ} (ht : t < 1) : K.time s t < 1 := by
  rw [time, div_lt_one (K.sides_pos _)]
  have : ((s.2 : ℕ) : ℝ) + 1 ≤ K.sides s.1 := by exact_mod_cast s.2.2
  linarith

/-- The time of a side at a time of the rim. -/
theorem time_sub (s : K.Side) (x : ℝ) : K.time s (x * K.sides s.1 - s.2) = x := by
  rw [time, add_sub_cancel, mul_div_cancel_right₀ _ (K.sides_pos _).ne']

theorem time_lt_time (s : K.Side) {t u : ℝ} : K.time s t < K.time s u ↔ t < u := by
  rw [time, time, div_lt_div_iff_of_pos_right (K.sides_pos _), add_lt_add_iff_left]

/-- The times of the rim between two times of a side. -/
theorem exists_time_eq (s : K.Side) {a b x : ℝ} (hx : x ∈ Ioo (K.time s a) (K.time s b)) :
    ∃ t ∈ Ioo a b, K.time s t = x := by
  refine ⟨x * K.sides s.1 - s.2, ⟨(K.time_lt_time s).1 ?_, (K.time_lt_time s).1 ?_⟩, K.time_sub s x⟩
  · rw [K.time_sub]; exact hx.1
  · rw [K.time_sub]; exact hx.2

theorem continuous_time (s : K.Side) : Continuous (K.time s) := by
  unfold time
  fun_prop

/-- The polygons are continuous on the square. -/
theorem continuousOn_map (c : 𝒞) : ContinuousOn (K.map c) unitSquare :=
  continuousOn_iff_continuous_domRestrict.2 (K.isCellMap c).isPLMap.1

/-- A point of the rim of a polygon is on a side. -/
theorem exists_time (c : 𝒞) {z : ℂ} (hz : z ∈ unitSquare) (hz' : z ∉ openUnitSquare) :
    ∃ (j : Fin (K.sides c)), ∃ t ∈ Ico (0 : ℝ) 1, z = rim (K.time ⟨c, j⟩ t) := by
  obtain ⟨x, hx, rfl⟩ := exists_rim_eq ⟨hz, hz'⟩
  obtain ⟨j, t, ht, rfl⟩ := exists_part_time (K.isCellMap c).pos hx
  exact ⟨j, t, ht, rfl⟩

/-- The times of the rim of one polygon. -/
theorem eq_of_time_eq {c : 𝒞} {i j : Fin (K.sides c)} {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (h : K.time ⟨c, i⟩ t = K.time ⟨c, j⟩ u) : i = j ∧ t = u := by
  have h0 := K.sides_pos c
  have h1 : (i : ℝ) + t = j + u := by
    simpa only [time, div_left_inj' h0.ne'] using h
  have h2 : (i : ℕ) = j := by
    have e1 : (i : ℝ) < j + 1 := by linarith [ht.1, hu.2]
    have e2 : (j : ℝ) < i + 1 := by linarith [hu.1, ht.2]
    have e3 : (i : ℕ) < j + 1 := by exact_mod_cast e1
    have e4 : (j : ℕ) < i + 1 := by exact_mod_cast e2
    omega
  obtain rfl := Fin.ext h2
  exact ⟨rfl, by linarith⟩

/-- The corners of a polygon are at vertices and its other points of the rim in edges. -/
theorem map_rim_mem (s : K.Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (K.path s t ∈ P ↔ t = 0 ∨ t = 1) ∧ (t ∈ Ioo (0 : ℝ) 1 → K.path s t ∈ (K.edge s).1) := by
  have h := K.isEdgePath s
  have h1 : t ∈ Ioo (0 : ℝ) 1 → K.path s t ∈ (K.edge s).1 := fun ht =>
    h.image_eq ▸ mem_image_of_mem _ ht
  refine ⟨⟨fun hP => ?_, ?_⟩, h1⟩
  · by_contra hc
    rw [not_or] at hc
    exact disjoint_left.1 (K.isPLCW.disjoint_edge (K.edge s).2) hP
      (h1 ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩)
  · rintro (rfl | rfl)
    · exact h.zero_mem
    · exact h.one_mem

/-- Inner points of the polygon go to the open 2-cell. -/
theorem map_mem {c : 𝒞} {z : ℂ} (hz : z ∈ openUnitSquare) : K.map c z ∈ c.1 :=
  (K.isCellMap c).image_eq ▸ mem_image_of_mem _ hz

/-- Only inner points of the polygon go to an open 2-cell. -/
theorem mem_of_map_mem {c d : 𝒞} {z : ℂ} (hz : z ∈ unitSquare) (h : K.map c z ∈ d.1) :
    c = d ∧ z ∈ openUnitSquare := by
  by_cases hz' : z ∈ openUnitSquare
  · exact ⟨Subtype.ext (K.isPLCW.cell_eq c.2 d.2 (K.map_mem hz') h), hz'⟩
  · obtain ⟨j, t, ht, rfl⟩ := K.exists_time c hz hz'
    change K.path ⟨c, j⟩ t ∈ d.1 at h
    rcases ht.1.eq_or_lt with h0 | h0
    · exact absurd h (disjoint_left.1 (K.isPLCW.disjoint_cell d.2)
        ((K.map_rim_mem _ (Ico_subset_Icc_self ht)).1.2 (.inl h0.symm)))
    · exact absurd h (disjoint_left.1 (K.isPLCW.disjoint_edge_cell (K.edge ⟨c, j⟩).2 d.2)
        ((K.map_rim_mem _ (Ico_subset_Icc_self ht)).2 ⟨h0, ht.2⟩))

/-- A point of the polygon over an open edge is inside a side along that edge. -/
theorem exists_side_of_map_mem {c : 𝒞} {a : 𝒜} {z : ℂ} (hz : z ∈ unitSquare)
    (h : K.map c z ∈ a.1) :
    ∃ j, K.edge ⟨c, j⟩ = a ∧ ∃ t ∈ Ioo (0 : ℝ) 1, z = rim (K.time ⟨c, j⟩ t) := by
  by_cases hz' : z ∈ openUnitSquare
  · exact absurd (K.map_mem hz') (disjoint_left.1 (K.isPLCW.disjoint_edge_cell a.2 c.2) h)
  · obtain ⟨j, t, ht, rfl⟩ := K.exists_time c hz hz'
    change K.path ⟨c, j⟩ t ∈ a.1 at h
    rcases ht.1.eq_or_lt with h0 | h0
    · exact absurd h (disjoint_left.1 (K.isPLCW.disjoint_edge a.2)
        ((K.map_rim_mem _ (Ico_subset_Icc_self ht)).1.2 (.inl h0.symm)))
    · exact ⟨j, Subtype.ext (K.isPLCW.edge_eq (K.edge _).2 a.2
        ((K.map_rim_mem _ (Ico_subset_Icc_self ht)).2 ⟨h0, ht.2⟩) h), t, ⟨h0, ht.2⟩, rfl⟩

/-- A point of the polygon over a vertex is a corner. -/
theorem exists_corner_of_map_mem {c : 𝒞} {z : ℂ} (hz : z ∈ unitSquare) (h : K.map c z ∈ P) :
    ∃ j, z = rim (K.time ⟨c, j⟩ 0) := by
  by_cases hz' : z ∈ openUnitSquare
  · exact absurd (K.map_mem hz') (disjoint_left.1 (K.isPLCW.disjoint_cell c.2) h)
  · obtain ⟨j, t, ht, rfl⟩ := K.exists_time c hz hz'
    rcases (K.map_rim_mem ⟨c, j⟩ (Ico_subset_Icc_self ht)).1.1 h with rfl | rfl
    · exact ⟨j, rfl⟩
    · exact absurd ht.2 (lt_irrefl _)

end Polygons

end BordismPresentation.StringNets
