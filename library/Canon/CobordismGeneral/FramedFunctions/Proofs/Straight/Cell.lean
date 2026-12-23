import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Box

/-!
# Cells of a straight map

A cell is a box of a straight map, around a cluster of critical points say, together with a window
in it: a relatively compact open set of coordinates times a relatively compact open set of
parameters away from the boundary of the simplex, with a marked compact set of parameters.  The wall
of the cell is the frontier of the window of coordinates over the parameters; cells are carried
along by moves.

## Main definitions

* `CobordismGeneral.FramedFunctions.StraightCell`, `StraightCell.point`, `StraightCell.window`,
  `StraightCell.core`, `StraightCell.cube`, `StraightCell.wall`.

## Main results

* `CobordismGeneral.FramedFunctions.StraightCell.isOpen_core`, `StraightCell.isCompact_wall`.
* `CobordismGeneral.FramedFunctions.StraightCell.mem_core_iff`.
-/

open CategoryTheory Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}
  {x : StructuredFamily (fieldStructure D) m k b}
  {W : Set (Coords n N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ}

/-- A box with a window of coordinates and parameters away from the boundary and a marked
compact set of parameters. -/
structure StraightCell (x : StructuredFamily (fieldStructure D) m k b)
    (W : Set (Coords n N × Canon.TopologicalSimplex b.len))
    (ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ) extends StraightBox x W ξ where
  /-- The coordinates of the window. -/
  coords : Set (Fin n → ℝ)
  isOpen_coords : IsOpen coords
  isCompact_closure_coords : IsCompact (closure coords)
  /-- The parameters of the window. -/
  params : Set (Canon.TopologicalSimplex b.len)
  isOpen_params : IsOpen params
  /-- The marked parameters. -/
  coreParams : Set (Canon.TopologicalSimplex b.len)
  isCompact_coreParams : IsCompact coreParams
  coreParams_subset : coreParams ⊆ params
  closure_subset : closure coords ×ˢ closure params ⊆ source
  ne_zero : ∀ s ∈ closure params, ∀ i, s i ≠ 0

namespace StraightCell

variable (C : StraightCell x W ξ)

/-- The point of the members with given coordinates. -/
def point (z : (Fin n → ℝ) × Canon.TopologicalSimplex b.len) :
    Coords n N × Canon.TopologicalSimplex b.len :=
  (C.chart z, z.2)

/-- The window. -/
def window : Set ((Fin n → ℝ) × Canon.TopologicalSimplex b.len) :=
  C.coords ×ˢ C.params

/-- The core: the window over the inside of the marked parameters, in the ambient coordinates. -/
def core : Set (Coords n N × Canon.TopologicalSimplex b.len) :=
  C.domain ∩ (fun p ↦ (ξ p, p.2)) ⁻¹' (C.coords ×ˢ interior C.coreParams)

/-- The closed window on the members. -/
def cube : Set (Coords n N × Canon.TopologicalSimplex b.len) :=
  C.point '' (closure C.coords ×ˢ closure C.params)

/-- The wall: the frontier of the coordinates of the window over its parameters. -/
def wall : Set (Coords n N × Canon.TopologicalSimplex b.len) :=
  C.point '' (frontier C.coords ×ˢ closure C.params)

/-- The window lies where the chart is defined. -/
theorem window_subset_source : C.window ⊆ C.source :=
  (Set.prod_mono subset_closure subset_closure).trans C.closure_subset

/-- The window is open. -/
theorem isOpen_window : IsOpen C.window :=
  C.isOpen_coords.prod C.isOpen_params

/-- The chart with the parameter is continuous. -/
theorem continuousOn_point : ContinuousOn C.point C.source :=
  C.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd

/-- The wall is compact. -/
theorem isCompact_wall : IsCompact C.wall :=
  ((C.isCompact_closure_coords.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isClosed_closure.isCompact).image_of_continuousOn
      (C.continuousOn_point.mono ((Set.prod_mono frontier_subset_closure le_rfl).trans
        C.closure_subset))

/-- The core is open, when the map is continuous on its domain. -/
theorem isOpen_core (hξ : ContinuousOn ξ W) : IsOpen C.core :=
  ((hξ.mono C.domain_subset).prodMk continuousOn_snd).isOpen_inter_preimage C.isOpen_domain
    (C.isOpen_coords.prod isOpen_interior)

/-- The points of the core on the members are the points of the window over the inside of the
marked parameters. -/
theorem mem_core_iff {p : Coords n N × Canon.TopologicalSimplex b.len}
    (hp : inclPoint N p ∈ x.family.total) :
    p ∈ C.core ↔ ∃ z ∈ C.coords ×ˢ interior C.coreParams, C.point z = p := by
  refine ⟨fun h ↦ ⟨(ξ p, p.2), h.2, Prod.ext (C.chart_coord p h.1 hp).2 rfl⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  have hzs : z ∈ C.source := C.window_subset_source
    ⟨hz.1, C.coreParams_subset (interior_subset hz.2)⟩
  refine ⟨C.mem_domain z hzs, ?_⟩
  change (ξ (C.chart z, z.2), z.2) ∈ C.coords ×ˢ interior C.coreParams
  rwa [C.coord_chart z hzs]

end StraightCell

end CobordismGeneral.FramedFunctions
