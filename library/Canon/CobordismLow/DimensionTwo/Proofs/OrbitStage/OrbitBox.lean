import Canon.CobordismLow.DimensionTwo.Proofs.Framed.MovedExtension

/-!
# Boxes of orbits of the second vector

For an extension of the frame of a family of surfaces a box is a chart of the members over an open
set of parameters, on a square of coordinates, in which the first coordinate runs along the orbits
of the second vector.  The coordinates extend to an open set of the ambient space which meets the
members in the box only.  A compact set of parameters is marked: the core of the box lies over its
interior, in the square of half the size.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.OrbitBox`, `OrbitBox.core`, `OrbitBox.square`.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.hasDerivAt_line`.
-/

open CategoryTheory Simplicial Opposite Set Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- A chart of the members along orbits of the second vector of an extension of the frame, with
coordinates on an open set of the ambient space over the parameters. -/
structure OrbitBox (x : StructuredFamily (fieldStructure labelType) m k b)
    (W : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N) where
  /-- Half the side of the square. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The parameters. -/
  params : Set (Canon.TopologicalSimplex b.len)
  isOpen_params : IsOpen params
  /-- The marked parameters. -/
  coreParams : Set (Canon.TopologicalSimplex b.len)
  isCompact_coreParams : IsCompact coreParams
  coreParams_subset : coreParams ⊆ params
  /-- The chart. -/
  chart : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → Coords N
  /-- The open set on which there are coordinates. -/
  domain : Set (Coords N × Canon.TopologicalSimplex b.len)
  isOpen_domain : IsOpen domain
  /-- The coordinates. -/
  coord : Coords N × Canon.TopologicalSimplex b.len → ℝ × ℝ
  isSmoothAlongFibres_chart : IsSmoothAlongFibres chart (ball 0 radius ×ˢ params)
  isSmoothAlongFibres_coord : IsSmoothAlongFibres coord domain
  mem_domain : ∀ q ∈ ball 0 radius ×ˢ params, (chart q, q.2) ∈ domain
  mem_total : ∀ q ∈ ball 0 radius ×ˢ params, inclPoint N (chart q, q.2) ∈ x.family.total
  coord_chart : ∀ q ∈ ball 0 radius ×ˢ params, coord (chart q, q.2) = q.1
  chart_coord : ∀ p ∈ domain, inclPoint N p ∈ x.family.total →
    coord p ∈ ball 0 radius ∧ p.2 ∈ params ∧ chart (coord p, p.2) = p.1
  domain_subset : domain ⊆ W
  fibreDeriv_chart : ∀ q ∈ ball 0 radius ×ˢ params,
    fibreDeriv chart q (1, 0) = f (chart q, q.2) 1

variable {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The core: an open set of the ambient space over the parameters. -/
def OrbitBox.core (B : OrbitBox x W f) : Set (Coords N × Canon.TopologicalSimplex b.len) :=
  (B.domain ∩ B.coord ⁻¹' ball 0 (B.radius / 2)) ∩ Prod.snd ⁻¹' interior B.coreParams

/-- The points of the chart over a set of parameters on a closed square. -/
def OrbitBox.square (B : OrbitBox x W f) (r : ℝ) (P₁ : Set (Canon.TopologicalSimplex b.len)) :
    Set (Coords N × Canon.TopologicalSimplex b.len) :=
  (fun q ↦ (B.chart q, q.2)) '' (closedBall 0 r ×ˢ P₁)

/-- The core is open. -/
theorem OrbitBox.isOpen_core (B : OrbitBox x W f) : IsOpen B.core :=
  (B.isSmoothAlongFibres_coord.continuousOn.isOpen_inter_preimage B.isOpen_domain isOpen_ball).inter
    (isOpen_interior.preimage continuous_snd)

/-- A square inside the box is compact. -/
theorem OrbitBox.isCompact_square (B : OrbitBox x W f) {r : ℝ} (hr : r < B.radius)
    {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP : IsCompact P₁) (hPB : P₁ ⊆ B.params) :
    IsCompact (B.square r P₁) :=
  ((isCompact_closedBall _ _).prod hP).image_of_continuousOn
    ((B.isSmoothAlongFibres_chart.continuousOn.mono
      (prod_mono (closedBall_subset_ball hr) hPB)).prodMk continuousOn_snd)

/-- On each line the chart runs along the orbits. -/
theorem OrbitBox.hasDerivAt_line (B : OrbitBox x W f) {s y : ℝ}
    {p : Canon.TopologicalSimplex b.len} (h : (s, y) ∈ ball (0 : ℝ × ℝ) B.radius)
    (hp : p ∈ B.params) :
    HasDerivAt (fun u ↦ B.chart ((u, y), p)) (f (B.chart ((s, y), p), p) 1) s := by
  rw [← B.fibreDeriv_chart ((s, y), p) ⟨h, hp⟩]
  exact (B.isSmoothAlongFibres_chart.hasFDerivAt (q := ((s, y), p)) ⟨h, hp⟩).comp_hasDerivAt s
    (hasDerivAt_id s |>.prodMk (hasDerivAt_const s y))

end CobordismLow.DimensionTwo.Framed
