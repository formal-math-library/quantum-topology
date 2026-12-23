/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.FiveCoordinates
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Exchange

/-!
# Sides of exchanges

The tetrahedra on one side of an exchange are facets of the simplex on five vertices, read in a
space whose inner part holds exactly the edges that the other side lacks.

## Main definitions

* `DefectTQFT.TetraSystem.IsSide`: a side of five facets in a system with degrees.
-/

open Set
open DefectTQFT.SurgeryHQFT
open DefectTQFT.ModelBall (point)

universe w'

noncomputable section

namespace DefectTQFT.TetraSystem

/-- Places in a facet keep the order of the vertices. -/
theorem place_lt_place {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p) (h : a < b) :
    place p a < place p b := by
  revert ha hb h
  revert p a b
  decide

variable {W : Type} [TopologicalSpace W] {B : Set W} {Z : Type} {G : Type w'} [Group G]

/-- The system `T` contains a side of five facets: the tetrahedra `cells p`, `p ∈ P`, are read by
the coordinates `c` in the space `Z` and carried by `F`, they have the degrees `g`, and over the
part `inner` of `Z`, where exactly the edges on all places outside `P` have their middles, `F` is
injective and meets no other tetrahedron. -/
structure IsSide (ρ : PathDegree W G) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W)
    (inner : Set Z) (g : Fin 5 → Fin 5 → G) (T : TetraSystem W B) (P : Finset (Fin 5))
    (cells : Fin 5 → Fin T.card) : Prop where
  /-- Its tetrahedra. -/
  cell_eq : ∀ p ∈ P, ∀ y, T.cell (cells p) y = F (c p y)
  /-- Their degrees. -/
  deg_eq : ∀ p ∈ P, ∀ a b, a ≠ p → b ≠ p →
    ρ.deg (T.edge (cells p) (place p a) (place p b)) = g a b
  /-- Equal coordinates give one point. -/
  coord_eq : ∀ p q y y', point p y = point q y' → c p y = c q y'
  /-- On the side only they do. -/
  point_eq : ∀ p ∈ P, ∀ q ∈ P, ∀ y y', c p y = c q y' → point p y = point q y'
  /-- The middles of edges in the inner part. -/
  middle_iff : ∀ p ∈ P, ∀ a b, a ≠ p → b ≠ p → a ≠ b →
    (c p (edgeMiddle (place p a) (place p b)) ∈ inner ↔ Pᶜ ⊆ {a, b})
  /-- The inner part is embedded. -/
  injective_inner : ∀ x y : Z, x ∈ inner → F x = F y → x = y
  /-- The other tetrahedra keep off it. -/
  off_inner : ∀ x ∈ inner, ∀ t, t ∉ cells '' ↑P → ∀ y, T.cell t y ≠ F x

end DefectTQFT.TetraSystem

end
