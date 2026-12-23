/-
Systems of ordered tetrahedra in a space, and their regular form in a bordism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Model
import Canon.DGGPR.DecoratedCobordism
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Systems of tetrahedra

A system is a finite family of singular tetrahedra with ordered vertices that covers a space,
glued along faces in pairs, with the orders of the vertices kept.  Edges and vertices may be
identified in any way, so both triangulations and glued complexes such as open books are systems.
A system in a bordism is regular when the tetrahedra are smooth near the pieces of the dual graph
of the model, across the faces as well, and are products with the collars at the two ends.

## Main definitions

* `DefectTQFT.TetraSystem W B`: systems in the space `W`, with the free faces on the set `B`.
* `DefectTQFT.TetraSystem.outgoing`: whether the dual strand leaves a tetrahedron by a face.
* `DefectTQFT.TetraSystem.IsRegular`: regular systems in a bordism.
-/

open Set Function
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB

noncomputable section

namespace DefectTQFT

/-- A finite system of ordered tetrahedra in `W`, with signs, glued in pairs along faces; the
faces left free are those on `B`. -/
structure TetraSystem (W : Type) [TopologicalSpace W] (B : Set W) where
  /-- The number of tetrahedra. -/
  card : ℕ
  /-- The tetrahedra. -/
  cell : Fin card → C(stdSimplex ℝ (Fin 4), W)
  /-- Whether a tetrahedron is positive, that is of the orientation of the model. -/
  positive : Fin card → Bool
  /-- The face glued to a face; `none` at a free face. -/
  mate : Fin card × Fin 4 → Option (Fin card × Fin 4)
  mate_symm : ∀ a b, mate a = some b → mate b = some a
  mate_ne : ∀ a, mate a ≠ some a
  /-- Glued faces are equal, vertex by vertex in increasing order. -/
  cell_face : ∀ a b, mate a = some b → ∀ q : stdSimplex ℝ (Fin 3),
    cell a.1 (stdSimplex.map a.2.succAbove q) = cell b.1 (stdSimplex.map b.2.succAbove q)
  /-- The dual strand leaves one of two glued faces and enters the other. -/
  direction : ∀ a b, mate a = some b →
    (positive a.1 == DualModel.isUpper a.2) = !(positive b.1 == DualModel.isUpper b.2)
  /-- Points of the open tetrahedra and open faces are identified by the gluing only. -/
  cell_injective : ∀ (t t' : Fin card) (y y' : stdSimplex ℝ (Fin 4)),
    (Finset.univ.filter fun i => y i = 0).card ≤ 1 → cell t y = cell t' y' →
      (t = t' ∧ y = y') ∨ ∃ j j', mate (t, j) = some (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
        ∀ i, y (j.succAbove i) = y' (j'.succAbove i)
  cell_surjective : ∀ x, ∃ t y, cell t y = x
  /-- Exactly the free faces lie on `B`. -/
  mem_boundary : ∀ (t : Fin card) (y : stdSimplex ℝ (Fin 4)),
    (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (cell t y ∈ B ↔ ∃ j, y j = 0 ∧ mate (t, j) = none)

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- Whether the dual strand leaves the tetrahedron `a.1` by its face `a.2`. -/
def outgoing (a : Fin T.card × Fin 4) : Bool :=
  T.positive a.1 == DualModel.isUpper a.2

theorem outgoing_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    T.outgoing a = !T.outgoing b :=
  T.direction a b h

/-- The barycentre of the standard tetrahedron. -/
def centre : stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩

open Classical in
/-- A tetrahedron in the coordinates of the model. -/
def chart (t : Fin T.card) (p : ℝ × ℝ × ℝ) : W :=
  if h : DualModel.bary p ∈ stdSimplex ℝ (Fin 4) then T.cell t ⟨_, h⟩ else T.cell t centre

/-- The point of the model at the affine position `(u, v)` on the face opposite `j` and at the
depth `s` towards the centre. -/
def inward (j : Fin 4) (u v s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 3 + u) • DualModel.vertex (j.succAbove 0) + (1 / 3 + v) • DualModel.vertex (j.succAbove 1) +
    (1 / 3 - u - v) • DualModel.vertex (j.succAbove 2) - s • DualModel.leg j 1

/-- Two tetrahedra read as one chart around the barycentre of a common face. -/
def sew (a b : Fin T.card × Fin 4) (w : ℝ × ℝ × ℝ) : W :=
  if w.2.2 ≤ 0 then T.chart a.1 (inward a.2 w.1 w.2.1 (-w.2.2))
  else T.chart b.1 (inward b.2 w.1 w.2.1 w.2.2)

end TetraSystem

open scoped Classical in
/-- A system in a bordism is **regular** when each tetrahedron is smooth near its piece of the
dual graph, with its sign, two tetrahedra together are smooth around the barycentre of their
common face, and around the barycentre of a free face a tetrahedron is a product with the collar
of that end. -/
structure TetraSystem.IsRegular {P Q : ClosedOrientedManifold 2} {W : BordismB P Q}
    (T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)) : Prop where
  /-- Smoothness along the piece inside each tetrahedron. -/
  chart_regular : ∀ t, ∀ p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart t) p ∧
      (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation (T.chart t) p
  /-- Smoothness across the common faces. -/
  sew_regular : ∀ a b, T.mate a = some b →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.sew a b) 0
  /-- Products with the collars at the free faces. -/
  collar_regular : ∀ a, T.mate a = none → ∃ δ > 0,
    (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        T.chart a.1 (TetraSystem.inward a.2 u v s) =
          W.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
    ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        T.chart a.1 (TetraSystem.inward a.2 u v s) =
          W.outCollar (Manifold.halfLineMk s, g (u, v))

end DefectTQFT

end
