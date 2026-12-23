/-
Layerings that follow the slices of a surface outside boxes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Spans
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Slices
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Windows
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Layerings of sections

A layering follows the slices of a surface off boxes round vertices: a box has its gap, in which
the polygons go round the window, and between two boxes the polygons are the slices.

## Main definitions

* `LowDimensionalTopology.Tower.Layering.gapUnion`: the curves in a gap at a height.
* `LowDimensionalTopology.Tower.IsSectionLayering`.
-/

open Set Filter Topology Jordan Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

namespace Layering

variable (D : Layering)

/-- The tubes in a gap. -/
def inGap (g : ℕ) : Finset (Fin D.tubeCount) := by
  classical
  exact Finset.univ.filter fun e => (D.gap e : ℕ) = g

/-- The curves in a gap at a height. -/
def gapUnion (g : ℕ) (t : ℝ) : Set ℂ :=
  ⋃ e ∈ D.inGap g, D.polygon e t

theorem mem_inGap {D : Layering} {g : ℕ} {e : Fin D.tubeCount} :
    e ∈ D.inGap g ↔ (D.gap e : ℕ) = g := by
  classical
  simp [inGap]

end Layering

/-- A layering follows the slices of a surface off boxes round the vertices `v j`. -/
structure IsSectionLayering (T : Finset (Finset Space3)) (S : Set Space3) (c : ℂ) (ρ η : ℝ)
    {N : ℕ} (v : Fin N → Space3) (D : Layering) : Prop where
  /-- There are two gaps for each vertex. -/
  gapCount_eq : D.gapCount = 2 * N
  /-- The bottom of a box. -/
  level_bottom : ∀ j : Fin N, D.level (2 * j) = v j 2 - η
  /-- The top of a box. -/
  level_top : ∀ j : Fin N, D.level (2 * j + 1) = v j 2 + η
  /-- Above a box the polygons are the slices. -/
  plain : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j + 1)) (D.level (2 * j + 2)),
    D.gapUnion (2 * j + 1) t = sliceSet S t
  /-- In the gap of a box the polygons outside the window are the slices. -/
  box_off : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)), ∀ z ∉ window c ρ (v j),
    z ∈ D.gapUnion (2 * j) t ↔ z ∈ sliceSet S t
  /-- They avoid the open window. -/
  box_interior : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)),
    Disjoint (D.gapUnion (2 * j) t) (interior (window c ρ (v j)))
  /-- The slices meet the rim where the polygons begin and end to follow it. -/
  box_rim : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)),
    sliceSet S t ∩ frontier (window c ρ (v j)) ⊆
      D.gapUnion (2 * j) t ∩ closure (frontier (window c ρ (v j)) \ D.gapUnion (2 * j) t)
  /-- They are straight off finitely many points. -/
  box_flat : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)),
    ∃ F : Set ℂ, F.Finite ∧ ∀ z ∈ D.gapUnion (2 * j) t, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ D.gapUnion (2 * j) t) ↔ ∃ r : ℝ, y - z = r • d
  /-- They enclose the middle of the window evenly. -/
  box_even : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)),
    planeProj (v j) ∉ oddInside (D.inGap (2 * j)) fun e => D.polygon e t
  /-- On the rim they change only at the slices. -/
  box_open : ∀ j : Fin N, ∀ t ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)),
    ∀ z ∈ frontier (window c ρ (v j)), z ∈ D.gapUnion (2 * j) t → z ∉ sliceSet S t →
      ∀ᶠ a in 𝓝 (t, z), a.1 ∈ Icc (D.level (2 * j)) (D.level (2 * j + 1)) →
        a.2 ∈ frontier (window c ρ (v j)) → a.2 ∈ D.gapUnion (2 * j) a.1

/-- A slice outside the heights of the vertices is empty. -/
theorem sliceSet_triangles_eq_empty {T : Finset (Finset Space3)} {S : Set Space3}
    (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) {s : ℝ}
    (h : (∀ x ∈ vertices T, s < x 2) ∨ ∀ x ∈ vertices T, x 2 < s) : sliceSet S s = ∅ := by
  subst hU
  simp only [sliceSet, preimage_iUnion, iUnion_eq_empty]
  exact fun t ht => sliceSet_eq_empty
    (h.imp (fun h x hx => h x (mem_vertices.2 ⟨t, ht, hx⟩))
      fun h x hx => h x (mem_vertices.2 ⟨t, ht, hx⟩))

end LowDimensionalTopology.Tower
