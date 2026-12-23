/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.SmoothCells

/-!
# Straightenings and lens heights along a direction

What the cells of an open book use of the shift of the model tetrahedron that stands the rays of
the faces along a direction `(a, b, 1)`, and of a height of the model that increases along the
lines of this direction.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsStraightening`: the properties of the shift.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsLens`: the properties of the height.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsStraightening.mem_openTetrahedron`: the inside goes
  inside.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary)
open TetraSystem (inward)
open MoveBall (solid lowerDepth upperDepth along rise IsPiecePoint)

/-- A shift of the model that stands the rays of the faces along the direction `(e, 1)` up to the
depth `δ`. -/
structure IsStraightening (e : ℝ × ℝ) (δ : ℝ) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The depth is positive. -/
  pos : 0 < δ
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ S
  /-- It is a bijection of the tetrahedron. -/
  bijOn : BijOn S solid solid
  /-- The boundary is fixed. -/
  boundary : ∀ w ∈ solid, ∀ i, bary w i = 0 → S w = w
  /-- It keeps the orientation. -/
  det_pos : ∀ w ∈ solid, 0 < det3 (fderiv ℝ S w (1, 0, 0)) (fderiv ℝ S w (0, 1, 0))
    (fderiv ℝ S w (0, 0, 1))
  /-- The rays afterwards run along the direction. -/
  ray : ∀ j u v s, |u| ≤ δ → |v| ≤ δ → 0 ≤ s → s ≤ δ →
    S (inward j u v s) = inward j u v 0 + (s * rise e j) • (e.1, e.2, 1)
  /-- Off the short rays the pieces keep their depths. -/
  piece : ∀ w, IsPiecePoint w → (δ ≤ lowerDepth (S w) ∧ δ ≤ upperDepth (S w)) ∨
    ∃ j s, 0 < s ∧ s ≤ δ ∧ w = inward j 0 0 s

/-- A height of the model from the lower to the upper faces along the direction `(e, 1)`, affine
in the vertical coordinate below the depth `ε` under all faces. -/
structure IsLens (e : ℝ × ℝ) (ε : ℝ) (H : ℝ × ℝ × ℝ → ℝ) : Prop where
  /-- It is between zero and one. -/
  mem : ∀ w ∈ solid, H w ∈ Icc (0 : ℝ) 1
  /-- It is zero on the lower faces. -/
  lower : ∀ w ∈ solid, lowerDepth w = 0 → H w = 0
  /-- It is one on the upper faces. -/
  upper : ∀ w ∈ solid, 0 < lowerDepth w → upperDepth w = 0 → H w = 1
  /-- It is continuous off the edges in both sides. -/
  continuousAt : ∀ w ∈ solid, (0 < lowerDepth w ∨ 0 < upperDepth w) → ContinuousAt H w
  /-- It increases along the lines. -/
  lt : ∀ w ∈ solid, ∀ t, 0 < t → along e w t ∈ solid → H w < H (along e w t)
  /-- Inside it increases at a positive rate. -/
  add_le : ∀ w ∈ solid, 0 < lowerDepth w → 0 < upperDepth w →
    ∃ c > 0, ∀ᶠ t in 𝓝[>] 0, H w + c * t ≤ H (along e w t)
  /-- It is smooth where every depth is smooth or past `ε`. -/
  contDiffAt : ∀ w ∈ solid, (0 < lowerDepth w ∨ 0 < upperDepth w) →
    (w.2.1 ≠ 0 ∨ ε < lowerDepth w) → (w.1 ≠ 0 ∨ ε < upperDepth w) → ContDiffAt ℝ ∞ H w
  /-- Away from the faces it is affine in the vertical coordinate. -/
  middle : ∀ w, ε ≤ lowerDepth w → ε ≤ upperDepth w → H w = (1 + w.2.2 / 4) / 2
  /-- Away from the lower faces it is past the collar of the lower side. -/
  ge_of_lower : ∀ w ∈ solid, ε ≤ lowerDepth w → 1 / 5 ≤ H w
  /-- Away from the upper faces it is before the collar of the upper side. -/
  le_of_upper : ∀ w ∈ solid, ε ≤ upperDepth w → H w ≤ 4 / 5

variable {e : ℝ × ℝ} {δ : ℝ} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The inside goes inside.** -/
theorem IsStraightening.mem_openTetrahedron (hS : IsStraightening e δ S) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ DualModel.openTetrahedron) : S w ∈ DualModel.openTetrahedron := fun i => by
  have hs : w ∈ solid := fun i => (hw i).le
  refine (hS.bijOn.mapsTo hs i).lt_of_ne' fun h => (hw i).ne' ?_
  rwa [hS.bijOn.injOn (hS.bijOn.mapsTo hs) hs (hS.boundary _ (hS.bijOn.mapsTo hs) i h)] at h

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
