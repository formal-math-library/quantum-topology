/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Lane

/-!
# Systems drawn as the straight picture of a run

A system of the tetrahedra of a sequence of flips is drawn by a map `Ψ` of space as the straight
picture when along the middle of every piece it is `Ψ` after the spider of the flip and next to
every face it is `Ψ` after the coordinates about the strand of the face, the time being monotone
along the ray, linear at the face and there between the windows of the flips at that triangle.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsDrawn`: the systems drawn by a map.
-/

open Set Filter
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {W : Type} [TopologicalSpace W] {B : Set W}

/-- **A system drawn by `Ψ`** as the straight picture of the flips `l` along the centres `c`, with
the straightenings `S`: `τ` is the time next to a face, `L` that at it and `d` the length of the
rays along which it is used. -/
structure IsDrawn (𝒯 : TetraSystem W B) (Ψ : ℝ × ℝ × ℝ → W) (c : ℝ → Fin n → ℂ)
    (l : List (Flip (Vertex n) N)) (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (idx : Fin 𝒯.card ≃ Fin l.length) (τ : Fin 𝒯.card × Fin 4 → ℝ × ℝ × ℝ → ℝ)
    (L d : Fin 𝒯.card × Fin 4 → ℝ) : Prop where
  /-- The signs are those of the flips. -/
  positive : ∀ k, 𝒯.positive k = l[(idx k).1].positive
  /-- The rays are short. -/
  reach : ∀ a, d a ∈ Ioc (0 : ℝ) (17 / 200)
  /-- Off the rays a tetrahedron is the spider of its flip. -/
  middle : ∀ k, ∀ p ∈ DualModel.square '' RibbonGraphB.unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1,
    (∀ j, ∀ s ∈ Ioc 0 (d (k, j)), p ≠ TetraSystem.inward j 0 0 s) →
      𝒯.chart k =ᶠ[𝓝 p] Ψ ∘ spider (c (((idx k).1 + 1 / 2) / l.length)) l[(idx k).1] (S (idx k))
        l.length (idx k).1
  /-- Next to a face a tetrahedron is the coordinates about the strand of the face. -/
  face : ∀ a, ∀ s ∈ Icc 0 (d a), ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] ((0 : ℝ), (0 : ℝ), s),
    𝒯.chart a.1 (TetraSystem.inward a.2 z.1 z.2.1 z.2.2) =
      Ψ (laneMap c (faceCorners l[(idx a.1).1] a.2) (z.1, z.2.1, τ a z))
  /-- The time is smooth near the ray. -/
  contDiffAt_time : ∀ a, ∀ s ∈ Icc 0 (d a),
    ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), ContDiffAt ℝ ∞ (τ a) z
  /-- The time runs forwards from a lower face and backwards from an upper one. -/
  deriv_time : ∀ a, ∀ s ∈ Icc 0 (d a),
    0 < sense l[(idx a.1).1] a.2 * fderiv ℝ (τ a) ((0 : ℝ), (0 : ℝ), s) (0, 0, 1)
  /-- At the face the time is linear. -/
  time_near : ∀ a, ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
    τ a z = L a + sense l[(idx a.1).1] a.2 * (MoveBall.rate / l.length) * z.2.2
  /-- At the end of a ray the time is that of the window. -/
  time_reach : ∀ a, τ a (0, 0, d a) = windowTime l.length (idx a.1).1
    (S (idx a.1) (slot l[(idx a.1).1].order (TetraSystem.inward a.2 0 0 (d a))))
  /-- A lower face is before its flip and an upper one after it. -/
  level_mem : ∀ a,
    if sense l[(idx a.1).1] a.2 = 1 then L a ∈ Icc (0 : ℝ) ((idx a.1).1 / l.length)
    else L a ∈ Icc ((((idx a.1).1 : ℝ) + 1) / l.length) 1
  /-- The first face at a triangle is at the start. -/
  level_start : ∀ k b, (∀ m (hm : m < (idx k).1) b',
      (l[m]'(hm.trans (idx k).isLt)).pair b' ≠ l[(idx k).1].pair b) →
    L (k, lowerFace l[(idx k).1].order b) = 0
  /-- The last face at a triangle is at the end. -/
  level_end : ∀ k b, (∀ m (hm : m < l.length) b', (idx k).1 < m →
      l[m].pair b' ≠ l[(idx k).1].pair b) →
    L (k, upperFace l[(idx k).1].order b) = 1
  /-- Faces that follow each other at a triangle have one time. -/
  level_next : ∀ k k' b b', (idx k).1 < (idx k').1 →
    l[(idx k').1].pair b' = l[(idx k).1].pair b →
    (∀ m (hm : m < l.length) b'', (idx k).1 < m → m < (idx k').1 →
      l[m].pair b'' ≠ l[(idx k).1].pair b) →
    L (k, upperFace l[(idx k).1].order b) = L (k', lowerFace l[(idx k').1].order b')
  /-- Two glued faces are a lower and an upper one of one strand. -/
  sew : ∀ a b, 𝒯.mate a = some b → sense l[(idx a.1).1] a.2 = -sense l[(idx b.1).1] b.2 ∧
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
      Ψ (laneMap c (faceCorners l[(idx a.1).1] a.2) (z.1, z.2.1, L a + z.2.2)) =
        Ψ (laneMap c (faceCorners l[(idx b.1).1] b.2) (z.1, z.2.1, L b + z.2.2))

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
