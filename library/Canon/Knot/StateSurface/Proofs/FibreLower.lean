/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.StateSurface.Proofs.Injective.Regions
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions

/-!
# The lower system of a drawing

The discs and boxes of a drawing of a state surface are a system of discs and boxes below the
projection plane, so the regions below the plane off the surface are simply connected and are
told apart by the sides of the discs.

## Main definitions

* `SkeinStructure.StateSurface.Drawing.lowerSystem`

## Main results

* `SkeinStructure.StateSurface.Drawing.surface_lowerSystem`: its surface is the state surface.
-/

noncomputable section

open Set Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V)

/-- The band of a drawing over a box of the plane model is its band. -/
theorem band_eq_planeBand {c : Fin C.numCrossings} {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ : ∀ u, d.box c u = Diagram.coordPairL (ψ u)) :
    Diagram.PlaneDiagram.band ψ (d.hi c) (d.lo c) = d.band c := by
  ext p
  simp only [Diagram.PlaneDiagram.band, band, bandPoint, mem_image, Prod.exists, mem_prod,
    mem_ofPred_eq, hψ, planeHeightHomeomorph_coordPairL, bandBase]
  constructor
  · rintro ⟨s, hs, u, hu, rfl⟩
    exact ⟨s, u, ⟨hs, hu⟩, rfl⟩
  · rintro ⟨s, u, ⟨hs, hu⟩, rfl⟩
    exact ⟨s, hs, u, hu, rfl⟩

/-- The boxes and discs of a drawing, as a system below the projection plane. -/
def lowerSystem : LowerSystem (Fin C.numCrossings) d.numDiscs where
  φ c := (d.finBox c).choose
  a := d.hi
  b := d.lo
  Δ := d.disc
  box c := (d.finBox c).choose_spec.2
  disjoint_box c e h := by
    refine Disjoint.of_image (f := Diagram.coordPairL) ?_
    simp only [← image_comp]
    rw [show Diagram.coordPairL ∘ (d.finBox c).choose = d.box c from
      funext fun u => ((d.finBox c).choose_spec.1 u).symm,
      show Diagram.coordPairL ∘ (d.finBox e).choose = d.box e from
      funext fun u => ((d.finBox e).choose_spec.1 u).symm]
    exact d.disjoint_box h
  isEmbedding := d.isEmbedding_disc
  flat := d.flat_disc
  disjoint_disc := d.disjoint_disc
  rim := d.disc_height
  meet j c p hp := by
    rw [band_eq_planeBand d (d.finBox c).choose_spec.1] at hp
    obtain ⟨hpΔ, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hp
    show d.bandPoint c (s, u) 2 = 0
    rw [bandPoint_height]
    rcases d.disc_inter_band j c s hs u hu hpΔ with rfl | rfl <;> simp [d.hi_end, d.lo_end]

/-- The surface of the lower system of a drawing is the state surface. -/
theorem surface_lowerSystem : d.lowerSystem.surface = F := by
  refine Eq.trans ?_ d.surface_eq.symm
  refine congrArg (_ ∪ ·) (iUnion_congr fun c => ?_)
  exact band_eq_planeBand d (d.finBox c).choose_spec.1

end SkeinStructure.StateSurface.Drawing
