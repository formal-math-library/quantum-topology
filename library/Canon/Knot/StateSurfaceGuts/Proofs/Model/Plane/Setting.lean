/-
The drawings in which plane systems are built.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Exterior
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Shell
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperBall

/-!
# The setting of the plane systems

Over every plane diagram there is a drawing with cans and bands, the link in the plane off the
boxes, and inside every neighbourhood of the link an adapted exterior with round middle tubes,
clear of the levels and of their boundary, in which the region above the plane off the surface is
connected, together with a box size that is room for the surface, is deep and has columns in the
exterior.

## Main results

* `SkeinStructure.StateSurface.exists_planeSetting`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ}

/-- **The setting of the plane systems.** -/
theorem exists_planeSetting (D : PlaneDiagram n) :
    ∃ (X : BoxSystem D) (S : X.StateDiscs)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos) ∧
      (∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0) ∧
      (∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
        fun s => -bandProfile s) ∧
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ (r R : ℝ) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), r ∈ Ioo 0 outer ∧
          L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E ∧
          Eᶜ ⊆ U ∧ Eᶜ ⊆ X.clearNhd ∧
          Disjoint (frontier E) (Knot.stereoInv '' X.clearSet) ∧
          IsPreconnected
            (Knot.stereoInv '' ({P | 0 < P 2} \ S.canSurface (1 / 4) one_pos) ∩ interior E) ∧
          (∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
            (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖)) ∧
          S.IsRoom R ∧ S.IsDeep R ∧ X.HasColumns E R ∧
          ∃ (Y : Type) (_ : TopologicalSpace Y) (π : Y → E), Manifold3.IsCutAlongSurface
            (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π := by
  obtain ⟨X, S, L, hF, -, hflat, hbox, hU⟩ := exists_canDrawing D
  obtain ⟨R₁, hR₁⟩ := S.exists_isRoom
  obtain ⟨R₂, hR₂⟩ := S.exists_isDeep
  obtain ⟨R₃, V, hV, hLV, hcol⟩ := X.exists_hasColumns S hF.1
  refine ⟨X, S, L, hF, hflat, hbox, fun U hUo hLU => ?_⟩
  obtain ⟨r, E, hr, hE, hEU, hclear, hfr, hconn, hround⟩ :=
    hU (U ∩ V) (hUo.inter hV) (subset_inter hLU hLV)
  have h := le_max_left (max R₁ R₂) R₃
  exact ⟨r, max (max R₁ R₂) R₃, E, hr, hE, hEU.trans inter_subset_left, hclear, hfr, hconn, hround,
    hR₁ _ ((le_max_left _ _).trans h), hR₂ _ ((le_max_right _ _).trans h),
    hcol E (hEU.trans inter_subset_right) _ (le_max_right _ _),
    exists_isCutAlongSurface_exterior hF hE⟩

end SkeinStructure.StateSurface

end
