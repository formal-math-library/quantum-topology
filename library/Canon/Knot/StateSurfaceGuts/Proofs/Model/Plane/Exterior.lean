/-
The drawing with cans and its exteriors clear of the levels.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Clear
import Canon.Knot.Complement
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Exterior
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# The drawing with cans and its clear exteriors

Over every plane diagram there is a link with the surface of cans of height `3` and bands of height
`1 / 4`, and inside every neighbourhood of the link an adapted exterior which also leaves out only
points of the clear neighbourhood, has its boundary off the clear set and has round middle tubes
of a radius under `1 / 4`; the region above the plane off the surface is connected inside it.  The
link lies in the plane off the boxes and crosses in them with the profile of a band.

## Main results

* `SkeinStructure.StateSurface.exists_canDrawing`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ}

/-- **The drawing with cans and its exteriors.** -/
theorem exists_canDrawing (D : PlaneDiagram n) :
    ∃ (X : BoxSystem D) (S : X.StateDiscs)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos) ∧
      L.toSphere.carrier ⊆ X.clearNhd ∧
      (∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0) ∧
      (∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
        fun s => -bandProfile s) ∧
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ (r : ℝ) (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), r ∈ Ioo 0 outer ∧
          L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E ∧
          Eᶜ ⊆ U ∧ Eᶜ ⊆ X.clearNhd ∧
          Disjoint (frontier E) (Knot.stereoInv '' X.clearSet) ∧
          IsPreconnected
            (Knot.stereoInv '' ({P | 0 < P 2} \ S.canSurface (1 / 4) one_pos) ∩ interior E) ∧
          ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
            (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖) := by
  obtain ⟨X⟩ := nonempty_boxSystem D
  obtain ⟨S⟩ := X.nonempty_stateDiscs
  obtain ⟨L, hL, hax, hflat, hbox⟩ := X.exists_link (δ := 1 / 4) (by norm_num)
  have hclear := X.carrier_toSphere_subset_clearNhd hL hax hflat
  have hF := S.isAllAStateSurface_canSurface one_pos (δ := 1 / 4) (by norm_num) (by norm_num) hL
    hflat hbox
  refine ⟨X, S, L, hF, hclear, hflat, hbox, fun U hU hLU => ?_⟩
  obtain ⟨V, hV, hLV, hVc⟩ :=
    normal_exists_closure_subset L.toSphere.isClosed_carrier X.isOpen_clearNhd hclear
  obtain ⟨r, ⟨E, hE, hEU, hconn, hround⟩, hr⟩ :=
    ((S.eventually_exists_adapted_exterior one_pos (δ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) hL hax hflat
      (isSimplyConnected_setOf_pos_diff hF).isPathConnected.isConnected.isPreconnected
      (hU.inter hV) (subset_inter hLU hLV)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < outer by norm_num [outer]))).exists
  have hfr : frontier E ⊆ X.clearNhd := by
    rw [← frontier_compl E]
    exact (frontier_subset_closure.trans (closure_mono (hEU.trans inter_subset_right))).trans hVc
  refine ⟨r, E, hr, hE, hEU.trans inter_subset_left,
    (hEU.trans inter_subset_right).trans (subset_closure.trans hVc), ?_, hconn, hround⟩
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨q, hq, rfl⟩ := hy'
  exact Knot.stereoInv_injective.mem_set_image.1 (hfr hy) hq

end SkeinStructure.StateSurface

end
