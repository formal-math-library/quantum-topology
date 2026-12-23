/-
Charts of the sphere with four holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Surface.LegoGraph.Witnesses.FusionNot

/-!
# Charts of the sphere with four holes

A chart of the whole sphere with four holes is injective on the closed disc with holes: each
boundary circle is the image of one circle.

## Main result

* `FurtherNotions.SeamMoves.injOn_holedDisc`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness Surface.FusionNotWitness
open BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherNotions.SeamMoves

variable {V : Set Sphere4} {φ : ℂ → Sphere4}

/-- Marked points in one boundary circle are equal. -/
theorem eq_of_marked {B : Set Sphere4} (hB : IsBoundaryCircle (𝓡∂ 2) B) {p q : Sphere4}
    (hp : p ∈ eSurface.markedPoints) (hpB : p ∈ B) (hq : q ∈ eSurface.markedPoints)
    (hqB : q ∈ B) : p = q := by
  obtain ⟨x, hx, rfl⟩ := hB
  exact (eSurface.existsUnique_markedPoint x hx).unique ⟨hp, hpB⟩ ⟨hq, hqB⟩

/-- Boundary circles with a common point are equal. -/
theorem eq_of_isBoundaryCircle {B B' : Set Sphere4} (hB : IsBoundaryCircle (𝓡∂ 2) B)
    (hB' : IsBoundaryCircle (𝓡∂ 2) B') {p : Sphere4} (hp : p ∈ B) (hp' : p ∈ B') : B = B' := by
  obtain ⟨x, -, rfl⟩ := hB
  obtain ⟨y, -, rfl⟩ := hB'
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq hp']

/-- A chart of the whole sphere with four holes is injective. -/
theorem injOn_holedDisc (hV : V ∩ (𝓡∂ 2).boundary Sphere4 ⊆ eSurface.markedPoints)
    (hφ : IsPieceChart eSurface ∅ V 4 fourHoles φ) : InjOn φ (holedDisc 4 fourHoles) := by
  obtain ⟨hc, hi, hcut, -, hcirc, hv⟩ := id hφ
  have hU := NonAdjacent.eq_of_isCutComponent hcut
  have hB : ∀ k, IsBoundaryCircle (𝓡∂ 2) (φ '' sphere (sphere4.centre k) (sphere4.radius k)) :=
    fun k => (hcirc _ (circles_eq ▸ mem_range_self k)).2.resolve_left (notMem_empty _)
  have hmark : ∀ k, φ (vertex k) ∈ eSurface.markedPoints := fun k => by
    refine hV ⟨hv (vertices_eq ▸ mem_range_self k), ?_⟩
    obtain ⟨x, -, hx⟩ := hB k
    exact connectedComponentIn_subset _ _ (hx ▸ mem_image_of_mem φ (vertex_mem_sphere k))
  have hcircle : ∀ {z}, z ∈ holedDisc 4 fourHoles → z ∉ openHoledDisc 4 fourHoles →
      ∃ k, z ∈ sphere (sphere4.centre k) (sphere4.radius k) := fun hz hz' => by
    obtain ⟨C, hC, hzC⟩ := (mem_openHoledDisc_or_mem_circle hz).resolve_left hz'
    obtain ⟨k, rfl⟩ := circles_eq ▸ hC
    exact ⟨k, hzC⟩
  have hsurj : ∀ j, ∃ k, φ (vertex k) = lift (vertex j) := fun j => by
    have hcl : vertex j ∈ closure (openHoledDisc 4 fourHoles) := by
      refine (FurtherTheorems.MaximalMarkings.circle_spec (by norm_num) (fun w hw => ?_)
        (fun z hz w hw hzw => ?_) (circles_eq ▸ mem_range_self j) (vertex_mem_sphere j)).2.2
      · simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> norm_num
      · simp only [fourHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hz hw
        rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first | exact (hzw rfl).elim | norm_num [dist_eq_norm]
    have hsub : lift '' openHoledDisc 4 fourHoles ⊆ φ '' openHoledDisc 4 fourHoles := by
      rw [hU, ← inner_eq, lift_image sphere4.inner_subset_carrier, boundary_eq]
      exact fun x hx h => h.2 hx
    have hmem : lift (vertex j) ∈ φ '' holedDisc 4 fourHoles := by
      refine closure_minimal (hsub.trans (image_mono (openHoledDisc_subset _ _)))
        ((isCompact_holedDisc _ _).image_of_continuousOn hc).isClosed
        ((continuousOn_lift _ (vertex_mem_carrier j)).mono ?_ |>.mem_closure_image hcl)
      exact inner_eq ▸ sphere4.inner_subset_carrier
    obtain ⟨z, hz, hzj⟩ := hmem
    have hzo : z ∉ openHoledDisc 4 fourHoles := fun h =>
      hU.subset (mem_image_of_mem φ h) (hzj ▸ lift_vertex_mem_boundary j)
    obtain ⟨k, hk⟩ := hcircle hz hzo
    refine ⟨k, eq_of_marked (hB k) (hmark k) (mem_image_of_mem φ (vertex_mem_sphere k)) ?_
      (hzj ▸ mem_image_of_mem φ hk)⟩
    change (lift (vertex j) : ℂ) ∈ vertices 4 fourHoles
    rw [val_lift (vertex_mem_carrier j), vertices_eq]
    exact mem_range_self j
  choose σ hσ using hsurj
  have hσi : Function.Injective σ := fun i j e =>
    lift_vertex_injective ((hσ i).symm.trans (e ▸ hσ j))
  have hinj : Function.Injective fun k => φ (vertex k) := by
    have hb := Finite.surjective_of_injective hσi
    intro i j e
    obtain ⟨i, rfl⟩ := hb i
    obtain ⟨j, rfl⟩ := hb j
    exact congrArg σ (lift_vertex_injective ((hσ i).symm.trans (e.trans (hσ j))))
  intro z hz w hw e
  by_cases hzo : z ∈ openHoledDisc 4 fourHoles
  · exact hi hzo (mem_open_of_apply_mem hφ hw (e ▸ mem_image_of_mem φ hzo)) e
  by_cases hwo : w ∈ openHoledDisc 4 fourHoles
  · exact (hzo (mem_open_of_apply_mem hφ hz (e ▸ mem_image_of_mem φ hwo))).elim
  obtain ⟨i, hzi⟩ := hcircle hz hzo
  obtain ⟨j, hwj⟩ := hcircle hw hwo
  have hBe := eq_of_isBoundaryCircle (hB i) (hB j) (mem_image_of_mem φ hzi)
    (e ▸ mem_image_of_mem φ hwj)
  obtain rfl := hinj (eq_of_marked (hB i) (hmark i) (mem_image_of_mem φ (vertex_mem_sphere i))
    (hmark j) (hBe ▸ mem_image_of_mem φ (vertex_mem_sphere j)))
  exact (hcirc _ (circles_eq ▸ mem_range_self i)).1 hzi hwj e

end FurtherNotions.SeamMoves
