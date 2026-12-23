/-
Neighbourhoods in a space glued from truncated tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Compact
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Flags
import Canon.Lemmas.TopManifold.BoundaryParametrisation

/-!
# Neighbourhoods in a space glued from truncated tetrahedra

A set is a neighbourhood of a point of the glued space as soon as, in every tetrahedron that
contains the point, it contains all nearby points.

## Main results

* `ComparisonTheorems.IdealTriangulation.isOpenEmbedding_flagPoint`
* `ComparisonTheorems.IdealTriangulation.mem_nhds_of_forall_flagPoint`
* `ComparisonTheorems.IdealTriangulation.exists_homeomorph_of_forall_ideal`: the space of a triangulation
  whose vertices are all cut off is glued from copies of one truncated tetrahedron.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Equiv.Perm (Fin 4)}

/-- The points of a tetrahedron, with coordinates read in the order of a flag, form an open part of
the disjoint union of the tetrahedra. -/
theorem isOpenEmbedding_flagPoint (φ : Tet × Equiv.Perm (Fin 4)) :
    IsOpenEmbedding (flagPoint φ) := by
  let e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) :=
    { toFun := fun x => x ∘ φ.2.symm
      invFun := fun x => x ∘ φ.2
      left_inv := fun x => funext fun i => congrArg x (φ.2.symm_apply_apply i)
      right_inv := fun x => funext fun i => congrArg x (φ.2.apply_symm_apply i)
      continuous_toFun := continuous_pi fun _ => continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_apply _ }
  have he : ∀ x, x ∈ Piece ↔ e x ∈ Piece := fun x => by
    rw [mem_piece, mem_piece]
    exact and_congr φ.2.symm.surjective.forall (and_congr
      (by rw [show ∑ i, e x i = ∑ i, x i from Equiv.sum_comp φ.2.symm x])
      φ.2.symm.surjective.forall)
  exact (IsOpenEmbedding.sigmaMk (σ := fun _ : Tet => Piece) (i := φ.1)).comp
    (e.subtype he).isOpenEmbedding

/-- A set is a neighbourhood of a point of the glued space as soon as, in every tetrahedron that
contains the point, it contains all points with nearby coordinates. -/
theorem mem_nhds_of_forall_flagPoint [Finite Tet] {p : GluedSpace side perm fun _ _ => True}
    {S : Set (GluedSpace side perm fun _ _ => True)}
    (h : ∀ z : Σ _ : Tet, Piece, Quot.mk _ z = p → ∃ φ x, flagPoint φ x = z ∧
      ∀ᶠ y in 𝓝 x, Quot.mk _ (flagPoint φ y) ∈ S) : S ∈ 𝓝 p := by
  have := fun t => compactSpace_truncatedTetrahedron ((fun _ _ => True : Tet → Fin 4 → Prop) t)
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  let f : (Σ _ : Tet, Piece) → GluedSpace side perm fun _ _ => True := Quot.mk _
  have hf : Continuous f := continuous_quot_mk
  refine hf.isClosedMap.mem_nhds_of_forall_preimage_mem Quot.mk_surjective fun z hz => ?_
  obtain ⟨φ, x, rfl, hx⟩ := h z hz
  rwa [← (isOpenEmbedding_flagPoint φ).map_nhds_eq]

/-- A triangulation all of whose vertices are cut off gives a homeomorphism from the space glued
from copies of one truncated tetrahedron. -/
theorem exists_homeomorph_of_forall_ideal {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hI : ∀ t a, T.ideal t a) :
    ∃ e : GluedSpace T.side T.perm (fun _ _ => True) ≃ₜ M,
      ∀ (t : T.Tet) (x : Fin 4 → ℝ) (hx : x ∈ Piece) (hx' : x ∈ truncatedTetrahedron (T.ideal t)),
        e (Quot.mk _ ⟨t, x, hx⟩) = T.homeo (Quot.mk _ ⟨t, x, hx'⟩) := by
  obtain ⟨Tet, Face, side, perm, hperm, ideal, hideal, e⟩ := T
  obtain rfl : ideal = fun _ _ => True := funext fun t => funext fun a => eq_true (hI t a)
  exact ⟨e, fun _ _ _ _ => rfl⟩

end ComparisonTheorems.IdealTriangulation
