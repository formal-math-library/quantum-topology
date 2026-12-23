import Canon.Lemmas.CombinatorialMap.Erasure
import Canon.Lemmas.CombinatorialMap.FirstReturn

/-!
# Renaming the darts and cells of a combinatorial map

Two combinatorial maps are isomorphic when a bijection of their darts commutes with the rotations
and with the exchange of the two ends of an edge. It then carries cells to cells.

## Main definitions

* `CombinatorialMapB.IsRenaming`: a bijection of the darts of two maps that makes them isomorphic.

## Main results

* `CombinatorialMapB.IsRenaming.map_iterate_faceStep`: the boundary walks correspond.
-/

universe u u'

namespace CombinatorialMapB

open Function

variable {D V E F : Type u} {D' V' E' F' : Type u'} [Finite D] [Finite D']

/-- The combinatorial map `M'` is the map `M` with other names for its darts and cells: `ι` sends
each dart of `M'` to the dart of `M` that it names. -/
structure IsRenaming (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) : Prop where
  bijective : Bijective ι
  flip_apply : ∀ x, ι (M'.flip x) = M.flip (ι x)
  rot_apply : ∀ x, ι (M'.rot x) = M.rot (ι x)

namespace IsRenaming

variable {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  (h : M.IsRenaming M' ι)
include h

/-- The steps along the faces correspond. -/
theorem faceStep_apply (x : D') :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (ι x) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h.flip_apply, Equiv.Perm.eq_inv_iff_eq,
    ← h.rot_apply]
  exact congrArg ι (M'.rot.apply_symm_apply _)

/-- The boundary walks of the faces correspond. -/
theorem map_iterate_faceStep (x : D') :
    (List.iterate (M'.rot⁻¹ * M'.flip) x (minimalPeriod (M'.rot⁻¹ * M'.flip) x)).map ι =
      List.iterate (M.rot⁻¹ * M.flip) (ι x) (minimalPeriod (M.rot⁻¹ * M.flip) (ι x)) := by
  have hk : ∀ k : ℕ, ι ((M'.rot⁻¹ * M'.flip)^[k] x) = (M.rot⁻¹ * M.flip)^[k] (ι x) := fun k =>
    (Semiconj.iterate_right (f := ι) (ga := M'.rot⁻¹ * M'.flip) (gb := M.rot⁻¹ * M.flip)
      h.faceStep_apply k) x
  have hp : minimalPeriod (M'.rot⁻¹ * M'.flip) x = minimalPeriod (M.rot⁻¹ * M.flip) (ι x) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hk, h.bijective.1.eq_iff]
  rw [hp, ← List.range_map_iterate, ← List.range_map_iterate, List.map_map]
  exact List.map_congr_left fun k _ => hk k

/-- Two darts start at one vertex when their images do. -/
theorem vert_eq_iff (x y : D') : M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y) := by
  rw [M'.vert_eq_iff, M.vert_eq_iff]
  exact sameCycle_iff_of_firstReturn M.rot M'.rot ι h.bijective.1
    (fun x => ⟨0, h.rot_apply x, fun m hm => absurd hm m.not_lt_zero⟩) x y

/-- Two darts are ends of one edge when their images are. -/
theorem edge_eq_iff (x y : D') : M'.edge x = M'.edge y ↔ M.edge (ι x) = M.edge (ι y) := by
  rw [M'.edge_eq_iff, M.edge_eq_iff, ← h.flip_apply, h.bijective.1.eq_iff, h.bijective.1.eq_iff]

/-- Two darts lie on one face when their images do. -/
theorem face_eq_iff (x y : D') : M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) := by
  rw [M'.face_eq_iff, M.face_eq_iff]
  exact sameCycle_iff_of_firstReturn (M.rot⁻¹ * M.flip) (M'.rot⁻¹ * M'.flip) ι h.bijective.1
    (fun x => ⟨0, h.faceStep_apply x, fun m hm => absurd hm m.not_lt_zero⟩) x y

end IsRenaming

end CombinatorialMapB
