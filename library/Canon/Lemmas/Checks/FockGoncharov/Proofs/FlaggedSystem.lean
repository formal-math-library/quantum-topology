/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FockGoncharov.Atlas.Witnesses.Decorated
import Canon.Lemmas.Checks.FockGoncharov.FramedSystem

/-!
# Two descriptions of the local systems on a ribbon graph

A local system on the surface of a trivalent ribbon graph is read on the dual triangulation, with
matrices and vectors in the triangles, or on the graph, with the transports along the oriented edges
and the flags of the holes beside them. Both descriptions give the same decorated local systems. A
system of matrices and vectors represents a framed local system on the graph, and all those with
different flags at the corners of each vertex arise so. The coordinates agree.

## Main definitions

* `Checks.LocalSystems.DecoratedSystem.equivFlagged`: the two descriptions of decorated local
  systems.
* `Checks.LocalSystems.FramedSystem.flagged`: the framed local system on the graph.

## Main results

* `Checks.LocalSystems.DecoratedSystem.coordinate_equivFlagged`,
  `Checks.LocalSystems.FramedSystem.coordinate_flagged`: the coordinates.
* `Checks.LocalSystems.FramedSystem.exists_flagged_eq`: the framed local systems that arise.
-/

namespace Checks.LocalSystems

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Projectivization
open scoped MatrixGroups

variable {E K : Type*} [Field K] {Γ : TrivalentRibbonGraph E}

namespace DecoratedSystem

/-- **The two descriptions of decorated local systems.** Crossing an edge from one triangle to the
other is the transport along the edge up to the sign of the twist. -/
def equivFlagged : DecoratedSystem Γ K ≃ AtlasSanity.DecoratedSystem Γ K where
  toFun L :=
    { transport d := -L.glue (otherEnd d)
      transport_otherEnd d := by
        rw [otherEnd_otherEnd_eq, neg_mul_neg, L.glue_mul_glue]
        rfl
      flag d := L.vec (Γ.rot d)
      flag_left d := by
        have h := L.glue_smul_vec_rot (otherEnd d)
        rw [otherEnd_otherEnd_eq] at h
        rw [neg_smul_vec, h, neg_neg, RibbonGraphSanity.rot_left] }
  invFun L :=
    { glue d := -L.transport (otherEnd d)
      vec d := L.flag (Γ.rot (Γ.rot d))
      glue_mul_glue d := by
        rw [otherEnd_otherEnd_eq, neg_mul_neg, L.transport_otherEnd]
        rfl
      glue_smul_vec d := by
        rw [neg_smul_vec, AtlasSanity.DecoratedSystem.transport_smul_flag_rot_rot, neg_neg,
          otherEnd_otherEnd_eq, Γ.rot_rot_rot] }
  left_inv L := by
    simp only [otherEnd_otherEnd_eq, neg_neg, Γ.rot_rot_rot]
  right_inv L := by
    simp only [otherEnd_otherEnd_eq, neg_neg, Γ.rot_rot_rot]

/-- The coordinates of decorated local systems agree. -/
theorem coordinate_equivFlagged (L : DecoratedSystem Γ K) :
    (equivFlagged L).coordinate = L.coordinate := by
  funext e
  show AtlasSanity.area (L.vec (Γ.rot (Γ.rot (Γ.rot (e, false))))) (L.vec (Γ.rot (e, false))) = _
  rw [Γ.rot_rot_rot]
  rfl

end DecoratedSystem

namespace FramedSystem

variable (G : FramedSystem Γ K)

/-- The vectors of a framed local system are not zero. -/
theorem vec_ne_zero (d : E × Bool) : G.vec d ≠ 0 := fun h =>
  G.area_ne_zero d (by simp [area, h])

/-- **The framed local system on the graph**: the classes of the matrices in `PGL₂` and the lines
spanned by the vectors. -/
def flagged : AtlasSanity.FramedSystem Γ K where
  transport d := Matrix.ProjGenLinGroup.mk (G.glue (otherEnd d))
  transport_otherEnd d := by
    obtain ⟨c, hc⟩ := G.glue_mul_glue d
    rw [otherEnd_otherEnd_eq, ← map_mul]
    refine Matrix.ProjGenLinGroup.mk_eq_one.2 (Subgroup.mem_center_iff.2 fun g => Units.ext ?_)
    simp only [Units.val_mul, hc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  flag d := Projectivization.mk K (G.vec (Γ.rot d)) (G.vec_ne_zero _)
  flag_left d := by
    obtain ⟨-, c, -, -, -, h⟩ := G.exists_glue_smul_vec (otherEnd d)
    rw [otherEnd_otherEnd_eq] at h
    rw [PGL.mk_smul_mk, eq_comm, mk_eq_mk_iff']
    exact ⟨c, by rw [RibbonGraphSanity.rot_left, h]⟩

/-- The coordinates of framed local systems agree. -/
theorem coordinate_flagged : G.flagged.coordinate = G.coordinate := by
  funext e
  have h (d : E × Bool) : G.flagged.flag d =
      Projectivization.mk K (G.vec (Γ.rot d)) (G.vec_ne_zero _) := rfl
  have h' : G.flagged.transport (otherEnd (e, false)) =
      Matrix.ProjGenLinGroup.mk (G.glue (e, false)) := rfl
  rw [AtlasSanity.FramedSystem.coordinate, AtlasSanity.FramedSystem.edgeRatio, h, h, h, h, h',
    PGL.mk_smul_mk, AtlasSanity.pointCrossRatio_mk, Γ.rot_rot_rot]
  rfl

/-- **Every framed local system on the graph** with different flags at the corners of each vertex is
given by matrices and vectors. -/
theorem exists_flagged_eq (S : AtlasSanity.FramedSystem Γ K)
    (hS : ∀ d, S.flag d ≠ S.flag (Γ.rot d)) : ∃ G : FramedSystem Γ K, G.flagged = S := by
  choose g hg using fun d => Matrix.ProjGenLinGroup.mk_surjective (S.transport (otherEnd d))
  have h1 (d : E × Bool) : ∃ c : K, g d * g (otherEnd d) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h : Matrix.ProjGenLinGroup.mk (g d * g (otherEnd d)) = 1 := by
      rw [map_mul, hg, hg, otherEnd_otherEnd_eq]
      exact S.transport_otherEnd_mul d
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← Units.val_mul, ← hc, Matrix.smul_one_eq_diagonal]; rfl⟩
  have h2 (d : E × Bool) : ∃ c : K, g d • (S.flag (Γ.rot (Γ.rot (otherEnd d)))).rep =
      c • (S.flag (Γ.rot (Γ.rot (Γ.rot d)))).rep := by
    have h := S.transport_smul_flag_rot_rot (otherEnd d)
    rw [← hg, otherEnd_otherEnd_eq, ← (S.flag (Γ.rot _)).mk_rep, ← (S.flag d).mk_rep,
      PGL.mk_smul_mk, mk_eq_mk_iff'] at h
    exact h.imp fun c hc => by rw [Γ.rot_rot_rot, hc]
  refine ⟨⟨g, fun d => (S.flag (Γ.rot (Γ.rot d))).rep, h1, h2,
    fun d => AtlasSanity.area_rep_ne_zero_iff.2 (hS _)⟩, ?_⟩
  have e1 : (fun d => Matrix.ProjGenLinGroup.mk (g (otherEnd d))) = S.transport :=
    funext fun d => by rw [hg, otherEnd_otherEnd_eq]
  have e2 : (fun d => Projectivization.mk K (S.flag (Γ.rot (Γ.rot (Γ.rot d)))).rep
      (rep_nonzero _)) = S.flag := funext fun d => by rw [mk_rep, Γ.rot_rot_rot]
  rcases S with ⟨t, _, f, _⟩
  exact (AtlasSanity.FlaggedSystem.mk.injEq ..).mpr ⟨e1, e2⟩

end FramedSystem

end Checks.LocalSystems
