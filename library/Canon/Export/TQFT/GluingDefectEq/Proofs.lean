/-
The correction of the weight of a composite of weighted bordisms is a Maslov index.
-/
import Canon.Export.TQFT.GluingDefectEq.Statements
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Bordism.Glue

/-!
# The gluing anomaly of weighted bordisms, proved

The subspaces carried along the relation of a bordism are the pushed and pulled subspaces of the
weight of a composite, and the relation is Lagrangian by half lives, half dies.

## Main results

* `Export.gluingDefect_eq_proved`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Export

variable {M N : BordismB.ClosedOrientedManifold 2} (W : BordismB M N)

/-- The image along the relation of a bordism is the pushed subspace. -/
theorem relationImage_boundaryRelation_eq_pushLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    relationImage (boundaryRelation W) L = W.pushLagrangian L := by
  ext z
  constructor
  · rintro ⟨p, ⟨⟨c, rfl⟩, hc, -⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(_, _), ⟨⟨c, rfl⟩, hc, trivial⟩, rfl⟩

/-- The preimage along the relation of a bordism is the pulled subspace. -/
theorem relationPreimage_boundaryRelation_eq_pullLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    relationPreimage (boundaryRelation W) L = W.pullLagrangian L := by
  ext z
  constructor
  · rintro ⟨p, ⟨⟨c, rfl⟩, -, hc⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(_, _), ⟨⟨c, rfl⟩, trivial, hc⟩, rfl⟩

/-- **Gluing anomaly of weighted bordisms.**

Route: as in `gluingDefect_eq`, the pushed and pulled subspaces are rewritten as the
image and the preimage, here for representatives, with the cup pairings and the further clauses, so that theorem is not used.  Each surface has a cup pairing, being an extended surface, and
only one (`IsCupPairing.eq`).  The relations are Lagrangian by
`BordismB.isLagrangianB_range_map_ends`; image and preimage by
`BordismB.isLagrangianB_pushLagrangian` and `BordismB.isLagrangianB_pullLagrangian`; a composite
is the glued bordism with the corrected weight (`BordismB.isGluing_glue`), and as the
cup pairing is unique the correction does not depend on the form. -/
theorem gluingDefect_eq_proved {S T U : BordismB.ExtendedSurface}
    (M : BordismB.ExtendedBordismB S T) (N : BordismB.ExtendedBordismB T U) :
    ∃ (βS : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
      (βT : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
      (βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1)),
      (∀ β, S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βS) ∧
      (∀ β, T.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βT) ∧
      (∀ β, U.surface.IsCupPairing (p := 1) (q := 1) ℝ β ↔ β = βU) ∧
      IsLagrangianRelation βS βT (boundaryRelation M.toBordismB) ∧
      IsLagrangianRelation βT βU (boundaryRelation N.toBordismB) ∧
      βT.IsLagrangianB (relationImage (boundaryRelation M.toBordismB) S.lagrangian) ∧
      βT.IsLagrangianB T.lagrangian ∧
      βT.IsLagrangianB (relationPreimage (boundaryRelation N.toBordismB) U.lagrangian) ∧
      (∃ (X : BordismB.ExtendedBordismB S U)
        (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing N X j₁ j₂) ∧
      ∀ (X : BordismB.ExtendedBordismB S U) (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing N X j₁ j₂ →
        M.weight + N.weight - X.weight =
          βT.maslovIndexB (relationImage (boundaryRelation M.toBordismB) S.lagrangian)
            T.lagrangian (relationPreimage (boundaryRelation N.toBordismB) U.lagrangian) := by
  obtain ⟨βS, hS, -⟩ := S.isLagrangian
  obtain ⟨βT, hT, -⟩ := T.isLagrangian
  obtain ⟨βU, hU, -⟩ := U.isLagrangian
  simp only [relationImage_boundaryRelation_eq_pushLagrangian,
    relationPreimage_boundaryRelation_eq_pullLagrangian]
  refine ⟨βS, βT, βU, fun β => ⟨fun h => h.eq (k := 1) hS, fun h => h ▸ hS⟩,
    fun β => ⟨fun h => h.eq (k := 1) hT, fun h => h ▸ hT⟩,
    fun β => ⟨fun h => h.eq (k := 1) hU, fun h => h ▸ hU⟩,
    M.toBordismB.isLagrangianB_range_map_ends hS hT,
    N.toBordismB.isLagrangianB_range_map_ends hT hU,
    M.toBordismB.isLagrangianB_pushLagrangian hS hT
      (BordismB.ClosedOrientedManifold.IsLagrangianB.of_isCupPairing S.isLagrangian hS),
    BordismB.ClosedOrientedManifold.IsLagrangianB.of_isCupPairing T.isLagrangian hT,
    N.toBordismB.isLagrangianB_pullLagrangian hT hU
      (BordismB.ClosedOrientedManifold.IsLagrangianB.of_isCupPairing U.isLagrangian hU),
    ?_, fun X j₁ j₂ h => ?_⟩
  · exact ⟨⟨BordismB.glue M.toBordismB N.toBordismB, _⟩, _, _,
      BordismB.isGluing_glue _ _, βT, hT, rfl⟩
  · obtain ⟨-, β, hβ, hw⟩ := h
    obtain rfl := hT.eq (k := 1) hβ
    rw [hw, sub_sub_cancel]

end Export

end
