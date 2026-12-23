/-
The Lagrangian subspaces that defect cobordisms carry from one end to the other.
-/
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.FurtherTheory.PointDefects.StarRest
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Carried subspaces and classes of decorated bordisms

Two defect cobordisms with one class of decorated bordisms are homeomorphic relative to the ends,
so they carry the same subspaces of the first cohomology from end to end.

## Main results

* `DefectTQFT.RTDefect.exists_homeomorph_of_toHom_eq`: the homeomorphism.
* `DefectTQFT.RTDefect.pushLagrangian_eq_of_toHom_eq`,
  `DefectTQFT.RTDefect.pullLagrangian_eq_of_toHom_eq`: the carried subspaces.
-/

open AlgebraicTopology BordismB FurtherTheory FieldTheoryResults.RTDefect

noncomputable section

universe u

namespace DefectTQFT.RTDefect

section Homeomorph

variable {m : ℕ} {P Q : BordismB.ClosedOrientedManifold m} {V V' : BordismB P Q}
  (k : V.carrier ≃ₜ V'.carrier)

/-- A homeomorphism relative to the ends keeps the subspaces carried forwards. -/
theorem pushLagrangian_eq_of_homeomorph (hi : ∀ x, k (V.inEnd x) = V'.inEnd x)
    (ho : ∀ y, k (V.outEnd y) = V'.outEnd y)
    (L : Submodule ℝ (singularCohomologyB ℝ P.carrier ℝ 1)) :
    V.pushLagrangian L = V'.pushLagrangian L := by
  have hin : V'.inEnd = (k : C(V.carrier, V'.carrier)).comp V.inEnd :=
    ContinuousMap.ext fun x => (hi x).symm
  have hout : V'.outEnd = (k : C(V.carrier, V'.carrier)).comp V.outEnd :=
    ContinuousMap.ext fun y => (ho y).symm
  unfold BordismB.pushLagrangian
  rw [hin, hout, singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp, Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
      (k : C(V.carrier, V'.carrier)) (k.symm : C(V'.carrier, V.carrier)) k.symm_apply_apply)]

/-- A homeomorphism relative to the ends keeps the subspaces carried backwards. -/
theorem pullLagrangian_eq_of_homeomorph (hi : ∀ x, k (V.inEnd x) = V'.inEnd x)
    (ho : ∀ y, k (V.outEnd y) = V'.outEnd y)
    (L : Submodule ℝ (singularCohomologyB ℝ Q.carrier ℝ 1)) :
    V.pullLagrangian L = V'.pullLagrangian L := by
  have hin : V'.inEnd = (k : C(V.carrier, V'.carrier)).comp V.inEnd :=
    ContinuousMap.ext fun x => (hi x).symm
  have hout : V'.outEnd = (k : C(V.carrier, V'.carrier)).comp V.outEnd :=
    ContinuousMap.ext fun y => (ho y).symm
  unfold BordismB.pullLagrangian
  rw [hin, hout, singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp, Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
      (k : C(V.carrier, V'.carrier)) (k.symm : C(V'.carrier, V.carrier)) k.symm_apply_apply)]

end Homeomorph

variable {D : DefectData.{u} 3} {S T : DefectSurface D} {M M' : DefectCobordism S T}

/-- Defect cobordisms with one class of decorated bordisms are homeomorphic relative to the
ends. -/
theorem exists_homeomorph_of_toHom_eq (h : M.shape.toHom = M'.shape.toHom) :
    ∃ k : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier,
      (∀ x, k (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x) ∧
        ∀ y, k (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y := by
  obtain ⟨(e : StratifiedComplex.Iso M.shape.complex M'.shape.complex), hi, ho⟩ :=
    DefectBordism.equivalent_iff_isoRelEnds.1 (DefectBordism.toHom_eq_toHom_iff.1 h)
  have hk : ∀ p, bordismSpace M' (e.toHomeomorph ((bordismSpace M).symm (bordismSpace M p))) =
      bordismSpace M' (e.toHomeomorph p) := fun p => by rw [Homeomorph.symm_apply_apply]
  refine ⟨(bordismSpace M).symm.trans (e.toHomeomorph.trans (bordismSpace M')), fun x => ?_,
    fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective x
    have hz : e.toHomeomorph (inPoint M z) = inPoint M' z :=
      Subtype.ext (isAlong_of_fixes hi z (inPoint M z) rfl)
    rw [← bordismSpace_inPoint, ← bordismSpace_inPoint, ← hz]
    exact hk _
  · obtain ⟨z, rfl⟩ := (surfaceSpace T).surjective y
    have hz : e.toHomeomorph (outPoint M z) = outPoint M' z :=
      Subtype.ext (isAlong_of_fixes ho z (outPoint M z) rfl)
    rw [← bordismSpace_outPoint, ← bordismSpace_outPoint, ← hz]
    exact hk _

/-- The subspaces carried forwards depend on the class alone. -/
theorem pushLagrangian_eq_of_toHom_eq (h : M.shape.toHom = M'.shape.toHom)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    M.toBordismB.pushLagrangian L = M'.toBordismB.pushLagrangian L := by
  obtain ⟨k, hi, ho⟩ := exists_homeomorph_of_toHom_eq h
  exact pushLagrangian_eq_of_homeomorph k hi ho L

/-- The subspaces carried backwards depend on the class alone. -/
theorem pullLagrangian_eq_of_toHom_eq (h : M.shape.toHom = M'.shape.toHom)
    (L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    M.toBordismB.pullLagrangian L = M'.toBordismB.pullLagrangian L := by
  obtain ⟨k, hi, ho⟩ := exists_homeomorph_of_toHom_eq h
  exact pullLagrangian_eq_of_homeomorph k hi ho L

end DefectTQFT.RTDefect

end
