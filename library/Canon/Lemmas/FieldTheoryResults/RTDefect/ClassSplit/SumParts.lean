/-
Lagrangian subspaces on the parts of disjoint unions.
-/
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.ExtendedParts
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartUnion

/-!
# Choices on disjoint unions

Lagrangian subspaces chosen on the parts of two surfaces give ones on the parts of their disjoint
union, with the direct sum as total subspace.

## Main results

* `FieldTheoryResults.RTDefect.isLagrangianB_comap`: transport along an orientation-preserving
  diffeomorphism.
* `FieldTheoryResults.RTDefect.exists_partLagrangians_sum`: the choice on a disjoint union.
-/

open scoped Manifold ContDiff
open BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- Lagrangian subspaces are transported along orientation-preserving diffeomorphisms. -/
theorem isLagrangianB_comap {S S' : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f)
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L) :
    S'.IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) := by
  have hS := isCupPairing_surfaceIntersectionForm S
  have hS' := isCupPairing_surfaceIntersectionForm S'
  have hL' := isLagrangianB_surfaceIntersectionForm hL
  have e := hS.apply_map_map (k := 1) hS' f hf
  refine ⟨_, hS', LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun x =>
    ⟨fun hx y hy => ?_, fun h => ?_⟩⟩
  · rw [← e]
    exact hL'.apply_eq_zero hx hy
  · refine hL'.mem_of_forall_apply_eq_zero hS.isAlt fun z hz => ?_
    obtain ⟨y, rfl⟩ := CGP.surjective_map_of_leftInverse ⟨f, f.continuous⟩
      ⟨f.symm, f.symm.continuous⟩ f.symm_apply_apply z
    rw [e]
    exact h y hz

variable {K : Type*} {S T : ClosedOrientedManifold 2} {cS : LocallyConstant S.carrier K}
  {cT : LocallyConstant T.carrier K} {c : LocallyConstant (S.sum T).carrier K}
  (hl : ∀ x, c (Sum.inl x) = cS x) (hr : ∀ y, c (Sum.inr y) = cT y)

/-- **Choices on a disjoint union.**  There is a choice on the parts of a disjoint union which
on each is the direct sum of the two given ones, and its total is the direct sum of the totals. -/
theorem exists_partLagrangians_sum (a : PartLagrangians S cS) (b : PartLagrangians T cT) :
    ∃ d : PartLagrangians (S.sum T) c, d.total = sumLagrangian a.total b.total ∧
      ∀ r, d.space r = (sumLagrangian (a.space r) (b.space r)).comap (singularCohomologyB.map ℝ ℝ 1
        ⟨fiberSumDiffeomorph (I := 𝓡 2) hl hr r, (fiberSumDiffeomorph hl hr r).continuous⟩) := by
  refine ⟨⟨_, fun r => isLagrangianB_comap _
    (preserves_fiberSumDiffeomorph hl hr r S.orientation T.orientation)
    ((a.isLagrangian r).sum (b.isLagrangian r))⟩, ?_, fun r => rfl⟩
  ext x
  simp only [PartLagrangians.total, splitLagrangian, Submodule.mem_iInf, Submodule.mem_comap,
    sumLagrangian, Submodule.mem_inf, partRestrict, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, forall_and]
  exact Iff.rfl

end FieldTheoryResults.RTDefect

end
