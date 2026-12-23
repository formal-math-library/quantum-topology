/-
Pointed actions on the fine arrows of single cubes extend from two parts of the members.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.InertLifts
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.InertPromotion
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.MemberSlices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.MemberExtension

/-!
# Pointed actions on fine arrows of single cubes and two sets of members

For families of single cubes the square of two forgettings exists, so families of pointed actions
on the fine arrows that use one of two disjoint sets of members extend to those that use both
(compare Lurie, *Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.membersExtend`.
-/

open CategoryTheory SSet Simplicial InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

variable {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V}

/-- **Pointed actions on the fine arrows of single cubes extend from two parts.** -/
theorem membersExtend (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) : MembersExtend q B := by
  intro σ S₁ S₂ _
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  have hp : InnerFibration (cubeFamilies.proj.{1} d) := (isCoCartesianFibration_cubeFamilies d).1
  have : InnerFibration (singleCubesProj.{1} d) := innerFibration_fullSubcomplex_ι_comp
  obtain ⟨Φ, hΦ⟩ := MemberDeformation.exists_memberSquare (σ := σ)
    (FactorizationHomology.singleCubes.{1} d).ι (cubeFamilies.proj.{1} d)
    exists_inert_lift_singleCubes isCoCartesianEdge_proj_of_singleCubes S₁ S₂
  exact MemberExtension.hasExtensions_memberUnion (Φ := Φ) hq hB.1 hB.2 hp hΦ

end FieldTheoryResults.DefectTriple.SliceActions

end
