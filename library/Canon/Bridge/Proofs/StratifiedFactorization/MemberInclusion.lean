/-
The member of a one-member family as a right fibration.
-/
import Canon.Bridge.Proofs.StratifiedFactorization.MemberRightFibration
import Canon.Lemmas.StratifiedFactorization.UnderlyingMember

/-!
# The one member is a right fibration

A simplex over `⟨1⟩` is determined by its member, and every simplex of singular manifolds is the
member of one.  So taking the member is an isomorphism to the singular manifolds, and in particular
a right fibration.

## Main results

* `Topology.fibreMember_injective`, `Topology.fibreMember_isRightFibration`
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace Topology

/-- A simplex over `⟨1⟩` is determined by its member. -/
theorem fibreMember_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((fibreMark ≫ snglrMarkedNerve.member).app d) := fun x y h => by
  refine Subtype.ext ((singleApp_member_markAt _ (isOverPt_of_mem x.2)).symm.trans
    ((congrArg singleApp h).trans (singleApp_member_markAt _ (isOverPt_of_mem y.2))))

/-- A simplex of singular manifolds is the member of a simplex over `⟨1⟩`. -/
theorem exists_fibreMember_eq {d : SimplexCategoryᵒᵖ} (τ : snglrNerve.obj d) :
    ∃ y, (fibreMark ≫ snglrMarkedNerve.member).app d y = τ :=
  ⟨⟨singleApp τ, mem_of_isOverPt (isOverPt_singleApp τ)⟩,
    member_markAt_singleApp τ (isOverPt_singleApp τ)⟩

/-- Taking the member is a right fibration from the families over `⟨1⟩` to singular manifolds. -/
theorem fibreMember_isRightFibration :
    SSet.IsRightFibration_o (fibreMark ≫ snglrMarkedNerve.member) := by
  have : ∀ d, IsIso ((fibreMark ≫ snglrMarkedNerve.member).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨fibreMember_injective d, exists_fibreMember_eq⟩
  have : IsIso (fibreMark ≫ snglrMarkedNerve.member) := NatIso.isIso_of_isIso_app _
  exact fun n i _ => inferInstance

end Topology

end
