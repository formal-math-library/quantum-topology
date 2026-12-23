import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure

/-!
# Sheaves with given singular support

The ind-coherent sheaves with singular support in a set form a full subcategory.  It contains the
zero sheaf, so a sheaf is zero in it exactly if its singular support is empty.

## Main results

* `ComplementaryLemmas.SheavesWithSupport.isZeroVertex_iff`
* `ComplementaryLemmas.SheavesWithSupport.isZeroVertex_of_empty`
-/

universe w' u' v u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry

namespace ComplementaryLemmas.SheavesWithSupport

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} {ss : S.SingularSupport} {X : Cᵒᵖ} (Y : Set (ss.sing X))

/-- The sheaves with support in `Y` form an infinity-category. -/
theorem quasicategory : (ss.indCohWithSupport Y : SSet.{u'}).Quasicategory :=
  have := (S.indCoh X).isStable.1
  InfinityCat.quasicategory_fullSubcomplex (X := (S.indCoh X).carrier) {F | ss.singSupp F ⊆ Y}

variable {Y}

/-- **A sheaf with support in `Y` is zero exactly if its support is empty.** -/
theorem isZeroVertex_iff {F : (ss.indCohWithSupport Y : SSet.{u'}) _⦋0⦌} :
    IsZeroVertex _ F ↔ ss.singSupp F.1 = ∅ := by
  have := (S.indCoh X).isStable.1
  have : ((S.indCoh X).carrier.fullSubcomplex fun F => ss.singSupp F ⊆ Y :
    SSet.{u'}).Quasicategory := quasicategory Y
  refine ((isFullInclusion_fullSubcomplex _).isZeroVertex_app_iff (S.indCoh X).isStable.2.1
    fun v hv => ⟨⟨v, fun f => ?_⟩, rfl⟩).symm.trans (ss.singSupp_eq_empty_iff _).symm
  rw [Subsingleton.elim f (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  exact ((ss.singSupp_eq_empty_iff v).2 hv).trans_subset (Set.empty_subset Y)

/-- The sheaves with empty support are zero. -/
theorem isZeroVertex_of_empty (F : (ss.indCohWithSupport (X := X) ∅ : SSet.{u'}) _⦋0⦌) :
    IsZeroVertex _ F := by
  have := F.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at this
  exact isZeroVertex_iff.2 (Set.subset_empty_iff.1 this)

end ComplementaryLemmas.SheavesWithSupport
