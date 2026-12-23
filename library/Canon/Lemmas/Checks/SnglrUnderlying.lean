/-
The one-member families of singular manifolds are the singular manifolds.
-/
import Canon.Lemmas.StratifiedFactorization.UnderlyingMember
import Canon.Lemmas.Topology.Conical.FamilyLift
import Canon.Lemmas.Topology.Conical.FamilySegal
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# The fibre of the families of singular manifolds over `⟨1⟩`

The families of singular manifolds under disjoint union have an underlying ∞-category, their fibre
over `⟨1⟩`.  Taking the one member identifies it with the coherent nerve of singular manifolds and
embeddings.

## Main results

* `Checks.SnglrUnderlying.theMember`, `Checks.SnglrUnderlying.theMember_bijective`,
  `Checks.SnglrUnderlying.isIso_theMember`.
* `Checks.SnglrUnderlying.isSymmetricMonoidal_snglrTensorNerve`: the families are the symmetric
  monoidal ∞-category of singular manifolds under disjoint union.
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace Checks.SnglrUnderlying

/-- The one member of a simplex of families over `⟨1⟩`. -/
def theMember : (fibre snglrTensorNerve.proj (NFin.pt 1) : SSet.{1}) ⟶ snglrNerve where
  app d := TypeCat.ofHom fun x => snglrMarkedNerve.member.app d (markAt (isOverPt_of_mem x.2) 0)
  naturality _ l η := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (snglrMarkedNerve.member.app l) (map_markAt η (isOverPt_of_mem x.2) _ 0).symm).trans
      (NatTrans.naturality_apply snglrMarkedNerve.member η _)

/-- Families over `⟨1⟩` and singular manifolds have the same simplices. -/
theorem theMember_bijective (d : SimplexCategoryᵒᵖ) : Function.Bijective (theMember.app d) :=
  ⟨fun x y h => Subtype.ext <|
    (singleApp_member_markAt x.1 (isOverPt_of_mem x.2)).symm.trans <|
      (congrArg singleApp h).trans (singleApp_member_markAt y.1 (isOverPt_of_mem y.2)),
    fun τ => ⟨⟨singleApp τ, mem_of_isOverPt (isOverPt_singleApp τ)⟩, member_markAt_singleApp τ _⟩⟩

/-- **The underlying ∞-category of the families is that of singular manifolds.** -/
theorem isIso_theMember : IsIso theMember :=
  have (d : SimplexCategoryᵒᵖ) : IsIso (theMember.app d) :=
    (isIso_iff_bijective _).2 (theMember_bijective d)
  NatIso.isIso_of_isIso_app _

/-- **Singular manifolds under disjoint union.** The families of singular manifolds are a symmetric
monoidal ∞-category. Taking the one member identifies its underlying ∞-category with that of
singular manifolds and embeddings, and its products are disjoint unions: for every map of pointed
index sets the inclusions of the members in the disjoint unions over the indices are coCartesian. -/
theorem isSymmetricMonoidal_snglrTensorNerve :
    IsSymmetricMonoidal snglrTensorNerve.proj ∧
      (∃ m : (fibre snglrTensorNerve.proj (NFin.pt 1) : SSet.{1}) ≅ snglrNerve,
        m.hom = theMember) ∧
      ∀ (X : SnglrFam) {l : ℕ} (α : Fin X.card → Option (Fin l)),
        IsCoCartesianEdge snglrTensorNerve.proj
          ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (pushHom X α))) := by
  have hc : HasCopairs := fun _ _ _ _ hf hd =>
    ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_copair hf hd
  have := isIso_theMember
  exact ⟨isSymmetricMonoidal_proj hc, ⟨asIso theMember, rfl⟩, fun X l α =>
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor isConstantOnEdges_indexFunctor _
      (fun _ _ => rfl) _ (isStrictlyCoCartesian_pushHom X α hc)⟩

end Checks.SnglrUnderlying

end
