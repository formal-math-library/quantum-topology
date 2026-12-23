/-
Diagrams of embeddings in the ordinary category of manifolds with a structure on their basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision

/-!
# Diagrams of embeddings

Singular manifolds and their open embeddings form an ordinary category, with a functor to the
`∞`-category in which the embeddings form spaces.  Pulling back the `∞`-category of `B`-manifolds
along this functor gives the ordinary version of `B`-manifolds, and a map to the families of
`B`-manifolds consists of embeddings exactly if it lifts to this pullback.
-/

open CategoryTheory Topology InfinityCat

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A map to the families of `B`-manifolds consists of embeddings exactly if it lifts, and then in
one way, to the families in the ordinary category of open embeddings.  These are the pullback of
the families of `B`-manifolds along the functor from the ordinary category of families of singular
manifolds to the one with spaces of embeddings; for all `B`-manifolds they are
`BManifold.mfldTensorBar B`. -/
theorem isByEmbeddings_iff_existsUnique_lift {K : SSet.{1}} (c : K ⟶ mfldTensor B P) :
    IsByEmbeddings B c ↔
      ∃! s : K ⟶ Limits.pullback (CoherentNerve.ofNerve SnglrFam : _ ⟶ snglrTensorNerve)
          (alongMembers.toBase _ _ _ : mfldTensor B P ⟶ snglrTensorNerve),
        s ≫ Limits.pullback.snd _ _ = c := by
  have key : ∀ t : K ⟶ Limits.pullback (CoherentNerve.ofNerve SnglrFam : _ ⟶ snglrTensorNerve)
      (alongMembers.toBase _ _ _ : mfldTensor B P ⟶ snglrTensorNerve),
      t ≫ Limits.pullback.snd _ _ = c →
        (t ≫ Limits.pullback.fst _ _) ≫ (CoherentNerve.ofNerve SnglrFam : _ ⟶ snglrTensorNerve) =
          c ≫ alongMembers.toBase _ _ _ := fun t ht =>
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) Limits.pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)))
  refine ⟨fun ⟨s, hs⟩ => ⟨Limits.pullback.lift s c hs, Limits.pullback.lift_snd _ _ _,
    fun t ht => Limits.pullback.hom_ext ?_ (ht.trans (Limits.pullback.lift_snd _ _ _).symm)⟩,
    fun ⟨s, hs, _⟩ => ⟨s ≫ Limits.pullback.fst _ _, key s hs⟩⟩
  refine Eq.trans ?_ (Limits.pullback.lift_fst _ _ _).symm
  ext d x
  exact CoherentNerve.ofNerve_app_injective SnglrFam d
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((key t ht).trans hs.symm) d) x)

end BManifold
