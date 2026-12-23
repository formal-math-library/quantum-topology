import Canon.Bridge.Proofs.HigherBord.Comparison.Model
import Canon.Bridge.Proofs.HigherCat.Spaces

/-!
# The comparison of the `Γ`-objects of bordisms

The restriction of tuples of disjoint bordisms to topological simplices is natural in the
intervals and in the pointed sets, so it is a map from the `Γ`-object of bordisms to the one
induced by the space of bordisms of any dimension over topological simplices.

## Main definitions

* `HigherBord.tupleComparison n d`: the comparison.

## Main results

* `HigherBord.isWeakEquivalence_tupleComparison`: it is a levelwise weak equivalence, given
  smoothings.
-/

open CategoryTheory Opposite HigherCat.Bridge

namespace HigherBord

/-- Restriction to topological simplices, natural in the intervals and in the pointed sets. -/
noncomputable def tupleComparison (n d : ℕ) :
    PBordGamma n d ⟶ ofGammaSpace (Canon.PBordOfDim n d) where
  app m :=
    { app := fun K ↦ tupleRestrict n d m K
      naturality := fun _ _ g ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        StablePBordTuple.toOfDim_reindex (fun i ↦ (g.unop i).toOrderHom) p }
  naturality _ _ f := NatTrans.ext <| funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun p ↦
      StablePBordTuple.toOfDim_gamma f.hom.toFun (fun i ↦ finSuccEquiv _ (f.hom.toFun i.succ))
        (fun β j ↦ by rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply,
          finSuccEquiv_symm_some]) p

/-- The comparison is a weak equivalence at every level, given smoothings. -/
theorem isWeakEquivalence_tupleComparison {n d : ℕ}
    (hs : ∀ (m : ℕ) (k : Fin d → ℕ), HasSmoothing n d m k) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((tupleComparison n d).app m).app K) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_tupleRestrict K (hs m _))

end HigherBord
