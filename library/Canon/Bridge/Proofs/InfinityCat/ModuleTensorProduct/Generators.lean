import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.Generation
import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation

/-!
# A left adjoint of modules gives generators

Let a functor of presentable modules have a right adjoint over both bases that is conservative and
preserves small colimits.  Its values generate the underlying objects of the target under pushouts
and sequential colimits.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14.

## Main results

* `InfinityCat.generatesUnderColimits_range_fibreMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {A B : SSet.QCat.{u}} {sA : A.obj ⟶ NMarked.{u} Unit}
  {rA : A.obj ⟶ V} {sB : B.obj ⟶ NMarked.{u} Unit} {rB : B.obj ⟶ V}

/-- The images of the underlying objects under a left adjoint of a conservative colimit-preserving
linear functor generate the underlying objects of the target. -/
theorem generatesUnderColimits_range_fibreMap (hA : IsPresentableCommutativeModule.{w} q sA rA)
    (hB : IsPresentableCommutativeModule.{w} q sB rB) {F : A ⟶ B} {U : B ⟶ A}
    {adj : Adjunction F U} (hadj : adj.IsOver (lift sA rA) (lift sB rB)) (hFs : F.hom ≫ sB = sA)
    (hUs : U.hom ≫ sA = sB)
    (hU : SSet.PreservesSmallColimits.{w} (fibreMap U.hom hUs (NMarked.pt 0)))
    (hUc : IsConservative (fibreMap U.hom hUs (NMarked.pt 0))) :
    GeneratesUnderColimits (fun K => K = (Λ[2, 0] : SSet.{u}) ∨ K = natNerve.{u})
      (Set.range ((fibreMap F.hom hFs (NMarked.pt 0)).app (op ⦋0⦌))) := by
  have := hA.1.isCoCartesianFibration.1
  have := hB.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sA (NMarked.pt.{u} (ι := Unit) 0)
  have hs : adj.IsOver sA sB := by simpa only [lift_fst] using hadj.comp_base (fst _ _)
  have hsmall := fun {K : SSet.{u}} => small_of_mem_pushoutOrNatNerve.{w, u} (K := K)
  exact generatesUnderColimits_of_universalArrows hUc _
    (hs.exists_isUniversalArrow_fibreMap (NMarked.pt 0))
    (hB.hasColimitsOfShape_fibre (hsmall (.inl rfl)))
    (hB.hasColimitsOfShape_fibre (hsmall (.inr rfl)))
    (hA.hasColimitsOfShape_fibre (hsmall (.inr rfl)))
    ((preservesSmallColimits_iff _).1 hU _ (hsmall (.inr rfl)))

end InfinityCat
