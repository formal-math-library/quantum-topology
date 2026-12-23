import Canon.FurtherTheory.IntervalModules
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.SingleCubes

/-!
# The colours of single intervals

Under the comparison of little intervals with the associative operad a family of single intervals
goes to a family with one point in each member.

## Main results

* `ChainFactorization.intervalModules_app_family`: the colours of a family of unions of intervals.
* `ChainFactorization.bijective_index_intervalModules`: those of a family of single intervals.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

open FurtherTheory FurtherTheory.LittleIntervals

/-- The colours of a family of unions of intervals. -/
theorem intervalModules_app_family (A : RectFam.{u} 1)
    {v : (cubeFamilies.{u} 1 : SSet.{u}) _⦋0⦌} (hv : FrOp.family v.1 = A.1) :
    intervalModules.app _ v =
      (ComposableArrows.mk₀ (modulesOf A) : (nerve ModuleFamily.{u}) _⦋0⦌) := by
  have hin : RectFam.nerveIso.inv.app (op ⦋0⦌) v =
      (CoherentNerve.ofNerve (RectFam.{u} 1)).app (op ⦋0⦌) (ComposableArrows.mk₀ A) := by
    rw [← show RectFam.nerveIso.hom.app (op ⦋0⦌) ((CoherentNerve.ofNerve (RectFam.{u} 1)).app _
        (ComposableArrows.mk₀ A)) = v from Subtype.ext (FrOp.family_injective hv.symm)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app RectFam.nerveIso.hom_inv_id _) _
  refine (congrArg (CoherentNerve.toNerveApp isConstantOnEdges_intervalModulesFunctor 0) hin).trans
    ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- Each member of the colours of a family of single intervals has one point. -/
theorem bijective_index_intervalModules (v : (singleCubes.{u} 1 : SSet.{u}) _⦋0⦌) :
    Function.Bijective (nerveEquiv (intervalModules.app _ v.1)).index := by
  have hv := (vertex_mem_fullSubcomplex_iff _).1 v.2
  have hr : FrFam.Hom.IsRectilinear (𝟙 (FrOp.family v.1.1)) :=
    (isRectilinear_id_iff _).2 fun i => ⟨1, hv i⟩
  rw [intervalModules_app_family ⟨_, hr⟩ rfl]
  change Function.Bijective
    ((Sigma.fst : (Σ i, Fin (cubeCount ((FrOp.family v.1.1).piece i))) → _) ∘
    finSigmaFinEquiv.symm)
  have h1 (i) : cubeCount ((FrOp.family v.1.1).piece i) = 1 := congrArg cubeCount (hv i)
  refine Function.Bijective.comp
    ⟨fun a b h => ?_, fun i => ⟨⟨i, ⟨0, by rw [h1]; exact one_pos⟩⟩, rfl⟩⟩
    finSigmaFinEquiv.symm.bijective
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain rfl : i = j := h
  exact congrArg (Sigma.mk i) (Fin.ext (by have := h1 i; omega))

end ChainFactorization
