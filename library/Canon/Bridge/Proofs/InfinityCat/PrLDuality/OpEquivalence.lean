import Canon.Bridge.Proofs.InfinityCat.PrLDuality.Quasicategories
import Canon.Lemmas.InfinityCat.PrLDuality.NerveEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.PrLDuality.RightHornLifting
import Canon.Lemmas.InfinityCat.PrLDuality.RightMaps

/-!
# `PrL` and `PrR` are antiequivalent

Both projections of adjoint pairs lift against monomorphisms on mapping objects, so the coherent
nerves of `PrL` and of the opposite of `PrR` have a common trivially fibred cover, on whose edges
the two functors are adjoint.

## Main results

* `InfinityCat.AdjointObj.rlp_rightMap`: the lifting property of the right projection.
* `InfinityCat.exists_prL_op_equivalence_adjoint`: the antiequivalence.

See more: Lurie, *Higher topos theory*, Corollary 5.5.3.4.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace InfinityCat

/-- The projection of adjoint pairs to their right adjoints lifts against all monomorphisms. -/
theorem AdjointObj.rlp_rightMap (X Y : AdjointObj.{w, u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (AdjointObj.rightMap.{w, u} X Y) := by
  have : KanComplex (PresentableObj.mappingSpace.{w, u} X Y : SSet.{u}) :=
    kanComplex_sHom_presentableObj X Y
  have : KanComplex (PresentableObjR.mappingSpace.{w, u} Y X : SSet.{u}) :=
    kanComplex_sHom_presentableObjR Y X
  have := AdjointObj.fibration_rightMap (U := X) (V := Y)
  exact AdjointObj.rlp_monomorphisms_rightMap_of_fibration (AdjointObj.rlp_leftMap X Y)
    (fun _ => exists_adjointFamily_right_eq) fun _ => exists_family_left_of_right_eq

/-- There is an equivalence from the opposite of `PrL` to `PrR` which keeps the underlying
infinity-categories and takes each morphism to a right adjoint of it. -/
theorem exists_prL_op_equivalence_adjoint :
    ∃ (Φ : PrL.{w, u}.op ⟶ PrR.{w, u})
      (h : ∀ x : PrL.{w, u} _⦋0⦌,
        CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x))) =
          CatInfty.obj (PrL.inclusion.app _ x)),
      IsEquivalence Φ ∧
      ∀ (x y : PrL.{w, u} _⦋0⦌) (f : Edge x y),
        Nonempty (Adjunction (CatInfty.functor (f.map PrL.inclusion))
          (eqToHom (h y).symm ≫ CatInfty.functor (((opEdge f).map Φ).map PrR.inclusion) ≫
            eqToHom (h x))) := by
  have := quasicategory_prL.{w, u}
  refine exists_prL_op_equivalence_of_adjointPairs AdjointObj.rlp_leftMap AdjointObj.rlp_rightMap
    fun X Y a => ?_
  obtain ⟨η, -, -, hη⟩ := a.isMate.isCounitFamily.exists_unit a.left_invertible
  exact ⟨(hη _).choose⟩

end InfinityCat
