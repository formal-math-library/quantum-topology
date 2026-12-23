import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.FusArrow
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# The regular module in a model of `Fus`

## Main results

* `HigherFusion.exists_regularArrow_model`: the regular module is a 1-morphism from the unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram
open CobordismLow.DualLink TensorCat FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The regular module of a fusion category is, in a model of `Fus`, a 1-morphism from the
unit to an object labelled by the category, unique up to paths. -/
theorem exists_regularArrow_model (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) :
    ∃ (e : (E.model.obj (0 : ℕ)).Obj)
      (a : ((E.model.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌),
      SSet.π₀.mk ((sourceMap (E.model.obj (1 : ℕ))).app (op ⦋0⦌) a) =
          SSet.π₀.mk (gammaBase E.model e (1 : ℕ)) ∧
        SSet.π₀.mk ((((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (arrowIndex 2))).app
          (op ⦋0⦌) a) = SSet.π₀.mk (labelPoint E.pres (regularFromVect Φ)) ∧
        ∀ y : (E.model.obj (1 : ℕ)).Obj,
          IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)
              (E.pres.obj Φ) →
            SSet.π₀.mk y = SSet.π₀.mk
              (((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a) := by
  let P := E.pres
  let τ := E.toFus ≫ fusGamma.ι P
  have hinj : ∀ {x x' : (E.model.obj (1 : ℕ)).Obj},
      SSet.π₀.mk (objMap (τ.app (1 : ℕ)) x) = SSet.π₀.mk (objMap (τ.app (1 : ℕ)) x') →
        SSet.π₀.mk x = SSet.π₀.mk x' := fun h =>
    (E.toFus_weakEquivalence (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1
      (π₀_mk_fusGamma_obj_eq P h)
  have hs : IsSemisimple (regularFromVect Φ).carrier := by
    have := hΦ.1.toIsSemisimple
    exact (isSemisimple_regular Φ).1
  have hmem := labelPoint_mem_fusGamma P isFusionCat_vectCat hΦ (regularFromVect Φ) hs
  obtain ⟨c, hc⟩ := (E.toFus_weakEquivalence (1 : ℕ) (op (arrowIndex 2))).bijective_mapπ₀.2
    (SSet.π₀.mk ⟨labelPoint P (regularFromVect Φ), hmem⟩)
  induction c with | _ a
  have ha : SSet.π₀.mk (((τ.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) a) =
      SSet.π₀.mk (labelPoint P (regularFromVect Φ)) :=
    congrArg (SSet.mapπ₀ (((fusGamma.ι P).app (1 : ℕ)).app (op (arrowIndex 2)))) hc
  have hend : ∀ ψ : zeroIndex 3 ⟶ arrowIndex 2,
      SSet.π₀.mk (objMap (τ.app (1 : ℕ))
          (((E.model.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) a)) =
        SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
          (labelPoint P (regularFromVect Φ))) := fun ψ =>
    (congrArg SSet.π₀.mk (hom_app_map_apply (ι := τ) ψ.op a)).trans
      (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map ψ.op)) ha)
  obtain ⟨w⟩ := nonempty_fusGamma_obj_zero P
  obtain ⟨c₀, -⟩ := (E.toFus_weakEquivalence (0 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk w)
  induction c₀ with | _ e
  refine ⟨e, a, hinj ((hend (sourceHom 2)).trans
    ((π₀_mk_sourceMap_labelPoint P _).trans ?_)), ha, fun y hy => hinj ?_⟩
  · obtain ⟨-, e', he'⟩ := P.obj_vect
    refine ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he').symm.trans ?_
    have := subsingleton_π₀_gammaZero P.monoidal (op (zeroIndex 3))
    refine (congrArg (SSet.mapπ₀ ((E.tc.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (Subsingleton.elim (SSet.π₀.mk e') (SSet.π₀.mk (objMap (τ.app (0 : ℕ)) e)))).trans ?_
    exact congrArg SSet.π₀.mk (congrArg (fun t => objMap t e)
      (τ.naturality (SegalGamma.unitHom (1 : ℕ)))).symm
  · exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 hy).trans
      ((hend (HalfInterval.targetHom 2)).trans (π₀_mk_targetMap_labelPoint P _)).symm

end HigherFusion
