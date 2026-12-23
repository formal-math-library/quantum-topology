import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.ModelCaps
import Canon.CobordismProgram.Noncompact.Proofs.Values.Evaluation

/-!
# The components of objects with a good cap in a target

A complete target maps to the target of its model by a levelwise weak equivalence, which keeps
the objects with a cap.  So the components of objects with a good cap are those of the objects
with a cap in the truncation of the target.

## Main results

* `CobordismProgram.Noncompact.mk_mem_capCoreObjects_iff_hasCap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismProgram.Noncompact

/-- The object of the truncation of an object is natural. -/
theorem objMap_toTruncObj {X Y : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ Y) (x : X.Obj) :
    objMap ((truncation 1 1).map φ) (toTruncObj X x) =
      toTruncObj Y ((φ.app (op (zeroIndex 2))).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op) (op ⦋0⦌)) x

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The components of objects with a good cap are those of the objects with a cap**, for
targets whose objects have duals. -/
theorem mk_mem_capCoreObjects_iff_hasCap (hC : IsSymmetricMonoidalComplete C)
    (hT' : HasDuals (C ⋙ truncation 1 1)) (x : (C.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ capCoreObjects hC ↔
      HasCap hC (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let F : C ⟶ modelTarget C :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hF : ∀ m k, IsWeakEquivalence ((F.app m).app k) := fun m k ↦
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))
  let φ := (Local.evalModel C (objectIndex 2)).hom ≫
    Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (objectIndex 2)
  let y : ((modelTarget C).obj (1 : ℕ)).Obj := ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) x
  let x' := (Local.evalModel C (objectIndex 2)).inv.app (op ⦋0⦌) y
  have hx' : (Local.evalModel C (objectIndex 2)).hom.app (op ⦋0⦌) x' = y :=
    Iso.inv_hom_id_app_apply _ _ _
  have hx : φ.app (op ⦋0⦌) x' = x :=
    (congrArg (fun t ↦ (Canon.InjectiveReplacement.counit (Functor.uncurry.obj C)
      (objectIndex 2)).app (op ⦋0⦌) t) hx').trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Canon.InjectiveReplacement.unit_counit (Functor.uncurry.obj C) (objectIndex 2))
        (op ⦋0⦌)) x)
  have hinj : Function.Injective (SSet.mapπ₀ φ) :=
    ((Canon.IsWeakEquivalence.of_isIso (Local.evalModel C (objectIndex 2)).hom).comp
      (DimensionOne.isWeakEquivalence_counit _ _)).bijective_mapπ₀.1
  have hmem : SSet.π₀.mk x ∈ capCoreObjects hC ↔ SSet.π₀.mk x' ∈ capObjects hC := by
    conv_lhs => rw [← hx, ← SSet.mapπ₀_mk]
    exact hinj.mem_set_image
  rw [hmem, mk_mem_capObjects_iff_hasCap hC hT', hx']
  refine Iff.trans (Eq.to_iff ?_) (hasCap_map_iff hC hM F hF _)
  exact congrArg (HasCap hM) (congrArg hoCat.mk (objMap_toTruncObj (F.app (1 : ℕ)) x).symm)

end CobordismProgram.Noncompact
