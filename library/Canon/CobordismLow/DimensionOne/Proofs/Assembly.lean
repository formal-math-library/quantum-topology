import Canon.CobordismLow.DimensionOne.Proofs.Core
import Canon.CobordismLow.DimensionOne.Proofs.Evaluation
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Base
import Canon.CobordismLow.DimensionOne.Proofs.Point

/-!
# Assembling the evaluation equivalence

Given that dropping the compact pieces is local, a levelwise model of the open bordisms, and a map
of the diagram of a pairing to the model that restricts coherent transformations to the good
pairings and takes the positive point to the point, evaluation at the point is a weak equivalence
onto the dualizable part.

## Main results

* `CobordismLow.DimensionOne.exists_equivalence_dualizableCore`: the assembled statement.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow.DimensionOne

open Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- Field theories are coherent transformations out of the open bordisms. -/
theorem exists_coreToOpenBord (hC : IsSymmetricMonoidalComplete C)
    (hopen : IsLocal openBordι) :
    ∃ E : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶
        coherentNat openBord (Functor.uncurry.obj C),
      IsWeakEquivalence E ∧ HomotopyClass.mk (PBordFrGamma.evalPoint 1 C) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0)
          openPoint) := by
  have hto := Bridge.isWeakEquivalence_precomp (α := toContBord) (G := Functor.uncurry.obj C)
    isWeakEquivalence_toContBord_app (isTarget_of_isSymmetricMonoidalComplete hC).kan
  have := Bridge.kanComplex_coherentNat (Functor.uncurry.obj (PBordFrGamma 1 1))
    (isTarget_of_isSymmetricMonoidalComplete hC).kan
  have := Bridge.kanComplex_coherentNat contBord (isTarget_of_isSymmetricMonoidalComplete hC).kan
  obtain ⟨r, hr, hr'⟩ := hto.exists_homotopyInverse
  have hrw : IsWeakEquivalence r := isWeakEquivalence_of_homotopyInverse r _ hr' hr
  refine ⟨coreToContBord C ≫ r ≫ coherentNat.precomp openBordι _,
    ((isWeakEquivalence_coreToContBord C hC).comp
      (hrw.comp (hopen C (isTarget_of_isSymmetricMonoidalComplete hC)))), ?_⟩
  have h₁ : coherentNat.precomp openBordι (Functor.uncurry.obj C) ≫
      coherentNat.evalAt (Index.mk 1 0) openPoint =
        coherentNat.evalAt (Index.mk 1 0) ((toContBord.app (Index.mk 1 0)).app (op ⦋0⦌)
          (PBordFrGamma.point 1)) := by
    rw [coherentNat.precomp_evalAt, toContBord_app_point]
  rw [evalPoint_eq, Category.assoc, Category.assoc, h₁,
    ← coherentNat.precomp_evalAt toContBord]
  refine HomotopyClass.mk_comp_congr_right _ ?_
  rw [← Category.assoc]
  exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
    (HomotopyClass.mk_comp_congr_left hr'.symm _)

/-- **Assembly.** Evaluation at the point is a weak equivalence onto the dualizable part, given
that openness is local, a levelwise model of the open bordisms and its comparison with the
pairings. -/
theorem exists_equivalence_dualizableCore (hC : IsSymmetricMonoidalComplete C)
    (hopen : IsLocal openBordι) {L : Diagram} (χ : openBord ⟶ L)
    (hχ : ∀ d, IsWeakEquivalence (χ.app d)) (b : dualBase ⟶ L)
    (hpoint : SSet.π₀.mk ((b.app (Index.mk 1 0)).app (op ⦋0⦌) dualBase.positive) =
      SSet.π₀.mk ((χ.app (Index.mk 1 0)).app (op ⦋0⦌) openPoint))
    (good : (coherentNat dualBase (Functor.uncurry.obj C)).Subcomplex)
    (r : coherentNat L (Functor.uncurry.obj C) ⟶ (good : SSet.{0}))
    (hr : r ≫ good.ι = coherentNat.precomp b _) (hrw : IsWeakEquivalence r)
    (ev : (good : SSet.{0}) ⟶ (dualizableCore hC : SSet.{0}))
    (hev : ev ≫ (dualizableCore hC).ι =
      good.ι ≫ coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0) dualBase.positive)
    (hevw : IsWeakEquivalence ev) :
    (∀ Z : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj,
        IsDualizable hC.1 ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (dualizableCore hC : SSet.{0}),
        φ ≫ (dualizableCore hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToOpenBord hC hopen
  have hK := (isTarget_of_isSymmetricMonoidalComplete hC).kan
  have hpre := Bridge.isWeakEquivalence_precomp (α := χ) (G := Functor.uncurry.obj C) hχ hK
  have := Bridge.kanComplex_coherentNat openBord hK
  have := Bridge.kanComplex_coherentNat L hK
  obtain ⟨q, hq, hq'⟩ := hpre.exists_homotopyInverse
  have hqw : IsWeakEquivalence q := isWeakEquivalence_of_homotopyInverse q _ hq' hq
  have h : HomotopyClass.mk (PBordFrGamma.evalPoint 1 C) =
      HomotopyClass.mk ((E ≫ q ≫ r ≫ ev) ≫ (dualizableCore hC).ι) := by
    have hb : (r ≫ ev) ≫ (dualizableCore hC).ι =
        coherentNat.evalAt (G := Functor.uncurry.obj C) (Index.mk 1 0)
          ((b.app (Index.mk 1 0)).app (op ⦋0⦌) dualBase.positive) :=
      (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hev).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hr).trans (coherentNat.precomp_evalAt b _ _))))
    refine hEeval.trans (Eq.trans ?_ (congrArg HomotopyClass.mk
      ((congrArg (fun t => E ≫ q ≫ t) hb).symm.trans (by simp only [Category.assoc]))))
    refine HomotopyClass.mk_comp_congr_right _ ?_
    refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right q
      (evalAt_eq_of_π₀_mk_eq _ hpoint).symm)
    rw [← coherentNat.precomp_evalAt χ, ← Category.assoc]
    exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
      (HomotopyClass.mk_comp_congr_left hq'.symm _)
  obtain ⟨φ, hφ, hφ'⟩ := exists_lift_dualizableCore hC _ _ h
  refine ⟨fun Z => ?_, φ, hφ, (hE.comp (hqw.comp (hrw.comp hevw))).of_homotopyClass_eq hφ'.symm⟩
  rw [← hφ]
  exact isDualizable_app hC φ Z

end CobordismLow.DimensionOne
