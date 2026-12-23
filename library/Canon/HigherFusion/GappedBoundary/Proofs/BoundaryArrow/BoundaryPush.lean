import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.DualPart.Proofs.Reduction
import Canon.CobordismProgram.FreeBoundary.Proofs
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.HigherCat.LaxArrow
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.TargetValue
import Canon.Lemmas.CobordismGeneral.TheoriesKan

/-!
# Boundary theories pushed forward from a part with duals

A 1-morphism out of the unit in a symmetric monoidal 3-category with duals that maps to a target
gives a boundary theory in the target for every framed theory there whose value at the point is
equivalent to the image of the target of the 1-morphism.

## Main results

* `HigherFusion.evalAt_postcompObj`: values of pushed-forward functors.
* `HigherFusion.exists_isFramedBoundaryTheory_map`
* `HigherFusion.exists_framedTheory_boundaryTheory_map`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace MonoidalCategory

noncomputable section

namespace HigherFusion

/-- The value of a pushed-forward functor at a cell is the image of the value. -/
theorem evalAt_postcompObj {n : ℕ} {F B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : B ⟶ B')
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : ((F.obj (1 : ℕ)).obj K) _⦋0⦌)
    (Z : (symmMonoidalFun F B).Obj) :
    (symmMonoidalFun.evalAt B' K p).app (op ⦋0⦌) (symmMonoidalFun.postcompObj ι Z) =
      ((ι.app (1 : ℕ)).app K).app (op ⦋0⦌) ((symmMonoidalFun.evalAt B K p).app (op ⦋0⦌) Z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.postcomp_evalAt (Functor.uncurry.map ι)
      (((1 : ℕ), K) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) _) (op ⦋0⦌)) Z

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The image of a 1-morphism of a part with duals, up to paths, is the value at the half-interval
of a pushed-forward functor on the bordisms with free boundary, whose value at the point is the
image of the target. -/
theorem exists_freeBoundaryTheory_map (ι : D ⟶ A) (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDuals D) (a : (unitSourceArrows (n := 2) D) _⦋0⦌) :
    ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) A).Obj,
      SSet.π₀.mk ((symmMonoidalFun.evalAt A (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb) =
          SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
            ((unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌) a)) ∧
        SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
            (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3) A) Zb)) =
          SSet.π₀.mk (objMap (ι.app (1 : ℕ)) (unitSourceArrowsTarget D a)) := by
  obtain ⟨c, hc⟩ :=
    (cobordism_hypothesis_free_boundary_proved 2 D hD hd).2.1.bijective_mapπ₀.2 (SSet.π₀.mk a)
  induction c with | _ ZD
  refine ⟨symmMonoidalFun.postcompObj ι ZD, ?_, ?_⟩
  · have hev : (symmMonoidalFun.evalAt D (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) ZD =
        (unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌)
          ((evalHalfInterval 2 D).app (op ⦋0⦌) ZD) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst D (halfInterval 2)
        (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2)) (op ⦋0⦌)) ZD).symm
    have h : SSet.π₀.mk ((symmMonoidalFun.evalAt D (op (arrowIndex 2)) (halfInterval 2)).app
        (op ⦋0⦌) ZD) = SSet.π₀.mk ((unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌) a) :=
      (congrArg SSet.π₀.mk hev).trans ((SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ (unitSourceArrows.arrow (n := 2) D)) hc).trans
          (SSet.mapπ₀_mk _ _)))
    exact (congrArg SSet.π₀.mk (evalAt_postcompObj ι _ _ ZD)).trans
      ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _)))
  · have e : (PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
          (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3) A)
            (symmMonoidalFun.postcompObj ι ZD)) =
        objMap (ι.app (1 : ℕ)) ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌)
          (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3) D) ZD)) :=
      (evalObj_precomp (PBordFrBdryGamma.inclusion 2 3) (PBordFrGamma.point 3) _).trans
        ((evalAt_postcompObj ι _ _ ZD).trans (congrArg (objMap (ι.app (1 : ℕ)))
          (evalObj_precomp (PBordFrBdryGamma.inclusion 2 3) (PBordFrGamma.point 3) ZD).symm))
    refine (congrArg SSet.π₀.mk e).trans ?_
    refine (SSet.mapπ₀_mk ((ι.app (1 : ℕ)).app (op (zeroIndex 3))) _).symm.trans
      ((congrArg _ ((π₀_evalPoint_precomp_inclusion ZD).trans ?_)).trans (SSet.mapπ₀_mk _ _))
    exact congrArg (SSet.mapπ₀ (unitSourceArrows.arrow (n := 2) D ≫
      (D.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op)) hc

/-- **Boundary theories in a target.**  For a map into a symmetric monoidal complete target from
one with duals, a 1-morphism out of the unit of the source gives a boundary theory for every
framed theory in the target with value at the point the image of its target; the value at the
half-interval is the image of the 1-morphism. -/
theorem exists_isFramedBoundaryTheory_map (hA : IsSymmetricMonoidalComplete A) (ι : D ⟶ A)
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (a : (unitSourceArrows (n := 2) D) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj)
    (hZ : IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
      (objMap (ι.app (1 : ℕ)) (unitSourceArrowsTarget D a))) :
    ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) A).Obj,
      IsFramedBoundaryTheory Zb Z ∧
        SSet.π₀.mk ((symmMonoidalFun.evalAt A (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌)
          Zb) = SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
            ((unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌) a)) := by
  obtain ⟨Zb, hb, hp⟩ := exists_freeBoundaryTheory_map ι hD hd a
  refine ⟨Zb, ?_, hb⟩
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma 3 3) hA
  refine isEquivalentObj_of_nonempty_edge _ (nonempty_edge_of_π₀_mk_eq
    (K := (symmMonoidalFun (PBordFrGamma 3 3) A).core)
    (FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hA _ _
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 ?_)))
  exact hp.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 hZ).symm

/-- There is a framed theory with that value, with such a boundary theory. -/
theorem exists_framedTheory_boundaryTheory_map (hA : IsSymmetricMonoidalComplete A) (ι : D ⟶ A)
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (a : (unitSourceArrows (n := 2) D) _⦋0⦌) :
    ∃ (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj)
      (Zb : (symmMonoidalFun (freeBoundaryBord 2) A).Obj),
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
          (objMap (ι.app (1 : ℕ)) (unitSourceArrowsTarget D a)) ∧
        IsFramedBoundaryTheory Zb Z ∧
          SSet.π₀.mk ((symmMonoidalFun.evalAt A (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌)
            Zb) = SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
              ((unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌) a)) := by
  obtain ⟨Zb, hb, hp⟩ := exists_freeBoundaryTheory_map ι hD hd a
  exact ⟨_, Zb, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 hp,
    isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩, hb⟩

end HigherFusion
