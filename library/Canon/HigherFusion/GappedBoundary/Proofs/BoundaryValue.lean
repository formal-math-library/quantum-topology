import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismProgram.Retract.Proofs.Formal.Retract
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.EssentiallyConstant
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.TargetValue
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.FusArrow
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Theory
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.ArrowCells

/-!
# The boundary value in the fully dualizable part

A boundary theory restricts to a theory of the bordisms with a domain wall, with the same value at
the half-interval as at the crossing.  Sheets generate a part with duals that holds this value, so
the fully dualizable part holds it: it is a 1-morphism of the part out of the unit into the value of
the bulk theory at the point.

## Main results

* `HigherFusion.exists_isPartBoundaryValue`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A restricted functor has at a cell the value at its image. -/
theorem evalAt_precomp {n : ℕ} {A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : A ⟶ A')
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌)
    (Z : (symmMonoidalFun A' B).Obj) :
    (symmMonoidalFun.evalAt B K p).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι B) Z) =
      (symmMonoidalFun.evalAt B K (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.precomp_evalAt
      (G := Functor.uncurry.obj B)
      (Functor.uncurry.map ι ▷ (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) _ _) (op ⦋0⦌)) Z

/-- The half-interval has its value in the fully dualizable part. -/
theorem exists_app_eq_evalAt_halfInterval (E : FusEmbedding C)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    ∃ u : ((E.part.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌,
      ((E.partι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) u =
        (symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb := by
  obtain ⟨D, ι, -, hD, hd, t, ht⟩ := Sheets.exists_part_crossing E.isPart.1
    (objMap (symmMonoidalFun.precomp (PBordFrWallGamma.plusPart 2 3) C) Zb)
  obtain ⟨κ, rfl⟩ := exists_comp_eq_of_isFullyDualizablePart E.isPart
    ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2 ⟨hD, hd⟩) ι
  refine ⟨((κ.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) t, ?_⟩
  refine ht.trans ((evalAt_precomp (PBordFrWallGamma.plusPart 2 3) _ _ Zb).trans ?_)
  exact congrArg (fun p => (symmMonoidalFun.evalAt C (op (arrowIndex 2)) p).app (op ⦋0⦌) Zb)
    (Retract.plusPart_crossing 2)

/-- In a symmetric monoidal n-fold Segal space the value at `⟨0⟩` has one component. -/
theorem π₀_mk_obj_zero_eq {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hA : IsSymmetricMonoidal A) (e e' : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (X := (A.obj (0 : ℕ)).core) e = SSet.π₀.mk e' := by
  refine (hA.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex n))).bijective_mapπ₀.1 ?_
  rfl

/-- Equivalent framed theories have values at the point in one component. -/
theorem π₀_evalPoint_eq_of_isEquivalentObj (hC : IsSymmetricMonoidalComplete C)
    {Z Z' : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) Z Z') :
    SSet.π₀.mk ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z') := by
  let X := symmMonoidalFun (PBordFrGamma 3 3) C
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K =>
    Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop
  have : SSet.KanComplex X.core := kX _
  have hX : IsCompleteNFoldSegal X :=
    (isCompleteNFoldSegal_iff_of_levelwise (NUpleSimplicialSpace.constCoreMap X) (fun _ => ‹_›) kX
      fun K => ((cobordism_hypothesis_framed_proved 3 C hC).1 (by decide)).1 K.unop).1
      (isCompleteNFoldSegal_const_of_kanComplex 3 X.core)
  exact congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 C))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX Z Z').1 h)

/-- **The value of a boundary theory at the point is in the part.**  It is there a 1-morphism from
a unit to a lift of the value of the bulk theory. -/
theorem exists_isPartBoundaryValue (E : FusEmbedding C)
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj}
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (hZb : IsFramedBoundaryTheory Zb F) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      E.IsPartBoundaryValue Zb f ∧ IsUnitObj E.part a ∧
        E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) := by
  have hC := E.isPart.1
  have hP : IsSymmetricMonoidalComplete E.part :=
    ((isFullyDualizableCategory_iff_complete_and_hasDuals E.part (by decide)).1
      E.isPart.2.1.2).1
  obtain ⟨u, hu⟩ := exists_app_eq_evalAt_halfInterval E Zb
  obtain ⟨f, hf⟩ := exists_homSpaceArrow_eq_of_ends (E.part.obj (1 : ℕ)) u (sourceHom 2)
    (HalfInterval.targetHom 2) rfl rfl
  let v := (symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb
  let w := (evalHalfInterval 2 C).app (op ⦋0⦌) Zb
  have hw : (unitSourceArrows.arrow (n := 2) C).app (op ⦋0⦌) w = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst C (halfInterval 2)
      (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2)) (op ⦋0⦌)) Zb
  have hend : ∀ e : zeroIndex 3 ⟶ arrowIndex 2,
      objMap (E.partι.app (1 : ℕ)) (((E.part.obj (1 : ℕ)).map e.op).app (op ⦋0⦌) u) =
        ((C.obj (1 : ℕ)).map e.op).app (op ⦋0⦌) v := fun e =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((E.partι.app (1 : ℕ)).naturality e.op)
      (op ⦋0⦌)) u).trans (congrArg (((C.obj (1 : ℕ)).map e.op).app (op ⦋0⦌)) hu)
  refine ⟨_, _, f, ?_, ⟨hP.1, ?_⟩, ?_⟩
  · unfold FusEmbedding.IsPartBoundaryValue IsBoundaryValueAlong IsBoundaryValue
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows (hC.2 _)) _ _).2 (congrArg SSet.π₀.mk ?_)
    refine Eq.trans ?_ (congrArg (fun φ => objMap φ f)
      (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) _ _)).symm
    exact hu.symm.trans (congrArg
      (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))) hf).symm
  · obtain ⟨c, -⟩ := (hP.1.isWeakEquivalence_toUnit_obj_zero
      (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit)
    obtain ⟨e, rfl⟩ := c.mk_surjective
    refine ⟨e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hP.2 _) _ _).2 ?_⟩
    have := (hC.2 (1 : ℕ)).2.1 (zeroIndex 3)
    apply CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) (op (zeroIndex 3)))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (hend (sourceHom 2))).symm
    have h₁ := π₀_mk_app_fst_eq (sourceMap (C.obj (1 : ℕ))) _ w
    have h₂ := π₀_mk_app_fst_eq (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)
      ((CategoryTheory.ConcreteCategory.hom ((hoPullback.snd _ _).app (op ⦋0⦌))) w)
    refine Eq.trans ?_ ((h₂.trans h₁.symm).trans
      (congrArg (fun x => SSet.π₀.mk ((sourceMap (C.obj (1 : ℕ))).app (op ⦋0⦌) x)) hw))
    refine Eq.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (E.partι.naturality (SegalGamma.unitHom (1 : ℕ)))
        (op (zeroIndex 3))) (op ⦋0⦌)) e)) ?_
    exact congrArg (SSet.mapπ₀ (unitMap C)) (π₀_mk_obj_zero_eq hC.1 _ _)
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_
    refine Eq.trans (congrArg SSet.π₀.mk ((hend (HalfInterval.targetHom 2)).trans
      (congrArg _ hw.symm))) ?_
    exact (π₀_evalPoint_precomp_inclusion Zb).symm.trans (π₀_evalPoint_eq_of_isEquivalentObj hC hZb)

end HigherFusion
