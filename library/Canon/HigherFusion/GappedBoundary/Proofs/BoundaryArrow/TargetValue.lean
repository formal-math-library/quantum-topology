import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.FrameTurn

/-!
# The target of the value at the half-interval

For a theory with free boundary, the value at the point of the framed theory it restricts to is,
on components, the target of its value at the half-interval.

## Main definitions

* `HigherFusion.unitSourceArrowsTarget`: the target of a 1-morphism out of the unit.

## Main results

* `HigherFusion.π₀_evalPoint_precomp_inclusion`
* `HigherFusion.isEquivalentObj_arrows_of_π₀_mk_eq`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace MonoidalCategory

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The target of a 1-morphism with source identified with the unit. -/
def unitSourceArrowsTarget (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (a : (unitSourceArrows (n := 2) C) _⦋0⦌) : (C.obj (1 : ℕ)).Obj :=
  ((C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌)
    ((unitSourceArrows.arrow (n := 2) C).app (op ⦋0⦌) a)

/-- The value of a coherent map at the image of a vertex is in the component of the image of
its value. -/
theorem π₀_evalAt_map {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}} {d d' : D} (α : d ⟶ d')
    (x : F.obj d _⦋0⦌) (φ : (coherentNat F G) _⦋0⦌) :
    SSet.π₀.mk ((G.map α).app (op ⦋0⦌) ((coherentNat.evalAt (G := G) d x).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk ((coherentNat.evalAt (G := G) d' ((F.map α).app (op ⦋0⦌) x)).app
        (op ⦋0⦌) φ) := by
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.const φ ≫ evalEdge α x,
      ((Category.assoc _ _ _).trans ((congrArg (SSet.const φ ≫ ·)
        (evalEdge_ev_zero α x)).trans (SSet.const_comp _ _))),
      ((Category.assoc _ _ _).trans ((congrArg (SSet.const φ ≫ ·)
        (evalEdge_ev_one α x)).trans (SSet.const_comp _ _)))⟩
  exact SSet.π₀.sound e

/-- Evaluation at the target of the half-interval is the target of evaluation at the
half-interval, on components. -/
theorem π₀_evalAt_target (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    SSet.π₀.mk (X := (C.obj (1 : ℕ)).core) (unitSourceArrowsTarget C
        ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C (op (zeroIndex 3))
        (HalfInterval.targetVertex 2)).app (op ⦋0⦌) Zb) := by
  let α : (((1 : ℕ), op (arrowIndex 2)) : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op (zeroIndex 3)) := Prod.mkHom (𝟙 _) (HalfInterval.targetHom 2).op
  let x := withCell (A := freeBoundaryBord 2) (d := ((1 : ℕ), op (arrowIndex 2))) (halfInterval 2)
  have hα : (Functor.uncurry.obj C).map α = (C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op := by
    show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫
      (C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op = _
    rw [C.map_id]
    exact Category.id_comp _
  have hx : ((objectsDiagram (freeBoundaryBord 2)).map α).app (op ⦋0⦌) x =
      withCell (A := freeBoundaryBord 2) (d := ((1 : ℕ), op (zeroIndex 3)))
        (HalfInterval.targetVertex 2) := by
    refine Prod.ext ?_ ?_
    · show (((freeBoundaryBord 2).map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫
        ((freeBoundaryBord 2).obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app _ _ = _
      rw [(freeBoundaryBord 2).map_id]
      rfl
    · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)
  have hf : (unitSourceArrows.arrow (n := 2) C).app (op ⦋0⦌)
      ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb) =
      (coherentNat.evalAt (F := objectsDiagram (freeBoundaryBord 2))
        (G := Functor.uncurry.obj C) _ x).app (op ⦋0⦌) Zb :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst C (halfInterval 2)
      (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2)) (op ⦋0⦌)) Zb
  refine (congrArg SSet.π₀.mk ((congrArg _ hf).trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app hα.symm (op ⦋0⦌)) _))).trans ((π₀_evalAt_map α x Zb).trans ?_)
  exact congrArg (fun y => SSet.π₀.mk ((coherentNat.evalAt
    (F := objectsDiagram (freeBoundaryBord 2)) (G := Functor.uncurry.obj C) _ y).app
      (op ⦋0⦌) Zb)) hx

/-- A restricted functor has at an object the value at its image. -/
theorem evalObj_precomp {n : ℕ} {A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : A ⟶ A')
    (p : (A.obj (1 : ℕ)).Obj) (Z : (symmMonoidalFun A' B).Obj) :
    (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι B) Z) =
      (symmMonoidalFun.evalAt B (op (zeroIndex n))
        (((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z := by
  rw [symmMonoidalFun.evalObj_eq]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.precomp_evalAt
      (G := Functor.uncurry.obj B)
      (Functor.uncurry.map ι ▷ (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) _ _) (op ⦋0⦌)) Z

/-- The restriction of a theory with free boundary has at the point a value in the component of
the target of its value at the half-interval. -/
theorem π₀_evalPoint_precomp_inclusion (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    SSet.π₀.mk ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3) C) Zb)) =
      SSet.π₀.mk (unitSourceArrowsTarget C ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb)) := by
  refine Eq.trans ?_ (π₀_evalAt_target Zb).symm
  let P : SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex 3))
  let p := (((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
    (PBordFrGamma.point 3)
  have e : (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3) C) Zb) =
      (symmMonoidalFun.evalAt C (op (zeroIndex 3)) p).app (op ⦋0⦌) Zb := by
    exact evalObj_precomp (PBordFrBdryGamma.inclusion 2 3) (PBordFrGamma.point 3) Zb
  rw [e]
  have h := CobordismLow.DimensionOne.evalAt_eq_of_π₀_mk_eq
    (F := objectsDiagram (freeBoundaryBord 2)) (G := Functor.uncurry.obj C) P
    (x := withCell p) (y := withCell (HalfInterval.targetVertex 2))
    (congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.lift
      (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (zeroIndex 3))) (𝟙 _)
      (SSet.const (Y := ((NUpleSimplicialSpace.cell.{0} 3).obj (zeroIndex 3)).obj
        (op (zeroIndex 3))) (ULift.up (Quot.mk _ (toZero (zeroIndex 3)))))))
      HalfInterval.π₀_targetVertex.symm)
  exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq h) (SSet.π₀.mk Zb)

/-- Arrows in one component are equivalent in the space of arrows. -/
theorem isEquivalentObj_arrows_of_π₀_mk_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    {u v : ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌} (h : SSet.π₀.mk u = SSet.π₀.mk v) :
    IsEquivalentObj ((NUpleSimplicialSpace.curry (A.obj (1 : ℕ))).obj (op ⦋1⦌)) u v := by
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) :=
    (hA.2 (1 : ℕ)).2.1 (arrowIndex 2)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq
    (K := (A.obj (1 : ℕ)).obj (op (arrowIndex 2))) h
  exact isEquivalentObj_of_nonempty_edge _ ⟨E⟩

end HigherFusion
