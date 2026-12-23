import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactCurves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.RowCurves

/-!
# The strict values of lifts with exact boxes

The theories of lifts with exact boxes are those of one natural map out of the curves. So their
values at curves are natural on the nose, and read in two directions through a map to a first row
they have as strict value at every curve exactly the value of the lifts there, degenerate in the
second direction.

## Main results

* `FusionFieldTheory.strictHom_familyTheory_reindex`: reindexed families of theories.
* `FusionFieldTheory.CircleValue.exactLifts_evalAt_map`: their values are natural in the curve.
* `FusionFieldTheory.CircleValue.strictHom_exactLifts_rowTheories`: **their strict values.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (rowCells onLevels shiftLevels decalage decalageMap pointIndex
  joinTranspose)

noncomputable section

namespace FusionFieldTheory

/-- The transformation of a reindexed family of theories. -/
theorem strictHom_familyTheory_reindex {I J : Type} [SmallCategory I] [SmallCategory J]
    (Φ : I ⥤ J) {F G : J ⥤ SSet.{0}} {K : SSet.{0}} (φ : K ⟶ coherentNat F G) :
    strictHom (F := (Φ ⋙ F) ⋙ tensorRight K)
        (familyTheory (φ ≫ coherentNat.reindex Φ F G)) =
      Functor.whiskerLeft Φ (strictHom (familyTheory φ)) ≫
        Canon.InjectiveReplacement.reindex Φ G := by
  rw [strictHom_familyTheory, strictHom_familyTheory]
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_)
  rfl

namespace CircleValue

variable {C B L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (ρ : model C ⟶ Functor.uncurry.obj B) {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  {K : SSet.{0}} (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)

/-- The theories of lifts with exact boxes are those of one natural map out of the curves. -/
theorem exists_familyOfHom_eq_exactLifts :
    ∃ ψ : curves ⋙ tensorRight K ⟶ Functor.uncurry.obj (Codiagonal.obj (decalage B)),
      exactLifts ρ W hh ht ≫ hoFiber.ι _ _ = familyOfHom ψ :=
  ⟨_, (exactLifts_ι ρ W hh ht).trans (familyOfHom_postcomp _ _)⟩

/-- **Their values at curves are natural.** -/
theorem exactLifts_evalAt_map {d d' : Local.Index 1} (a : d ⟶ d') (y : (curves.obj d) _⦋0⦌) :
    (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt d y) ≫
        (Functor.uncurry.obj (Codiagonal.obj (decalage B))).map a =
      exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
        coherentNat.evalAt d' ((curves.map a).app (op ⦋0⦌) y) := by
  obtain ⟨ψ, h⟩ := exists_familyOfHom_eq_exactLifts ρ W hh ht
  rw [← Category.assoc (exactLifts ρ W hh ht), ← Category.assoc (exactLifts ρ W hh ht), h,
    familyOfHom_evalAt, familyOfHom_evalAt, Category.assoc, ← ψ.naturality a]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

/-- **Their strict values**, read in two directions through a map to a first row, are exactly
their values at the curves. -/
theorem strictHom_exactLifts_rowTheories (f : Codiagonal.obj (decalage B) ⟶ rowCells L)
    (d : Index 2) (y : ((forgetLast ⋙ curves).obj d) _⦋0⦌) :
    lift (SSet.const y) (𝟙 K) ≫ (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ Colour.rowTheories f))).app d =
      (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (forgetLast.obj d) y) ≫
        (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d := by
  obtain ⟨ψ, h⟩ := exists_familyOfHom_eq_exactLifts ρ W hh ht
  let β : forgetLast ⋙ Functor.uncurry.obj (Codiagonal.obj (decalage B)) ⟶
      Functor.uncurry.obj L :=
    Functor.whiskerLeft forgetLast (Functor.uncurry.map f) ≫ Colour.rowDegeneracy L
  have e : strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ Colour.rowTheories f)) =
      Functor.whiskerLeft forgetLast ψ ≫ β ≫ Canon.InjectiveReplacement.unit _ := by
    rw [← Category.assoc, h]
    refine ((congrArg (fun t ↦ strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
      (familyTheory t)) (Category.assoc _ _ _).symm).trans
      (strictHom_familyTheory_postcomp β _)).trans ?_
    refine (congrArg (· ≫ _) ((strictHom_familyTheory_reindex forgetLast _).trans
      (congrArg (fun t ↦ Functor.whiskerLeft forgetLast t ≫ _) (strictHom_familyOfHom ψ)))).trans ?_
    rw [Functor.whiskerLeft_comp]
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Canon.InjectiveReplacement.whiskerLeft_unit_reindex forgetLast _)))).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Canon.InjectiveReplacement.unit_map β))
  rw [e, ← Category.assoc (exactLifts ρ W hh ht), h, familyOfHom_evalAt]
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
    (Category.assoc _ _ _).symm

end CircleValue

end FusionFieldTheory
