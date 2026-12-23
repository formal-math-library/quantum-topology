/-
Theories of continuous curves lifted along a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Theory
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FrameAction

/-!
# Lifts of theories of continuous curves

For a map `g` of targets and a dualizable object of the source over the value at the point of a
theory of continuous curves in the codomain, some theory in the source has that object as value
at the point and is carried by `g` into the component of the given theory.

## Main definitions

* `FusionFieldTheory.CircleValue.curves`: continuous framed curves.

## Main results

* `FusionFieldTheory.CircleValue.exists_theoryLift`: theories lift with their values at the point.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord Canon.Bordism
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- Continuous framed curves. -/
abbrev curves : CobordismLow.Local.Diagram 1 := fieldBord (frameType 1 1)

/-- **A dualizable lift of the value at the point lifts a theory**. -/
theorem exists_theoryLift {L B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hL : IsSymmetricMonoidalComplete L) (hB : IsSymmetricMonoidalComplete B) (g : L ⟶ B)
    (w : (coherentNat curves (Functor.uncurry.obj B)) _⦋0⦌)
    {x : (L.obj (1 : ℕ)).Obj} (hx : IsDualizable hL.1 x)
    (hp : SSet.π₀.mk (((g.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) w)) :
    ∃ v : (coherentNat curves (Functor.uncurry.obj L)) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) v) =
          SSet.π₀.mk x ∧
        SSet.π₀.mk ((coherentNat.postcomp curves (Functor.uncurry.map g)).app (op ⦋0⦌) v) =
          SSet.π₀.mk w := by
  obtain ⟨Z, hZ⟩ := exists_evalPoint_eq hL hx
  obtain ⟨c, hc⟩ := (TwoDim.isWeakEquivalence_fromFieldModel L hL).bijective_mapπ₀.2 (SSet.π₀.mk Z)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have key : ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
      (w : (coherentNat curves (Functor.uncurry.obj A)) _⦋0⦌),
      (PBordFrGamma.evalPoint 1 A).app (op ⦋0⦌) ((TwoDim.fromFieldModel A).app (op ⦋0⦌) w) =
        (coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) w :=
    fun {A} w => ConcreteCategory.congr_hom
      (NatTrans.congr_app (TwoDim.fromFieldModel_evalPoint A) (op ⦋0⦌)) w
  have hv : SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌) v) =
      SSet.π₀.mk x := by
    rw [← key v]
    exact ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 1 L)) hc).trans (SSet.mapπ₀_mk _ Z))).trans hZ
  refine ⟨v, hv, ?_⟩
  refine (TwoDim.isWeakEquivalence_fromFieldModel _ hB).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_evalPoint hB ?_
  rw [key, key]
  refine Eq.trans ?_ hp
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ ((g.app (1 : ℕ)).app (op (zeroIndex 1)))) hv).trans
      (SSet.mapπ₀_mk _ x))))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (coherentNat.postcomp_evalAt (Functor.uncurry.map g) (objectIndex 1) (framesPoint 1))
    (op ⦋0⦌)) v

end FusionFieldTheory.CircleValue
