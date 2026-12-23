/-
From a cap over a constant colour to a rotation fixed point of space.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SpatialStep
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FixedCap

/-!
# The rotation step

A cap over a theory of continuous curves, with value `d`, whose loop of one turn is null after a
detecting map underlies, on smooth curves, a fixed point of the rotations of the plane. If an
oriented theory of surfaces in the component of its theory has over its boundary a fixed point of
the rotations of space, the image of `d` has a rotation fixed point.

* `FusionFieldTheory.π₀_mk_boundaryValue_of_fixedTheories`: the value of the oriented theory.
* `FusionFieldTheory.exists_curveTheory_value`: theories of curves with a given value.
* `FusionFieldTheory.hasRotationFixedPoint_of_fieldsCap`: the two steps together.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord objectIndex)
open CobordismGeneral.Assembly (framesPoint)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.TwoDim (constantFibre constantFibreModObj planeRotations fixedTheories
  fromFieldModel restrictCurves constantColour evalBase)
open FusionFieldTheory.RotationSphere (fieldsFibre fieldsFibreModObj fibreComparison smoothTheory
  restrictFields forgetColourTheory)

noncomputable section

namespace FusionFieldTheory

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The framed theory of surfaces under an oriented one, at the positive sign. -/
def positiveTheory :
    coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
        (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)) ⟶
      (symmMonoidalFun (PBordFrGamma 2 2) (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core :=
  coherentNat.precomp (Extension.frameAt (n := 2) (QuotientGroup.mk 1 : Extension.Signs 2)) _ ≫
    fromFieldModel _

/-- **The value of an oriented theory under a fixed cap**: if the positive theory of `W` and the
fixed theory of a fixed cap lie in one component, the boundary of `W` has at the point the value
of the cap. -/
theorem π₀_mk_boundaryValue_of_fixedTheories (d : (D.obj (1 : ℕ)).Obj)
    (z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (w : (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) z) _⦋0⦌)
    (hw : SSet.π₀.mk ((coherentNat.evalAt
          (G := Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))
          (objectIndex 2) (framesPoint 2)).app (op ⦋0⦌)
        ((hoPullback.fst (restrictCurves (D ⋙ NUpleSimplicialSpace.truncation 2 1))
          (SSet.const _)).app (op ⦋0⦌) w)) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d))
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (hW : letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) z
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      ∃ h, (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h = w ∧
        SSet.π₀.mk ((positiveTheory (D := D)).app (op ⦋0⦌) W) =
          SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌)
            ((fixedTheories (D ⋙ NUpleSimplicialSpace.truncation 2 1) z).app (op ⦋0⦌) h))) :
    SSet.π₀.mk ((Extension.boundaryValue D).app (op ⦋0⦌) W) = SSet.π₀.mk d := by
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  obtain ⟨h, hh, he⟩ := hW
  refine π₀_mk_boundaryValue W ?_
  have e := congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 2 C)) he
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, TwoDim.evalPoint_fixedTheories, hh] at e
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (e.trans hw)
  refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌)
    ((coherentNat.precomp (Extension.frameAt (n := 2) (QuotientGroup.mk 1 : Extension.Signs 2))
      (Functor.uncurry.obj C)).app (op ⦋0⦌) W)) (TwoDim.fromFieldModel_evalPoint C).symm)
  exact (congrArg (fun v ↦ (coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2) v).app
    (op ⦋0⦌) W) Extension.frameAt_framesPoint.symm).trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) W)
        (coherentNat.precomp_evalAt (Extension.frameAt (n := 2)
          (QuotientGroup.mk 1 : Extension.Signs 2)) (objectIndex 2) (framesPoint 2))).symm

/-- **Theories of continuous curves with a given value**: for a target with duals, every object is
up to a path the value at the base colour of the constant colour of one, read on smooth curves. -/
theorem exists_curveTheory_value {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : ((Functor.uncurry.obj C).obj (objectIndex 2)) _⦋0⦌) :
    ∃ u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
        (Functor.uncurry.obj C)) _⦋0⦌,
      SSet.π₀.mk ((evalBase C).app (op ⦋0⦌)
          ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u))) =
        SSet.π₀.mk x := by
  obtain ⟨z, hz⟩ := TwoDim.exists_constantColour_evalBase_eq hC hd x
  obtain ⟨c, hc⟩ :=
    (RotationSphere.isWeakEquivalence_smoothTheory hC).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨u, ?_⟩
  rw [SSet.mapπ₀_mk] at hc
  have h := congrArg (SSet.mapπ₀ (constantColour C ≫ evalBase C)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact h.trans hz

/-- **From caps to rotation fixed points of space.** In the part `D` with duals of a target with
3-truncated objects let a cap `v` over a theory of continuous curves have value `d`, and let the
loop of one turn be null at `v` after a map `m` with empty or contractible homotopy fibres. If
every fixed point over the cap has an oriented theory in the component of its theory with a fixed
point of the rotations of space over its boundary, the image of `d` has a rotation fixed point. -/
theorem hasRotationFixedPoint_of_fieldsCap
    {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
    (hA : IsSymmetricMonoidalComplete A) (hA₃ : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core)
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    {x : (A.obj (1 : ℕ)).Obj} (d : (D.obj (1 : ℕ)).Obj)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) = SSet.π₀.mk x)
    (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (v : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌)
    (hv : SSet.π₀.mk ((coherentNat.evalAt
          (G := Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))
          (objectIndex 2) (framesPoint 2)).app (op ⦋0⦌)
        ((hoPullback.fst (restrictFields (D ⋙ NUpleSimplicialSpace.truncation 2 1))
          (SSet.const _)).app (op ⦋0⦌) v)) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d))
    {K : SSet.{0}} [SSet.KanComplex K]
    (m : fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u ⟶ K)
    (hm : LiftsFrom (hoPullback.snd m (𝟙 K)) 1)
    (hθ : letI := fieldsFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) u
      ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (m.app _ v) ∧
        K.δ 1 s = m.app _ (smulApp planeRotations _ rotationLoop
          ((fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u).σ 0 v)) ∧
        K.δ 2 s = K.σ 0 (m.app _ v))
    (hfill :
      letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
        ((smoothTheory (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌) u)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      ∀ h, (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
          (fibreComparison (D ⋙ NUpleSimplicialSpace.truncation 2 1) u).app (op ⦋0⦌) v →
        ∃ W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
            (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌,
          SSet.π₀.mk ((positiveTheory (D := D)).app (op ⦋0⦌) W) =
              SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌)
                ((fixedTheories (D ⋙ NUpleSimplicialSpace.truncation 2 1)
                  ((smoothTheory (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌) u)).app
                    (op ⦋0⦌) h)) ∧
            ∃ h₃ : (homotopyFixedPoints
                (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
                (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
              SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                  ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
                SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
                  ((Extension.boundaryValue D).app (op ⦋0⦌) W))) :
    HasRotationFixedPoint A x := by
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  let z := (smoothTheory C).app (op ⦋0⦌) u
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
  obtain ⟨h, hh⟩ := TwoDim.exists_constantFibreFixedPoint_of_fieldsFibre hι hA₃
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD)
    (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd) u v m hm hθ
  obtain ⟨W, hW, h₃, hh₃⟩ := hfill h hh
  have hw : SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2)
        (framesPoint 2)).app (op ⦋0⦌) ((hoPullback.fst (restrictCurves C) (SSet.const _)).app
          (op ⦋0⦌) ((fibreComparison C u).app (op ⦋0⦌) v))) =
      SSet.π₀.mk (((D.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d) := by
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg _ ?_)) hv
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) v)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  refine ⟨h₃, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
    (hh₃.trans (Eq.trans ?_ hdx))⟩
  have e := congrArg (SSet.mapπ₀ ((ι.app (1 : ℕ)).app (op (zeroIndex 3))))
    (π₀_mk_boundaryValue_of_fixedTheories d z _ hw W ⟨h, hh, hW⟩)
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e

end FusionFieldTheory
