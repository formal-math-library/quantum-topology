/-
A rotation fixed point in a target from the selection of a cap over a theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FillerStep
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.EmptyCurves
import Canon.FusionFieldTheory.Proofs.Core.Presentation
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn

/-!
# Selection of a cap in a presentation

In a target with duals under a presentation, whose objects are 3-truncated, let an object be the
value of a theory of curves which is constant on empty curves. A cap whose loop of one turn is null
on the standard disc and whose oriented theories extend to space gives a rotation fixed point at
its image.

* `FusionFieldTheory.π₀_mk_value_fieldsFibre`: caps have the value of their theory of curves.
* `FusionFieldTheory.hasRotationFixedPoint_of_selection`: **the reduction.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
  TensorCat
open CobordismLow (Opens.fieldBord objectIndex)
open CobordismGeneral.Assembly (framesPoint)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.TwoDim (constantFibre constantFibreModObj planeRotations fixedTheories
  fromFieldModel restrictCurves constantColour evalBase emptyCurves pointDiagram)
open FusionFieldTheory.RotationSphere (fieldsFibre fieldsFibreModObj fibreComparison smoothTheory
  restrictFields discFibreEvaluation)

noncomputable section

namespace FusionFieldTheory

/-- **Caps have the value of their theory of curves** at the point. -/
theorem π₀_mk_value_fieldsFibre {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (v : (fieldsFibre C u) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2)
        (framesPoint 2)).app (op ⦋0⦌)
        ((hoPullback.fst (restrictFields C) (SSet.const _)).app (op ⦋0⦌) v)) =
      SSet.π₀.mk ((evalBase C).app (op ⦋0⦌)
        ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u))) := by
  let q : (Δ[0] : SSet.{0}) ⟶ coherentNat (TwoDim.curveSource) (Functor.uncurry.obj C) :=
    SSet.const ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u))
  let w := (fibreComparison C u).app (op ⦋0⦌) v
  have h₀ : (hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) v =
      (hoPullback.fst (restrictCurves C) q).app (op ⦋0⦌) w :=
    (congrArg (fun t ↦ t.app (op ⦋0⦌) v)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))).symm
  have h : SSet.π₀.mk ((restrictCurves C).app (op ⦋0⦌)
        ((hoPullback.fst (restrictCurves C) q).app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u)) := by
    refine (hoPullback.π₀_mk_app_fst_eq (restrictCurves C) q w).trans (congrArg SSet.π₀.mk ?_)
    exact SSet.const_app_vertex _ _
  have h' := congrArg (SSet.mapπ₀ (evalBase C)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  rw [h₀, ← TwoDim.restrictCurves_evalBase]
  exact h'

/-- **The reduction to a selected cap.** Let `D` be a target with duals in a presentation `A`,
included componentwise, and `d` an object of `D` over an object `x` of `A`. Suppose that every
theory of curves with the value `d` that is constant on empty curves carries a cap whose loop of
one turn is null on the standard disc and over whose fixed theories all oriented theories give
fixed points of the rotations of space over their boundary. Then `x` has a rotation fixed
point. -/
theorem hasRotationFixedPoint_of_selection {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    (hA : IsSymmetricMonoidalComplete A) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) {x : (A.obj (1 : ℕ)).Obj}
    (d : (D.obj (1 : ℕ)).Obj)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) = SSet.π₀.mk x)
    (hsel :
      ∀ (u : (coherentNat (forgetLast ⋙ Opens.fieldBord (frameType 1 1))
          (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
        (p : (Canon.mapSpace pointDiagram
          (CobordismLow.Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌),
        (Canon.mapSpace.precomp emptyCurves.ι (CobordismLow.Local.model _)).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) =
          (Canon.mapSpace.precomp (toPoint emptyCurves.toDiagram)
            (CobordismLow.Local.model _)).app (op ⦋0⦌) p →
        SSet.π₀.mk ((evalBase (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌)
            ((constantColour _).app (op ⦋0⦌) ((smoothTheory _).app (op ⦋0⦌) u))) =
          SSet.π₀.mk (((D.obj (1 : ℕ)).map
            (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d) →
        ∃ v : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌,
          (letI := fieldsFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) u
           RotationSphere.IsNullTurn (orbitAt planeRotations v ≫ discFibreEvaluation _ u)) ∧
          (letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
             ((smoothTheory _).app (op ⦋0⦌) u)
           letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
             (D ⋙ NUpleSimplicialSpace.truncation 2 1) (Matrix.rotationGroup.inclusion 2)
           letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
             (Matrix.rotationGroup.inclusion 3)
           ∀ (h : (homotopyFixedPoints planeRotations
               (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1)
                 ((smoothTheory _).app (op ⦋0⦌) u))) _⦋0⦌),
             (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
               (fibreComparison _ u).app (op ⦋0⦌) v →
             ∀ (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Extension.Signs 2)))
                 (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
               (b : (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2)
                 (D ⋙ NUpleSimplicialSpace.truncation 2 1)).core) _⦋0⦌),
               b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel _).app (op ⦋0⦌)
                 ((coherentNat.precomp (Extension.frameAt (n := 2)
                   (QuotientGroup.mk 1 : Extension.Signs 2)) _).app (op ⦋0⦌) W))) →
               SSet.π₀.mk b = SSet.π₀.mk
                 ((fixedTheories _ ((smoothTheory _).app (op ⦋0⦌) u)).app (op ⦋0⦌) h) →
               ∃ h₃ : (homotopyFixedPoints
                   (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
                   (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
                 SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                     ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h₃)) =
                   SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
                     ((Extension.boundaryValue D).app (op ⦋0⦌) W)))) :
    HasRotationFixedPoint A x := by
  have hD₂ : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1) :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD
  have hd₂ := CobordismGeneral.Slices.hasDuals_truncation one_le_two hd
  obtain ⟨u₀, hu₀⟩ := exists_curveTheory_value hD₂ hd₂
    (((D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d)
  obtain ⟨u, p, hp, hu⟩ := TwoDim.exists_constantTheory_on_empty hD₂ u₀
  have h := congrArg (SSet.mapπ₀ (smoothTheory _ ≫ constantColour _ ≫ evalBase _)) hu
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have hval := h.trans hu₀
  obtain ⟨v, hθ, hstrong⟩ := hsel u p hp hval
  let C₂ := D ⋙ NUpleSimplicialSpace.truncation 2 1
  let _ := fieldsFibreModObj C₂ u
  let m := discFibreEvaluation C₂ u
  have h₁ : (orbitAt planeRotations v ≫ m).app (op ⦋0⦌) (oneApp planeRotations (op ⦋0⦌)) =
      m.app (op ⦋0⦌) v := by
    rw [NatTrans.comp_app_apply, orbitAt_app_zero, oneApp_smulApp]
  have h₂ : (orbitAt planeRotations v ≫ m).app (op ⦋1⦌) rotationLoop =
      m.app (op ⦋1⦌) (smulApp planeRotations _ rotationLoop ((fieldsFibre C₂ u).σ 0 v)) := by
    refine congrArg (m.app _) (congrArg (smulApp planeRotations _ _) ?_)
    exact congrArg (fun j ↦ (fieldsFibre C₂ u).map j v) (congrArg Quiver.Hom.op
      (Subsingleton.elim (α := (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
  obtain ⟨s, hs₀, hs₁, hs₂⟩ := (RotationSphere.isNullTurn_iff _).1 hθ
  rw [h₁] at hs₀ hs₂
  have hK : ∀ i, SSet.KanComplex ((Functor.uncurry.obj C₂).obj i) :=
    fun i ↦ (hD₂.2 i.1).2.1 i.2.unop
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C₂)) := Bridge.kanComplex_coherentNat X hK
  have := kanComplex_stdSimplex_zero.{0}
  have (X Y : CobordismLow.Local.Diagram 2) (f : Y ⟶ X) : SSet.KanComplex (hoPullback
      (coherentNat.precomp f (Functor.uncurry.obj C₂))
      (𝟙 (coherentNat Y (Functor.uncurry.obj C₂)))) := kanComplex_hoPullback _ _
  let r := (CobordismLow.Local.part
    (CobordismLow.Local.boundary 1 CobordismLow.Local.unitIndex)).ι
  have (b : (coherentNat _ (Functor.uncurry.obj C₂)) _⦋0⦌) : SSet.KanComplex (hoPullback
      (hoPullback.snd (coherentNat.precomp r (Functor.uncurry.obj C₂)) (𝟙 _))
      (SSet.const b : Δ[0] ⟶ _)) := kanComplex_hoPullback _ _
  exact hasRotationFixedPoint_of_fieldsCap hA (Core.isTruncatedSpace_core P) hι hD hd d hdx u v
    ((π₀_mk_value_fieldsFibre u v).trans hval) (discFibreEvaluation _ u)
    (RotationSphere.liftsFrom_discFibreEvaluation hD₂ hd₂ u) ⟨s, hs₀, hs₁.trans h₂, hs₂⟩
    (exists_filler_of_orientedTheories hD _ _ hstrong)

end FusionFieldTheory
