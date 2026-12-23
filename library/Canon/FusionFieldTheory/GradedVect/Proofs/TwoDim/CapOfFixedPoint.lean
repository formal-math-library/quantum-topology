/-
The cap of a theory whose fixed point comes from a fixed cap.
-/
import Canon.Bordism.Higher.GeneralLinear.Proofs.Clauses
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveFixedPoints
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.Lemmas.CobordismGeneral.GeneralLinear.FramedTheories
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison

/-!
# The cap of a fixed theory of the plane

For a target with duals the homotopy fixed points of the rotations on theories of coloured curves
are the theories of constant colour. So let a theory of the plane be fixed by the rotations and
joined by a fixed path, after restriction, to a theory of constant colour, and let its constant
fixed point share a component with the fixed point of a fixed cap. Then the theory with its path is
carried to the cap by a path of theories of constant colour.

* `FusionFieldTheory.TwoDim.π₀_mk_fixedCap_eq`: the cap.
* `FusionFieldTheory.TwoDim.π₀_mk_colour_eq`: the colours share a component.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The cap of a fixed theory.** Let `v₁` be a vertex of the fibre over the constant colour of
`z₁` whose theory and path are fixed by the rotations, and `a` a fixed point of the fibre over that
of `z`. If the constant fixed point at the theory of `v₁`, among the framed theories, shares a
component with the image of `a`, then `v₁` and the underlying vertex of `a` share one in the
homotopy fibre product of the restriction with the constant colours. -/
theorem π₀_mk_fixedCap_eq (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (z₁ z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌)
    (v₁ : (constantFibre C z₁) _⦋0⦌)
    (hv : letI := planeTheoryModObj C
      ∀ (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L),
        smulApp planeRotations _ g ((coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2))
            (Functor.uncurry.obj C)).map (L.unop.const ⦋0⦌ 0).op
              ((hoPullback.fst (restrictCurves C) _).app (op ⦋0⦌) v₁)) =
          (coherentNat (CobordismLow.Opens.fieldBord (frameType 2 2))
            (Functor.uncurry.obj C)).map (L.unop.const ⦋0⦌ 0).op
              ((hoPullback.fst (restrictCurves C) _).app (op ⦋0⦌) v₁))
    (hp : letI := curveTheoryModObj C
      ∀ (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L) (i : op ⦋0⦌ ⟶ L)
        (t : (Δ[1] : SSet.{0}).obj L),
        smulApp planeRotations _ g
            (((hoPullback.path (restrictCurves C) _).app (op ⦋0⦌) v₁).app L i t) =
          ((hoPullback.path (restrictCurves C) _).app (op ⦋0⦌) v₁).app L i t)
    (a : letI := constantFibreModObj C z
      (homotopyFixedPoints planeRotations (constantFibre C z)) _⦋0⦌)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌)
    (hb : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel C).app (op ⦋0⦌)
        ((hoPullback.fst (restrictCurves C) _).app (op ⦋0⦌) v₁))))
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      letI := planeTheoryModObj C
      letI := curveTheoryModObj C
      haveI := isModHom_restrictCurves C
      haveI := isModHom_fromFieldModel_plane C
      letI := constantFibreModObj C z
      haveI := isModHom_fixedVertexFibre_fst (restrictCurves C) _
        (smulApp_constantColour_vertex C z)
      SSet.π₀.mk b = SSet.π₀.mk ((mapFixedPoints (fromFieldModel C)).app (op ⦋0⦌)
        ((mapFixedPoints (G := planeRotations) (hoPullback.fst (restrictCurves C)
          (SSet.const ((constantColour C).app (op ⦋0⦌) z) :
            Δ[0] ⟶ coherentNat curveSource (Functor.uncurry.obj C)))).app (op ⦋0⦌) a))) :
    letI := constantFibreModObj C z
    SSet.π₀.mk ((fibreInclusion (restrictCurves C) (constantColour C) z₁).app (op ⦋0⦌) v₁) =
      SSet.π₀.mk ((fibreInclusion (restrictCurves C) (constantColour C) z).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget planeRotations (constantFibre C z)).app (op ⦋0⦌) a)) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := hK (CobordismLow.objectIndex 2)
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)) hK
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma 2 2) hC
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  let _ := planeTheoryModObj C
  let _ := curveTheoryModObj C
  have := isModHom_restrictCurves C
  have := isModHom_fromFieldModel_plane C
  refine π₀_mk_eq_fixedVertex (restrictCurves C) (fromFieldModel C)
    (isWeakEquivalence_fromFieldModel C hC) (constantColour C)
    (fun _ g φ ↦ smulApp_constantColour C g φ) (evalBase C)
    (isWeakEquivalence_forget_evalBase hC hd) ?_ z₁ z v₁ hv hp a b hb h
  rw [constantColour_evalBase]
  exact isWeakEquivalence_evalAt_curves hC hd.1

/-- Two vertices over constant colours in one component of the fibre product have colours in one
component. -/
theorem π₀_mk_colour_eq
    {z₁ z : (coherentNat (CobordismLow.Slices.forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌} {w₁ : (constantFibre C z₁) _⦋0⦌}
    {w : (constantFibre C z) _⦋0⦌}
    (h : SSet.π₀.mk ((fibreInclusion (restrictCurves C) (constantColour C) z₁).app (op ⦋0⦌) w₁) =
      SSet.π₀.mk ((fibreInclusion (restrictCurves C) (constantColour C) z).app (op ⦋0⦌) w)) :
    SSet.π₀.mk z₁ = SSet.π₀.mk z := by
  have h' := congrArg (SSet.mapπ₀ (hoPullback.snd (restrictCurves C) (constantColour C))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    fibreInclusion, fibreInclusion, hoPullback.map_snd, hoPullback.map_snd, SSet.comp_const,
    SSet.comp_const] at h'
  exact (congrArg SSet.π₀.mk (const_app_vertex _ _)).symm.trans
    (h'.trans (congrArg SSet.π₀.mk (const_app_vertex _ _)))

end FusionFieldTheory.TwoDim
