/-
The cap of a fixed theory of the plane among the caps of all theories without colours.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapOfFixedPoint
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# The vertex of a fixed theory of the plane

Points of the fibres over theories that forget the colours are compared in the homotopy fibre
product of the restriction with all such theories, which agrees with the one over the constant
colours. So a theory of the plane fixed by the rotations, with a fixed path to a theory without
colours, shares a component there with any cap whose fixed point it represents.

* `FusionFieldTheory.TwoDim.π₀_mk_fixedFieldsVertex_eq`: the vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast colouredFields Directions)

noncomputable section

namespace FusionFieldTheory.TwoDim

open RotationSphere

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The cap of a fixed theory over the theories without colours.** Let `v₁` be a vertex of the
fibre over the theory `u₁` without colours whose theory and path are fixed by the rotations, and
let the constant fixed point at that theory share a component with the image of a fixed point over
the cap `v` of the theory `u`. Then `v₁` and `v` share one in the homotopy fibre product of the
restriction with the theories without colours. -/
theorem π₀_mk_fixedFieldsVertex_eq (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (u₁ u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v₁ : (fieldsFibre C u₁) _⦋0⦌)
    (hv : letI := planeTheoryModObj C
      ∀ (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L),
        smulApp planeRotations _ g ((coherentNat (fieldBord (frameType 2 2))
            (Functor.uncurry.obj C)).map (L.unop.const ⦋0⦌ 0).op
              ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) v₁)) =
          (coherentNat (fieldBord (frameType 2 2))
            (Functor.uncurry.obj C)).map (L.unop.const ⦋0⦌ 0).op
              ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) v₁))
    (hp : letI := fieldTheoryModObj C
      ∀ (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L) (i : op ⦋0⦌ ⟶ L)
        (t : (Δ[1] : SSet.{0}).obj L),
        smulApp planeRotations _ g
            (((hoPullback.path (restrictFields C) _).app (op ⦋0⦌) v₁).app L i t) =
          ((hoPullback.path (restrictFields C) _).app (op ⦋0⦌) v₁).app L i t)
    (v : (fieldsFibre C u) _⦋0⦌)
    (a : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints planeRotations
        (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u))) _⦋0⦌)
    (ha : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) a =
        (fibreComparison C u).app (op ⦋0⦌) v)
    (b : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      (homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core) _⦋0⦌)
    (hb : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      b.1 = Functor.HomObj.ofNatTrans (SSet.const ((fromFieldModel C).app (op ⦋0⦌)
        ((hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) v₁))))
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
      letI := planeTheoryModObj C
      letI := curveTheoryModObj C
      haveI := isModHom_restrictCurves C
      haveI := isModHom_fromFieldModel_plane C
      letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      haveI := isModHom_fixedVertexFibre_fst (restrictCurves C) _
        (smulApp_constantColour_vertex C ((smoothTheory C).app (op ⦋0⦌) u))
      SSet.π₀.mk b = SSet.π₀.mk ((mapFixedPoints (fromFieldModel C)).app (op ⦋0⦌)
        ((mapFixedPoints (G := planeRotations) (hoPullback.fst (restrictCurves C)
          (SSet.const ((constantColour C).app (op ⦋0⦌) ((smoothTheory C).app (op ⦋0⦌) u)) :
            Δ[0] ⟶ coherentNat curveSource (Functor.uncurry.obj C)))).app (op ⦋0⦌) a))) :
    SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) u₁).app (op ⦋0⦌) v₁) =
      SSet.π₀.mk ((fibreInclusion (restrictFields C) (forgetColourTheory C) u).app (op ⦋0⦌) v) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have := Bridge.kanComplex_coherentNat curveSource hK
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hK
  have := Bridge.kanComplex_coherentNat
    (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)) hK
  let Ψ : hoPullback (restrictFields C) (forgetColourTheory C) ⟶
      hoPullback (restrictCurves C) (constantColour C) :=
    hoPullback.map (𝟙 _) (smoothTheory C) (toSmoothTheory C)
      (by rw [Category.id_comp]; exact restrictFields_toSmoothTheory C)
      (forgetColourTheory_toSmoothTheory C)
  have hΨ : HigherCat.IsWeakEquivalence Ψ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_smoothTheory hC) (isWeakEquivalence_toSmoothTheory hC) _ _
  have hincl : ∀ u', fibreInclusion (restrictFields C) (forgetColourTheory C) u' ≫ Ψ =
      fibreComparison C u' ≫
        fibreInclusion (restrictCurves C) (constantColour C) ((smoothTheory C).app (op ⦋0⦌) u') :=
    fun u' ↦ hoPullback.hom_ext (by simp [Ψ, fibreInclusion, fibreComparison])
      (by simp [Ψ, fibreInclusion, fibreComparison, SSet.const_comp])
      (by simp [Ψ, fibreInclusion, fibreComparison])
  have hfst : (hoPullback.fst (restrictCurves C) _).app (op ⦋0⦌)
      ((fibreComparison C u₁).app (op ⦋0⦌) v₁) =
        (hoPullback.fst (restrictFields C) _).app (op ⦋0⦌) v₁ := by
    rw [← NatTrans.comp_app_apply, fibreComparison, hoPullback.map_fst, Category.comp_id]
  let _ := curveTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := planeTheoryModObj C
  have hp' : ∀ (L : SimplexCategoryᵒᵖ) (g : planeRotations.obj L) (i : op ⦋0⦌ ⟶ L)
      (t : (Δ[1] : SSet.{0}).obj L), smulApp planeRotations _ g
          (((hoPullback.path (restrictCurves C) _).app (op ⦋0⦌)
            ((fibreComparison C u₁).app (op ⦋0⦌) v₁)).app L i t) =
        ((hoPullback.path (restrictCurves C) _).app (op ⦋0⦌)
            ((fibreComparison C u₁).app (op ⦋0⦌) v₁)).app L i t := fun L g i t ↦ by
    rw [← NatTrans.comp_app_apply, fibreComparison, hoPullback.map_path, NatTrans.comp_app_apply]
    exact ((isModHom_iff_smulApp _ _ _ _).1 (isModHom_toSmoothTheory C) L g _).symm.trans
      (congrArg ((toSmoothTheory C).app L) (hp L g i t))
  refine hΨ.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hincl,
    hincl, NatTrans.comp_app_apply, NatTrans.comp_app_apply, ← ha]
  exact π₀_mk_fixedCap_eq hC hd _ _ _ (by rw [hfst]; exact hv) hp' a b (by rw [hb, hfst]) h

end FusionFieldTheory.TwoDim
