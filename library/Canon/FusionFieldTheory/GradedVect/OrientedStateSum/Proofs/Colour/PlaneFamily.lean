/-
Families of fixed planar theories from families of caps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyFixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Fillers
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.FixedCap
import Canon.Lemmas.FusionFieldTheory.FixedPoints.LiftOver
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Families of fixed planar theories

A theory of curves together with a theory of the plane and a path between their values on coloured
curves is a point of a homotopy fibre product over the theories of coloured curves, on which the
rotations act along the fibres of the projection to the theories of curves. A family of such
points over a simplicial set with one vertex gives a family of fixed theories of the plane as soon
as the loop of one turn is null at the member over the vertex, and the member there is the fixed
theory of a fixed cap.

## Main definitions and results

* `FusionFieldTheory.Colour.fibreInclusion`: a fibre in the homotopy fibre product.
* `FusionFieldTheory.Colour.liftsFrom_hoPullback_snd_forgetColourTheory`: fillers along it.
* `FusionFieldTheory.Colour.planeTheories`: the fixed theories of fixed points.
* `FusionFieldTheory.Colour.exists_family_fixedTheories`: **families of fixed theories.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The fibre over a theory of curves in the homotopy fibre product over the theories of coloured
curves. -/
def fibreInclusion
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    fieldsFibre C u ⟶ hoPullback (restrictFields C) (forgetColourTheory C) :=
  hoPullback.map (𝟙 _) (SSet.const u) (𝟙 _) (by simp) (by rw [Category.comp_id, SSet.const_comp])

/-- It is injective. -/
theorem mono_fibreInclusion
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    Mono (fibreInclusion C u) :=
  ⟨fun a b h => hoPullback.hom_ext (by simpa [fibreInclusion] using h =≫ hoPullback.fst _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by simpa [fibreInclusion] using h =≫ hoPullback.path _ _)⟩

/-- The rotations act along the fibres of the projection to the theories of curves. -/
@[reducible] def capFamiliesModObj :
    ModObj planeRotations (hoPullback (restrictFields C) (forgetColourTheory C)) :=
  letI := planeTheoryModObj C
  letI := fieldTheoryModObj C
  letI := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
  haveI := isModHom_restrictFields C
  haveI : IsModHom planeRotations (forgetColourTheory C) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C g φ).symm
  CobordismLow.hoPullbackModObj (G := planeRotations) (restrictFields C) (forgetColourTheory C)

/-- The inclusion of a fibre is equivariant. -/
theorem isModHom_fibreInclusion
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌) :
    letI := fieldsFibreModObj C u
    letI := capFamiliesModObj C
    IsModHom planeRotations (fibreInclusion C u) := by
  let _ := planeTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
  let _ := pointModObj planeRotations
  have := isModHom_restrictFields C
  have : IsModHom planeRotations (forgetColourTheory C) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C g φ).symm
  have := isModHom_const_of_fixed _ (smulApp_forgetColourTheory_vertex C u)
  have : IsModHom planeRotations (SSet.const u : Δ[0] ⟶ _) :=
    isModHom_const_of_fixed u fun _ _ => rfl
  have := CobordismLow.isModHom_id (G := planeRotations)
    (P := coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C))
  have := CobordismLow.isModHom_id (G := planeRotations)
    (P := coherentNat (colouredFields Directions) (Functor.uncurry.obj C))
  exact Rotation.isModHom_hoPullback_map (G := planeRotations) (𝟙 _) (SSet.const u) (𝟙 _) _ _

/-- The projection to the theories of curves ignores the rotations. -/
theorem snd_smulApp_capFamilies (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c)
    (x : (hoPullback (restrictFields C) (forgetColourTheory C)).obj c) :
    letI := capFamiliesModObj C
    (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app c
        (smulApp planeRotations (hoPullback (restrictFields C) (forgetColourTheory C)) g x) =
      (hoPullback.snd (restrictFields C) (forgetColourTheory C)).app c x := by
  let _ := planeTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
  have := isModHom_restrictFields C
  have : IsModHom planeRotations (forgetColourTheory C) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C g φ).symm
  let _ := capFamiliesModObj C
  exact (isModHom_iff_smulApp _ _ _ _).1
    (CobordismLow.isModHom_hoPullback_snd (G := planeRotations) (restrictFields C)
      (forgetColourTheory C)) c g x

/-- Taking the framed theory of a point commutes with the rotations. -/
theorem isModHom_planeTheory :
    letI := capFamiliesModObj C
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    IsModHom planeRotations
      (hoPullback.fst (restrictFields C) (forgetColourTheory C) ≫ fromFieldModel C) := by
  let _ := planeTheoryModObj C
  let _ := fieldTheoryModObj C
  let _ := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
  have := isModHom_restrictFields C
  have : IsModHom planeRotations (forgetColourTheory C) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C g φ).symm
  let _ := capFamiliesModObj C
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  have := CobordismLow.isModHom_hoPullback_fst (G := planeRotations) (restrictFields C)
    (forgetColourTheory C)
  have := isModHom_fromFieldModel_plane C
  infer_instance

/-- The fixed theories of fixed points of the homotopy fibre product. -/
def planeTheories :
    letI := capFamiliesModObj C
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    homotopyFixedPoints planeRotations (hoPullback (restrictFields C) (forgetColourTheory C)) ⟶
      homotopyFixedPoints planeRotations (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
  letI := capFamiliesModObj C
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  haveI := isModHom_planeTheory C
  mapFixedPoints (hoPullback.fst (restrictFields C) (forgetColourTheory C) ≫ fromFieldModel C)

variable {C}

/-- The projection to the theories of curves lifts against the boundaries of dimension at least
three when the objects fill those of dimension at least five. -/
theorem liftsFrom_hoPullback_snd_forgetColourTheory (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F) :
    LiftsFrom (hoPullback.snd (restrictFields C) (forgetColourTheory C)) 3 := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have := Bridge.kanComplex_coherentNat curveSource hK
  have h : LiftsFrom (hoPullback.snd (restrictFields C) (𝟙 _)) 3 :=
    (liftsFrom_hoPullback_snd_iff (α := 𝟙 _) (k := toSmoothTheory C)
      (by rw [Category.id_comp]; exact restrictFields_toSmoothTheory C)
      (isWeakEquivalence_id _) (isWeakEquivalence_toSmoothTheory hC)).2
      (liftsFrom_restrictCurves hC hD hObj)
  obtain ⟨_, sq⟩ : ∃ t, IsPullback t (hoPullback.snd (restrictFields C) (forgetColourTheory C))
      (hoPullback.snd (restrictFields C) (𝟙 _)) (forgetColourTheory C) := by
    have e : ∃ t, IsPullback t (hoPullback.snd (restrictFields C) (forgetColourTheory C ≫ 𝟙 _))
        (hoPullback.snd (restrictFields C) (𝟙 _)) (forgetColourTheory C) :=
      ⟨_, isPullback_hoPullback_map_snd (forgetColourTheory C) (restrictFields C) (𝟙 _)⟩
    rwa [Category.comp_id] at e
  exact h.of_isPullback sq

/-- **Families of fixed theories.** A family of caps over a simplicial set with one vertex gives a
family of fixed points under it, along the fibres over the theories of curves, when the loop of
one turn is null at its member, and the fixed theory of its member is that of a fixed cap. -/
theorem exists_family_fixedTheories (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F)
    {K : SSet.{0}} (s : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌, x = s)
    (w : K ⟶ hoPullback (restrictFields C) (forgetColourTheory C))
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v : (fieldsFibre C u) _⦋0⦌)
    (hv : (fibreInclusion C u).app (op ⦋0⦌) v = w.app (op ⦋0⦌) s)
    (hθ : letI := fieldsFibreModObj C u; IsNullTurn (orbitAt planeRotations v)) :
    letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    letI := capFamiliesModObj C
    ∃ (H : K ⟶ homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C) (forgetColourTheory C)))
      (h : (homotopyFixedPoints planeRotations
        (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u))) _⦋0⦌),
      H ≫ homotopyFixedPoints.forget _ _ = w ∧
      (∀ (n : SimplexCategoryᵒᵖ) (a : K.obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (e : (homotopyFixedPoints.universalSpace planeRotations).obj c),
        (hoPullback.snd _ _).app c ((H.app n a).1.app c b e) =
          (hoPullback.snd _ _).app c (w.app c (K.map b a))) ∧
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
        (fibreComparison C u).app (op ⦋0⦌) v ∧
      (H ≫ planeTheories C).app (op ⦋0⦌) s =
        (fixedTheories C ((smoothTheory C).app (op ⦋0⦌) u)).app (op ⦋0⦌) h := by
  let z := (smoothTheory C).app (op ⦋0⦌) u
  have hKan : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hKan
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hKan
  let E := hoPullback (restrictFields C) (forgetColourTheory C)
  let p : E ⟶ _ := hoPullback.snd (restrictFields C) (forgetColourTheory C)
  have : Fibration p := fibration_hoPullback_snd _ _
  let _ := capFamiliesModObj C
  let _ := fieldsFibreModObj C u
  let _ := constantFibreModObj C z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  have hi := isModHom_fibreInclusion C u
  have hi₂ : fibreInclusion C u ≫ p = SSet.const u := by
    refine (hoPullback.map_snd _ _ _ _ _).trans ?_
    exact SSet.comp_const _ _
  obtain ⟨τ, hτ⟩ := hθ
  have hw : p.app (op ⦋0⦌) (w.app (op ⦋0⦌) s) = u := by
    rw [← hv]
    exact (congrArg (fun t => t.app (op ⦋0⦌) v) hi₂).trans (const_app_vertex _ _)
  obtain ⟨H, hH, hHp⟩ := exists_map_fixedPoints_of_isNullTurn p
    (snd_smulApp_capFamilies C)
    (liftsFrom_hoPullback_snd_forgetColourTheory hC hD hObj) s hK w
    ⟨τ ≫ fibreInclusion C u, by
      rw [← Category.assoc, hτ, Category.assoc, ← hv]
      refine congrArg (turnBoundary 1 ≫ ·) ?_
      ext c g
      refine ((isModHom_iff_smulApp _ _ _ _).1 hi c g _).trans ?_
      exact congrArg (smulApp planeRotations E g)
        (NatTrans.naturality_apply (fibreInclusion C u) (c.unop.const ⦋0⦌ 0).op v),
      by rw [hw, Category.assoc, hi₂, SSet.comp_const]⟩
  -- the member over the vertex lies in the fibre
  let r := fixedPointMap (H.app (op ⦋0⦌) s)
  have hr : r ≫ p = SSet.const u := by
    ext c e
    refine (hHp _ _ c _ e).trans ?_
    rw [← hw]
    exact (congrArg (p.app c) (NatTrans.naturality_apply w _ s)).trans
      (NatTrans.naturality_apply p _ _)
  let a : homotopyFixedPoints.universalSpace planeRotations ⟶ fieldsFibre C u :=
    hoPullback.mk (r ≫ hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)
      (r ≫ hoPullback.path _ _)
      (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
      (by
        rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc r, hr, SSet.const_comp,
          SSet.comp_const])
  have ha : a ≫ fibreInclusion C u = r := hoPullback.hom_ext
    (by simp [a, fibreInclusion])
    (by rw [Category.assoc, hi₂, SSet.comp_const]; exact hr.symm)
    (by simp [a, fibreInclusion])
  have ha' : IsModHom planeRotations a := (isModHom_iff_smulApp _ _ _ _).2 fun c g e => by
    have := mono_fibreInclusion C u
    refine (mono_iff_injective _).1 (inferInstance : Mono ((fibreInclusion C u).app c)) ?_
    refine (congrArg (fun t : homotopyFixedPoints.universalSpace planeRotations ⟶ E =>
      t.app c (smulApp planeRotations (homotopyFixedPoints.universalSpace planeRotations) g e))
      ha).trans ?_
    refine (((isModHom_iff_smulApp _ _ _ _).1 (isModHom_fixedPointMap _)) c g e).trans ?_
    refine Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1 hi c g _).symm
    exact congrArg (smulApp planeRotations E g) (congrArg (fun t => t.app c e) ha).symm
  let hf : (homotopyFixedPoints planeRotations (fieldsFibre C u)) _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans a, (ofNatTrans_mem_equivariantHom_iff _ _ _ _ _).2 ha'⟩
  have := isModHom_fibreComparison C u
  refine ⟨H, (mapFixedPoints (fibreComparison C u)).app (op ⦋0⦌) hf, hH, hHp, ?_, ?_⟩
  · refine (forget_app_mapFixedPoints _ hf).trans (congrArg _ ?_)
    have := mono_fibreInclusion C u
    refine (mono_iff_injective _).1 (inferInstance : Mono ((fibreInclusion C u).app (op ⦋0⦌))) ?_
    refine Eq.trans ?_ hv.symm
    rw [homotopyFixedPoints.forget_app_apply]
    refine (congrArg (fun t : homotopyFixedPoints.universalSpace planeRotations ⟶ E =>
      t.app (op ⦋0⦌) (fun _ => oneApp planeRotations _)) ha).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) s) hH)
    refine Eq.trans ?_ (homotopyFixedPoints.forget_app_apply planeRotations E _ _).symm
    exact congrArg (fun b => (H.app (op ⦋0⦌) s).1.app (op ⦋0⦌) b _)
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    refine congrArg ((fromFieldModel C).app c) ?_
    refine Eq.trans ?_ (congrArg (fun t => t.app c (a.app c e))
      (hoPullback.map_fst _ _ _ _ _ :
        fibreComparison C u ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ 𝟙 _)).symm
    refine Eq.trans ?_ (congrArg (fun t => t.app c e) (hoPullback.mk_fst _ _ _ _ _ :
      a ≫ hoPullback.fst _ _ = r ≫ hoPullback.fst _ _)).symm
    exact congrArg (fun t => (hoPullback.fst _ _).app c ((H.app (op ⦋0⦌) s).1.app c t e))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end FusionFieldTheory.Colour
