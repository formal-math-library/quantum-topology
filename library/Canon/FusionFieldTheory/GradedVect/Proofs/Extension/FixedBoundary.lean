/-
Fixed points of the rotations of space from boundaries fixed by them.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedBoundary
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Target
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group
import Canon.FusionFieldTheory.Proofs.FixedPoints.InducedEval
import Canon.Lemmas.FusionFieldTheory.FixedPoints.ConstantFixedPoint
import Canon.FusionFieldTheory.Proofs.FixedPoints.RotationOrbits

/-!
# Fixed points from a fixed boundary

The theories of slices, which are those of the bordisms of dimension two with sliced values read
in space, carry the rotations of space, and restriction of theories to slices is equivariant.
    Restriction further to
the slices of standard direction is equivariant for the rotations of the plane, and the composite
is a weak equivalence. So a theory whose restriction to slices lies in the component of a boundary
fixed by the rotations of space lies in the component of a homotopy fixed point of them, for a
target with 3-truncated objects.

* `FusionFieldTheory.Extension.restrictSlices C`: restriction to slices.
* `FusionFieldTheory.Extension.isModHom_restrictSlices`: it is equivariant.
* `FusionFieldTheory.Extension.exists_fixedPoint_of_fixedBoundary`: the criterion.
* `FusionFieldTheory.Extension.exists_fixedPoint_of_orientedBoundary`: for the boundaries of
  oriented theories of surfaces, with the value at the point.
* `FusionFieldTheory.Extension.exists_fixedPoint_target_of_orientedBoundary`: carried to a
  target with 3-truncated objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord objectIndex continuousBord continuousPoint)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Assembly (framesIso framesPoint)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The bordisms with sliced values, read in space. -/
abbrev sliceSource : CobordismLow.Local.Diagram 3 :=
  forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)

/-- The framed bordisms of dimension two, read in space. -/
abbrev flatSource : CobordismLow.Local.Diagram 3 :=
  forgetLast 2 ⋙ Functor.uncurry.obj (continuousBord 2)

/-- Standard sliced values, read in space. -/
def flatInclusion : flatSource ⟶ sliceSource :=
  Functor.whiskerLeft (forgetLast 2) (Rotation.standardSliced 2)

/-- The products with the interval of slices read in space. -/
def sliceInclusion : sliceSource ⟶ Opens.fieldBord (frameType 3 3) :=
  slicedProduct 2

/-- The orthogonal group of space changes sliced values read in space. -/
@[reducible] def sliceModObj (d : CobordismLow.Local.Index 3) : ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
        (sliceSource.obj d) :=
  slicedModObj ((forgetLast 2).obj d)

attribute [local instance] sliceModObj

/-- The maps of slices are equivariant. -/
theorem sliceIsModHom (d d' : CobordismLow.Local.Index 3) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
        (sliceSource.map f) :=
  slicedIsModHom _ _ _

/-- The orthogonal group of the plane rotates framed families of dimension two read in space. -/
@[reducible] def flatModObj (d : CobordismLow.Local.Index 3) : ModObj (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ)) (flatSource.obj d) :=
  Rotation.continuousModObj ((forgetLast 2).obj d)

attribute [local instance] flatModObj

/-- The maps of these families are equivariant. -/
theorem flatIsModHom (d d' : CobordismLow.Local.Index 3) (f : d ⟶ d') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
        (flatSource.map f) :=
  Rotation.isModHom_continuousBord_map _ _ _

attribute [local instance] sliceIsModHom flatIsModHom TwoDim.framesModObj TwoDim.framesIsModHom

/-- Standard sliced values read in space are equivariant along the bordering. -/
theorem flatInclusion_smulApp (d : CobordismLow.Local.Index 3) (L : SimplexCategoryᵒᵖ)
    (g : ((ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))).obj L)
        (σ : (flatSource.obj d).obj L) :
    (flatInclusion.app d).app L (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 2) ℝ)) (flatSource.obj d) g σ) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
          (sliceSource.obj d)
        ((extSing.map (Rotation.borderMap 2 :
          C(Matrix.orthogonalGroup (Fin 2) ℝ, Matrix.orthogonalGroup (Fin 3) ℝ))).app L g)
        ((flatInclusion.app d).app L σ) :=
  standardSliced_smulApp ((forgetLast 2).obj d) L g σ

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The space of theories of slices. -/
abbrev sliceTheories : SSet.{0} :=
  coherentNat sliceSource (Functor.uncurry.obj C)

/-- The space of theories of bordisms with a frame as field. -/
abbrev fieldTheories : SSet.{0} :=
  coherentNat (Opens.fieldBord (frameType 3 3)) (Functor.uncurry.obj C)

/-- The rotations of space on theories of bordisms with a frame as field. -/
@[reducible] def fieldTheoryModObj : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.rotationGroup 3)) (fieldTheories C) :=
  letI := TwoDim.fieldModelModObj C
  extSing.compHom (Matrix.rotationGroup.inclusion 3) (fieldTheories C)

/-- The rotations of the plane on theories of framed families read in space. -/
@[reducible] def flatTheoryModObj :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)) (coherentNat
        flatSource (Functor.uncurry.obj C)) :=
  letI : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
      (coherentNat flatSource (Functor.uncurry.obj C)) :=
    coherentNat.modObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2)
        ℝ)) flatSource _
  extSing.compHom (Matrix.rotationGroup.inclusion 2) _

/-- **Restriction to slices.** -/
def restrictSlices : fieldTheories C ⟶ sliceTheories C :=
  coherentNat.precomp sliceInclusion _

attribute [local instance] spatialSlicedTheoryModObj fieldTheoryModObj flatTheoryModObj

/-- The rotations about the last axis translate those of space. -/
local instance : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) := rotationLeftModObj 2

/-- **Restriction to slices is equivariant.** -/
theorem isModHom_restrictSlices : IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.rotationGroup 3)) (restrictSlices C) := by
  let _ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
      (sliceTheories C) := coherentNat.modObj (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 3) ℝ)) sliceSource _
  let _ := TwoDim.fieldModelModObj C
  have : ∀ d, IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3)
      ℝ)) (sliceInclusion.app d) := fun d ↦ isModHom_slicedProduct 2 d
  have h : IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
      (restrictSlices C) :=
    CobordismLow.PairOrbit.isModHom_precomp (G := (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin 3) ℝ))) sliceInclusion _
  refine (isModHom_iff_smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
      3)) _ _ (restrictSlices C)).2 fun c g Z ↦ ?_
  have e := (isModHom_iff_smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 3) ℝ)) _ _ (restrictSlices C)).1 h c
    ((extSing.map (Matrix.rotationGroup.inclusion 3 :
      C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app c g) Z
  exact e

/-- A rotation about the last axis is a bordered rotation of the plane. -/
theorem inclusion_lastAxis (c : SimplexCategoryᵒᵖ) (h : ((ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.rotationGroup 2))).obj c) :
    (extSing.map (Matrix.rotationGroup.inclusion 3 :
        C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app c
        ((extSing.map (Stabilisation.rotationHom 2 :
          C(Matrix.rotationGroup 2, Matrix.rotationGroup 3))).app c h) =
      (extSing.map (Rotation.borderMap 2 :
        C(Matrix.orthogonalGroup (Fin 2) ℝ, Matrix.orthogonalGroup (Fin 3) ℝ))).app c
        ((extSing.map (Matrix.rotationGroup.inclusion 2 :
          C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app c h) :=
  rfl

/-- Restriction to slices of standard direction carries the rotations about the last axis to
those of the plane. -/
theorem precomp_flatInclusion_smulApp (c : SimplexCategoryᵒᵖ) (h : ((ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.rotationGroup 2))).obj c) (x : ((ContinuousMap.yonedaPresheaf
        extSimplexTop (Matrix.rotationGroup 3))).obj c)
    (r : (sliceTheories C).obj c) :
    (coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app c
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (sliceTheories C) (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
                (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop
                    (Matrix.rotationGroup 3)) h x) r) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)) (coherentNat
          flatSource (Functor.uncurry.obj C)) h
        ((coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app c
          (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (sliceTheories C) x r)) := by
  let _ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
      (sliceTheories C) := coherentNat.modObj (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 3) ℝ)) sliceSource _
  let _ : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
      (coherentNat flatSource (Functor.uncurry.obj C)) :=
    coherentNat.modObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2)
        ℝ)) flatSource _
  refine (congrArg ((coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app c)
    (mulApp_smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (sliceTheories C)
      ((extSing.map (Stabilisation.rotationHom 2 :
        C(Matrix.rotationGroup 2, Matrix.rotationGroup 3))).app c h) x r)).trans ?_
  generalize smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (sliceTheories C) x r = r₁
  change (coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app c
      (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ))
          (sliceTheories C) ((extSing.map (Matrix.rotationGroup.inclusion 3 :
        C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app c
        ((extSing.map (Stabilisation.rotationHom 2 :
          C(Matrix.rotationGroup 2, Matrix.rotationGroup 3))).app c h)) r₁) =
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 2) ℝ))
        (coherentNat flatSource (Functor.uncurry.obj C))
      ((extSing.map (Matrix.rotationGroup.inclusion 2 :
        C(Matrix.rotationGroup 2, Matrix.orthogonalGroup (Fin 2) ℝ))).app c h)
      ((coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app c r₁)
  rw [inclusion_lastAxis]
  exact Rotation.precomp_smulApp (G := (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 3) ℝ))) (H := (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin 2) ℝ))) (F := sliceSource) (F' := flatSource)
    (extSing.map (Rotation.borderMap 2 :
      C(Matrix.orthogonalGroup (Fin 2) ℝ, Matrix.orthogonalGroup (Fin 3) ℝ))) flatInclusion
    flatInclusion_smulApp (Functor.uncurry.obj C) c _ r₁

variable {C}

/-- Evaluation at the point of framed families of dimension `n` is a weak equivalence into a
target with duals. -/
theorem isWeakEquivalence_evalAt_continuousPoint {n : ℕ}
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hD : IsSymmetricMonoidalComplete D)
    (hd : HasDuals D) :
    IsWeakEquivalence (coherentNat.evalAt (F := Functor.uncurry.obj (continuousBord n))
      (G := Functor.uncurry.obj D) (objectIndex n) (continuousPoint n)) := by
  have h : IsWeakEquivalence (coherentNat.evalAt (G := Functor.uncurry.obj D) (objectIndex n)
      (framesPoint n)) :=
    TwoDim.fromFieldModel_evalPoint D ▸ (TwoDim.isWeakEquivalence_fromFieldModel D hD).comp
      ((cobordism_hypothesis_framed_proved n D hD).2 hd).2
  have e : coherentNat.precomp (framesIso n).hom (Functor.uncurry.obj D) ≫
      coherentNat.evalAt (objectIndex n) (continuousPoint n) =
        coherentNat.evalAt (objectIndex n) (framesPoint n) :=
    coherentNat.precomp_evalAt _ _ _
  have : IsIso (coherentNat.precomp (framesIso n).hom (Functor.uncurry.obj D)) :=
    ⟨coherentNat.precomp (framesIso n).inv _,
      by rw [← coherentNat.precomp_comp, Iso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, Iso.hom_inv_id, coherentNat.precomp_id]⟩
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _) (e.symm ▸ h)

/-- **Theories are their restrictions to slices of standard direction.** -/
theorem isWeakEquivalence_restrictSlices_comp (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsWeakEquivalence (restrictSlices C ≫
      coherentNat.precomp flatInclusion (Functor.uncurry.obj C)) := by
  have hP : IsWeakEquivalence (coherentNat.evalAt (F := flatSource)
      (G := Functor.uncurry.obj C) (objectIndex 3) (continuousPoint 2)) :=
    CobordismGeneral.Slices.isWeakEquivalence_evalAt_forgetLast _ hC
      (isWeakEquivalence_evalAt_continuousPoint _
        (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC)
        (CobordismGeneral.Slices.hasDuals_truncation one_le_two hD))
  refine IsWeakEquivalence.of_comp_right hP ?_
  have e : (restrictSlices C ≫ coherentNat.precomp flatInclusion (Functor.uncurry.obj C)) ≫
      coherentNat.evalAt (objectIndex 3) (continuousPoint 2) =
        coherentNat.evalAt (objectIndex 3) (framesPoint 3) := by
    refine (congrArg (· ≫ _) (coherentNat.precomp_comp flatInclusion sliceInclusion _).symm).trans
      ((coherentNat.precomp_evalAt (flatInclusion ≫ sliceInclusion) (objectIndex 3)
        (continuousPoint 2)).trans ?_)
    exact congrArg (coherentNat.evalAt (objectIndex 3))
      (congrArg (((framesIso 3).hom.app (objectIndex 3)).app (op ⦋0⦌))
        (Rotation.stabilisation_continuousPoint 2))
  rw [e, ← TwoDim.fromFieldModel_evalPoint C]
  exact (TwoDim.isWeakEquivalence_fromFieldModel C hC).comp
    ((cobordism_hypothesis_framed_proved 3 C hC).2 hD).2

variable (C) in
/-- **Fixed points from a fixed boundary.** Let the target have duals and objects filling the
boundaries of dimension at least five, and let a theory restrict on slices into the component of
a boundary `r` fixed by the rotations of space. Then it lies in the component of a homotopy fixed
point of the rotations of space. -/
theorem exists_fixedPoint_of_fixedBoundary (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hN : ∀ m, 5 ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ (C.obj (1 : ℕ)).core,
      ∃ s : Δ[m] ⟶ (C.obj (1 : ℕ)).core, ∂Δ[m].ι ≫ s = F)
    (r : (sliceTheories C) _⦋0⦌)
    (hr : ∀ (c : SimplexCategoryᵒᵖ) (g : ((ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3))).obj c),
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) (sliceTheories
          C) g ((sliceTheories C).map (c.unop.const ⦋0⦌ 0).op r) =
        (sliceTheories C).map (c.unop.const ⦋0⦌ 0).op r)
    (y : (fieldTheories C) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrictSlices C).app (op ⦋0⦌) y) = SSet.π₀.mk r) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
        3)) (symmMonoidalFun (PBordFrGamma 3 3) C).core) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) =
        SSet.π₀.mk ((TwoDim.fromFieldModel C).app (op ⦋0⦌) y) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
  have : SSet.KanComplex (orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
          3))) := kanComplex_rotationOrbits two_pos
  have hmul : ∀ (c : SimplexCategoryᵒᵖ) (h : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 2))).obj c) (x g : ((ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.rotationGroup 3))).obj c),
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h (mulApp
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) x g) = mulApp
                  (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) (smulApp
                      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
                          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h
                              x) g :=
    rotationLeftModObj_mulApp 2
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 3))).obj c),
      Function.Injective fun h : ((ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
          2))).obj c => smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
              2)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h x :=
    rotationLeftModObj_injective 2
  have hK : ∀ m, 1 ≤ m → m ≤ 2 → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ orbitSSet (ContinuousMap.yonedaPresheaf
      extSimplexTop (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.rotationGroup 3)),
      ∃ g : Δ[m] ⟶ orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)), ∂Δ[m].ι ≫ g = F :=
    exists_filler_rotationOrbits le_rfl
  let P := coherentNat flatSource (Functor.uncurry.obj C)
  let j : sliceTheories C ⟶ P := coherentNat.precomp flatInclusion _
  let q : fieldTheories C ⟶ P := restrictSlices C ≫ j
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hKT := HigherCat.Bridge.kanComplex_coherentNat (Opens.fieldBord (frameType 3 3)) hK'
  have hKR := HigherCat.Bridge.kanComplex_coherentNat sliceSource hK'
  have hKP : SSet.KanComplex P := HigherCat.Bridge.kanComplex_coherentNat flatSource hK'
  have hres := isModHom_restrictSlices C
  have hj := precomp_flatInclusion_smulApp C
  have hq : ∀ (c : SimplexCategoryᵒᵖ) (h : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 2))).obj c) (x : ((ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.rotationGroup 3))).obj c)
      (z : (fieldTheories C).obj c),
      q.app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
          (fieldTheories C) (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop
                  (Matrix.rotationGroup 3)) h x) z) =
        smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)) P h (q.app c
            (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
                (fieldTheories C) x z)) := fun c h x z ↦ by
    have e := fun g ↦ (isModHom_iff_smulApp _ _ _ _).1 hres c g z
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, e, e]
    exact hj c h x _
  have hqw : IsWeakEquivalence q := isWeakEquivalence_restrictSlices_comp hC hD
  have hev : IsWeakEquivalence (coherentNat.evalAt (F := flatSource)
      (G := Functor.uncurry.obj C) (objectIndex 3) (continuousPoint 2)) :=
    CobordismGeneral.Slices.isWeakEquivalence_evalAt_forgetLast _ hC
      (isWeakEquivalence_evalAt_continuousPoint _
        (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC)
        (CobordismGeneral.Slices.hasDuals_truncation one_le_two hD))
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hK' (objectIndex 3)
  have hYP : ∀ m, 5 ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ P, ∃ g : Δ[m] ⟶ P, ∂Δ[m].ι ≫ g = F :=
    fun m hm ↦ (hev.exists_comp_eq_iff _).2 (hN m hm)
  have := kanComplex_equivariantHom_of_free (Y := P) hfree
  let _ := coinducedModObj (Y := P) hmul
  have := isModHom_coinducedOrbit q hq hmul
  have hψ := isModHom_coinducedOrbit j hj hmul
  let ψ := coinducedOrbit j hj
  let r' := ψ.app (op ⦋0⦌) r
  have hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 3))).obj c),
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) _ g
          ((equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) P).toSSet.map
                  (c.unop.const ⦋0⦌ 0).op r') =
        (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) P).toSSet.map
                (c.unop.const ⦋0⦌ 0).op r' := fun c g ↦ by
    rw [← NatTrans.naturality_apply, ← (isModHom_iff_smulApp _ _ _ _).1 hψ, hr c g]
  have hqj : coinducedOrbit q hq = restrictSlices C ≫ ψ := by
    ext c z
    refine Subtype.ext (Functor.HomObj.ext (funext fun c' ↦ funext fun b ↦ ?_))
    ext p
    refine congrArg (j.app c') (((isModHom_iff_smulApp _ _ _ _).1 hres c' p _).trans ?_)
    exact congrArg (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (sliceTheories C) p)
      (NatTrans.naturality_apply (restrictSlices C) b z)
  have hdisc := liftsFrom_hoPullback_snd_coinducedOrbit q hq hqw hfree
    (N := 5) (d := 2) (M := 2) le_rfl hYP hK
  obtain ⟨h, hh⟩ := exists_fixedPoint_lift_of_π₀ (coinducedOrbit q hq)
    (exists_edge_from_one_rotationGroup 3) hdisc y (constantFixedPoint r' hfix) (by
      rw [forget_constantFixedPoint, hqj, NatTrans.comp_app_apply]
      exact ((SSet.mapπ₀_mk ψ _).symm.trans
        ((congrArg (SSet.mapπ₀ ψ) hy).trans (SSet.mapπ₀_mk ψ _))).symm)
  have hfrom := TwoDim.isModHom_fromFieldModel_compHom C (Matrix.rotationGroup.inclusion 3)
  let x : (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
      (fieldTheories C)
      (symmMonoidalFun (PBordFrGamma 3 3) C).core).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3)) _ _ (TwoDim.fromFieldModel C) _).2 hfrom⟩
  refine ⟨(homotopyFixedPoints.map x).app (op ⦋0⦌) h, ?_⟩
  refine (congrArg SSet.π₀.mk (homotopyFixedPoints.forget_map_app x (op ⦋0⦌) h)).trans ?_
  change SSet.π₀.mk ((TwoDim.fromFieldModel C).app (op ⦋0⦌) _) = _
  rw [← SSet.mapπ₀_mk, hh, SSet.mapπ₀_mk]

variable (C) in
/-- **Fixed points from oriented theories of surfaces.** A theory whose restriction to slices is,
up to a path, the boundary of an oriented theory of surfaces gives a homotopy fixed point of the
rotations of space with the same value at the point up to a path. -/
theorem exists_fixedPoint_of_orientedBoundary (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hN : ∀ m, 5 ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ (C.obj (1 : ℕ)).core,
      ∃ s : Δ[m] ⟶ (C.obj (1 : ℕ)).core, ∂Δ[m].ι ≫ s = F)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (y : (fieldTheories C) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrictSlices C).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((orientedBoundary C).app (op ⦋0⦌) W)) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
        3)) (symmMonoidalFun (PBordFrGamma 3 3) C).core) _⦋0⦌,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) =
        SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 3)
          (framesPoint 3)).app (op ⦋0⦌) y) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
  obtain ⟨h, hh⟩ := exists_fixedPoint_of_fixedBoundary C hC hD hN _
    (fun c g ↦ smulApp_orientedBoundary_vertex C W c g) y hy
  refine ⟨h, ?_⟩
  have e := congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 C)) hh
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine e.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) y) (TwoDim.fromFieldModel_evalPoint C)

/-- **Fixed points in a target with 3-truncated objects.** For a union of components `D` with
duals of `A`, a theory with values in `D` whose restriction to slices is, up to a path, the
boundary of an oriented theory of surfaces gives a homotopy fixed point of the rotations of space
on the theories with values in `A`, with the image of its value at the point. -/
theorem exists_fixedPoint_target_of_orientedBoundary
    {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (hA : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (y : (fieldTheories D) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrictSlices D).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((orientedBoundary D).app (op ⦋0⦌) W)) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
        3)) (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) =
        SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
          ((coherentNat.evalAt (G := Functor.uncurry.obj D) (objectIndex 3)
            (framesPoint 3)).app (op ⦋0⦌) y)) := by
  refine TwoDim.exists_fixedPoint_of_postcompTheories ι (Matrix.rotationGroup.inclusion 3) _
    (exists_fixedPoint_of_orientedBoundary D hD hd (fun m hm F ↦ ?_) W y hy)
  let e : (D.obj (1 : ℕ)).core ⟶
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)).obj (objectIndex 2) :=
    (D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op
  have : IsIso e := Stabilisation.isIso_map_toZero (D.obj (1 : ℕ))
  obtain ⟨s, hs⟩ := TwoDim.exists_filler_objectIndex hι hA m hm (F ≫ e)
  exact ⟨s ≫ inv e, by
    rw [← Category.assoc, hs, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

end FusionFieldTheory.Extension
