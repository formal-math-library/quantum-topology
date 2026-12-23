/-
Fixed points of space whose restriction to the plane is the constant fixed point of a boundary.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.CoinducedFixedPoints
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary
import Canon.Lemmas.FusionFieldTheory.FixedPoints.AlongHom
import Canon.Lemmas.FusionFieldTheory.FixedPoints.LiftOver

/-!
# Fixed points of space over a boundary

A theory of bordisms with frames which restricts on slices, up to a path, to the boundary of an
oriented theory of surfaces underlies a homotopy fixed point of the rotations of space whose
restriction to the plane, read on framed families of dimension two, lies in the component of the
constant fixed point of that boundary: as fixed points, and not only as underlying theories.

* `FusionFieldTheory.Extension.planeRestriction`: restriction to framed families of the plane.
* `FusionFieldTheory.Extension.planeFixedPoints`: the restriction of fixed points.
* `FusionFieldTheory.Extension.exists_fixedPoint_over_orientedBoundary`: **the fixed point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord objectIndex continuousPoint)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace FusionFieldTheory.Extension

attribute [local instance] sliceModObj flatModObj sliceIsModHom flatIsModHom TwoDim.framesModObj
  TwoDim.framesIsModHom spatialSlicedTheoryModObj fieldTheoryModObj flatTheoryModObj

/-- The rotations about the last axis translate those of space. -/
local instance : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) := rotationLeftModObj 2

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- Restriction of theories to framed families of the plane, through slices. -/
abbrev planeRestriction :
    fieldTheories C ⟶ coherentNat flatSource (Functor.uncurry.obj C) :=
  restrictSlices C ≫ coherentNat.precomp flatInclusion (Functor.uncurry.obj C)

/-- Restriction to the plane carries the rotations about the last axis to those of the plane. -/
theorem planeRestriction_smulApp (c : SimplexCategoryᵒᵖ)
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c)
    (x : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)).obj c)
    (z : (fieldTheories C).obj c) :
    (planeRestriction C).app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3)) (fieldTheories C) (smulApp (ContinuousMap.yonedaPresheaf
          extSimplexTop (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.rotationGroup 3)) h x) z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (coherentNat flatSource (Functor.uncurry.obj C)) h
        ((planeRestriction C).app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.rotationGroup 3)) (fieldTheories C) x z)) := by
  have e := fun g ↦ (isModHom_iff_smulApp _ _ _ _).1 (isModHom_restrictSlices C) c g z
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, e, e]
  exact precomp_flatInclusion_smulApp C c h x _

/-- The rotations about the last axis commute with the right translations of those of space. -/
theorem lastAxis_mulApp (c : SimplexCategoryᵒᵖ)
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c)
    (x g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)).obj c) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h
        (mulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) x g) =
      mulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h x) g :=
  rotationLeftModObj_mulApp 2 c h x g

/-- **Fixed points of space restricted to the plane.** -/
def planeFixedPoints :
    homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (fieldTheories C) ⟶
      homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (coherentNat flatSource (Functor.uncurry.obj C)) :=
  letI := coinducedModObj (Y := coherentNat flatSource (Functor.uncurry.obj C))
    lastAxis_mulApp
  haveI := isModHom_coinducedOrbit (planeRestriction C) (planeRestriction_smulApp C)
    lastAxis_mulApp
  mapFixedPoints (coinducedOrbit (planeRestriction C) (planeRestriction_smulApp C)) ≫
    coinducedFixedPoints lastAxis_mulApp

/-- A rotation about the last axis at the unit is its image in the rotations of space. -/
theorem lastAxis_one (c : SimplexCategoryᵒᵖ)
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h
        (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) c) =
      (extSing.map (Stabilisation.rotationHom 2 :
        C(Matrix.rotationGroup 2, Matrix.rotationGroup 3))).app c h :=
  ContinuousMap.ext fun _ => mul_one _

/-- Restriction to the plane is equivariant along the rotations about the last axis. -/
theorem planeRestriction_smulApp_lastAxis (c : SimplexCategoryᵒᵖ)
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c)
    (z : (fieldTheories C).obj c) :
    (planeRestriction C).app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3)) (fieldTheories C)
          ((extSing.map (Stabilisation.rotationHom 2 :
            C(Matrix.rotationGroup 2, Matrix.rotationGroup 3))).app c h) z) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (coherentNat flatSource (Functor.uncurry.obj C)) h ((planeRestriction C).app c z) := by
  rw [← lastAxis_one, planeRestriction_smulApp, oneApp_smulApp]

/-- **Restriction to the plane is restriction along the rotations about the last axis.** -/
theorem planeFixedPoints_eq_fixedPointsAlong :
    planeFixedPoints C =
      fixedPointsAlong (extSing.map (Stabilisation.rotationHom 2 :
          C(Matrix.rotationGroup 2, Matrix.rotationGroup 3)))
        (planeRestriction C) (planeRestriction_smulApp_lastAxis C) := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  refine (congrArg (fun t => t.app c (a.1.app c b (subgroupFamily e)))
    (coinducedOrbit_comp_coinducedEval (planeRestriction C) (planeRestriction_smulApp C))).trans ?_
  exact congrArg (fun x => (planeRestriction C).app c (a.1.app c b x))
    (funext fun i => lastAxis_one c (e i))

/-- The boundary of an oriented theory, read on the plane, is fixed by its rotations. -/
theorem smulApp_planeBoundary
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (c : SimplexCategoryᵒᵖ)
    (h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        (coherentNat flatSource (Functor.uncurry.obj C)) h
        ((coherentNat flatSource (Functor.uncurry.obj C)).map (c.unop.const ⦋0⦌ 0).op
          ((coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app (op ⦋0⦌)
            ((orientedBoundary C).app (op ⦋0⦌) W))) =
      (coherentNat flatSource (Functor.uncurry.obj C)).map (c.unop.const ⦋0⦌ 0).op
        ((coherentNat.precomp flatInclusion (Functor.uncurry.obj C)).app (op ⦋0⦌)
          ((orientedBoundary C).app (op ⦋0⦌) W)) := by
  rw [← NatTrans.naturality_apply]
  have e := precomp_flatInclusion_smulApp C c h
    (oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) c)
    ((sliceTheories C).map (c.unop.const ⦋0⦌ 0).op ((orientedBoundary C).app (op ⦋0⦌) W))
  rw [smulApp_orientedBoundary_vertex, smulApp_orientedBoundary_vertex] at e
  exact e.symm

/-- **The fixed point over a boundary.** A theory which restricts on slices, up to a path, to the
boundary of an oriented theory of surfaces underlies a fixed point of the rotations of space whose
restriction to the plane is, up to a path, the constant fixed point of that boundary. -/
theorem exists_fixedPoint_over_orientedBoundary (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hN : ∀ m, 5 ≤ m → ∀ F : (∂Δ[m] : SSet.{0}) ⟶ (C.obj (1 : ℕ)).core,
      ∃ s : Δ[m] ⟶ (C.obj (1 : ℕ)).core, ∂Δ[m].ι ≫ s = F)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (y : (fieldTheories C) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrictSlices C).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((orientedBoundary C).app (op ⦋0⦌) W)) :
    ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3)) (fieldTheories C)) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) = SSet.π₀.mk y ∧
        SSet.π₀.mk ((planeFixedPoints C).app (op ⦋0⦌) h) =
          SSet.π₀.mk (constantFixedPoint _ (smulApp_planeBoundary C W)) := by
  let P := coherentNat flatSource (Functor.uncurry.obj C)
  let q := planeRestriction C
  let j : sliceTheories C ⟶ P := coherentNat.precomp flatInclusion _
  have : SSet.KanComplex (orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 2)) (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup 3))) := kanComplex_rotationOrbits two_pos
  have hmul := lastAxis_mulApp
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 3))).obj c),
      Function.Injective fun h : ((ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
          2))).obj c => smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
              2)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) h x :=
    rotationLeftModObj_injective 2
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hKT := HigherCat.Bridge.kanComplex_coherentNat (Opens.fieldBord (frameType 3 3)) hK'
  have hKR := HigherCat.Bridge.kanComplex_coherentNat sliceSource hK'
  have hKP : SSet.KanComplex P := HigherCat.Bridge.kanComplex_coherentNat flatSource hK'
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
  have hres := isModHom_restrictSlices C
  have hj := precomp_flatInclusion_smulApp C
  have := isModHom_coinducedOrbit q (planeRestriction_smulApp C) hmul
  have hψ := isModHom_coinducedOrbit j hj hmul
  let ψ := coinducedOrbit j hj
  let r := (orientedBoundary C).app (op ⦋0⦌) W
  have hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : ((ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.rotationGroup 3))).obj c),
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) _ g
          ((equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) P).toSSet.map
                  (c.unop.const ⦋0⦌ 0).op (ψ.app (op ⦋0⦌) r)) =
        (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) P).toSSet.map
                (c.unop.const ⦋0⦌ 0).op (ψ.app (op ⦋0⦌) r) := fun c g ↦ by
    rw [← NatTrans.naturality_apply, ← (isModHom_iff_smulApp _ _ _ _).1 hψ,
      smulApp_orientedBoundary_vertex]
  have hqj : coinducedOrbit q (planeRestriction_smulApp C) = restrictSlices C ≫ ψ := by
    ext c z
    refine Subtype.ext (Functor.HomObj.ext (funext fun c' ↦ funext fun b ↦ ?_))
    ext p
    refine congrArg (j.app c') (((isModHom_iff_smulApp _ _ _ _).1 hres c' p _).trans ?_)
    exact congrArg (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (sliceTheories C) p)
      (NatTrans.naturality_apply (restrictSlices C) b z)
  obtain ⟨h, hh, hover⟩ := exists_fixedPoint_lift_over_of_π₀
    (coinducedOrbit q (planeRestriction_smulApp C)) (exists_edge_from_one_rotationGroup 3)
    (liftsFrom_hoPullback_snd_coinducedOrbit q (planeRestriction_smulApp C) hqw hfree
      (N := 5) (d := 2) (M := 2) le_rfl hYP (exists_filler_rotationOrbits le_rfl)) y
    (constantFixedPoint (ψ.app (op ⦋0⦌) r) hfix) (by
      rw [forget_constantFixedPoint, hqj, NatTrans.comp_app_apply]
      exact ((SSet.mapπ₀_mk ψ _).symm.trans
        ((congrArg (SSet.mapπ₀ ψ) hy).trans (SSet.mapπ₀_mk ψ _))).symm)
  refine ⟨h, hh, ?_⟩
  have e : coinducedEval.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) r) = j.app (op ⦋0⦌) r :=
    congrArg (fun t ↦ t.app (op ⦋0⦌) r) (coinducedOrbit_comp_coinducedEval j hj)
  refine (SSet.mapπ₀_mk (coinducedFixedPoints hmul) _).symm.trans ((congrArg (SSet.mapπ₀ _)
    hover).trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)))
  refine (coinducedFixedPoints_constant hmul _ hfix (fun c g ↦ ?_)).trans ?_
  · rw [e]
    exact smulApp_planeBoundary C W c g
  · exact Subtype.ext (congrArg (fun v ↦ Functor.HomObj.ofNatTrans (SSet.const v)) e)

end FusionFieldTheory.Extension
