/-
The deformation of turned discs as a family of simplices.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscFamily

/-!
# The simplices of turning discs

The deformation of the standard disc with turned frames to the standard one is a map from
simplices of rotations times the interval to simplices of discs.  Over a simplex of rotations the
inverse rotations take the standard disc to the start of the deformation.

* `FusionFieldTheory.RotationSphere.spinFamily`: the deformation as a map of simplicial sets.
* `FusionFieldTheory.RotationSphere.invApp_smulApp_discMap`: rotation turns the disc.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon.Bordism Matrix
open CobordismLow (stdRestrict)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- The index of the square. -/
abbrev discIndex : CobordismLow.Local.Index 2 :=
  CobordismLow.Local.Index.mk 1 CobordismLow.Local.unitIndex

/-- The simplices of discs. -/
abbrev discSimplices : SSet.{0} := TopCat.toSSet.obj (TopCat.of Discs)

/-- The inclusion of the rotations of the plane in the orthogonal matrices. -/
def orthogonalPart {a : SimplexCategory} (g : planeRotations.obj (op a)) :
    C(Canon.TopologicalSimplex a.len, orthogonalGroup (Fin 2) ℝ) :=
  ⟨fun s ↦ (stdRestrict (P := rotationGroup 2) g s).1,
    continuous_subtype_val.comp (stdRestrict (P := rotationGroup 2) g).continuous⟩

/-- The time of a point over a simplex of the interval. -/
def intervalTime {a : SimplexCategory} (t : (Δ[1] : SSet.{0}).obj (op a)) :
    C(Canon.TopologicalSimplex a.len, unitInterval) :=
  ⟨fun s ↦ Set.projIcc 0 1 zero_le_one
      ((Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv t) s).1 1),
    continuous_projIcc.comp ((continuous_apply 1).comp (continuous_subtype_val.comp
      (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv t)).continuous))⟩

/-- The times are natural in the simplex. -/
theorem intervalTime_map {a b : SimplexCategory} (t : (Δ[1] : SSet.{0}).obj (op a)) (f : b ⟶ a) :
    intervalTime ((Δ[1] : SSet.{0}).map f.op t) =
      (intervalTime t).comp (Canon.TopologicalSimplex.map f) := by
  have h : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map f.op t) =
      f ≫ SSet.stdSimplex.objEquiv t := rfl
  ext s
  simp only [intervalTime, ContinuousMap.coe_mk, ContinuousMap.comp_apply, h,
    Canon.TopologicalSimplex.map_comp]

/-- **The deformation of turned discs as a map of simplicial sets.** -/
def spinFamily : planeRotations ⊗ Δ[1] ⟶ discSimplices where
  app L := ↾fun z ↦ ((TopCat.of Discs).toSSetObjEquiv L).symm
    (spin.comp ((orthogonalPart (a := L.unop) z.1).prodMk (intervalTime (a := L.unop) z.2)))
  naturality L L' θ := by
    ext z
    apply ((TopCat.of Discs).toSSetObjEquiv L').injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    have h₁ : orthogonalPart (a := L'.unop) (planeRotations.map θ z.1) =
        (orthogonalPart (a := L.unop) z.1).comp (Canon.TopologicalSimplex.map θ.unop) :=
      ContinuousMap.ext fun s ↦ congrArg Subtype.val
        (DFunLike.congr_fun (CobordismLow.stdRestrict_map (P := rotationGroup 2) z.1 θ.unop) s)
    have h₂ := intervalTime_map (a := L.unop) z.2 θ.unop
    refine (congrArg spin.comp (congrArg₂ ContinuousMap.prodMk h₁ h₂)).trans ?_
    rfl

/-- A constant map of simplices sends every point to the vertex. -/
theorem map_const_coe {a : SimplexCategory} (i j : Fin 2) (s : Canon.TopologicalSimplex a.len) :
    (Canon.TopologicalSimplex.map (SimplexCategory.const a ⦋1⦌ i) s).1 j =
      if j = i then 1 else 0 := by
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.const a ⦋1⦌ i).toOrderHom s.1 j = _
  rw [FunOnFinite.linearMap_apply_apply]
  split_ifs with h
  · subst h
    simpa using s.2.2
  · refine Finset.sum_eq_zero fun k hk ↦ absurd ?_ h
    exact (Finset.mem_filter.1 hk).2.symm

/-- The constant simplices at the standard disc. -/
def standardDiscVertex : discSimplices _⦋0⦌ :=
  ((TopCat.of Discs).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ standardDisc)

/-- The start of the deformation. -/
def spinStart : planeRotations ⟶ discSimplices := SSet.ι₀ ≫ spinFamily

/-- The end of the deformation is the standard disc. -/
theorem ι₁_spinFamily : SSet.ι₁ ≫ spinFamily = SSet.const standardDiscVertex := by
  ext L g
  apply ((TopCat.of Discs).toSSetObjEquiv L).injective
  refine (Equiv.apply_symm_apply _ _).trans (ContinuousMap.ext fun s ↦ ?_)
  have ht : intervalTime (a := L.unop)
      (((SSet.ι₁ : planeRotations ⟶ _).app L g).2) s = 1 := by
    refine Set.projIcc_of_right_le zero_le_one ?_
    exact ((map_const_coe 1 1 s).trans (if_pos rfl)).ge
  refine (congrArg (fun t ↦ spin ((orthogonalPart (a := L.unop) g s), t)) ht).trans ?_
  exact spin_one _

/-- **Rotation turns the disc**: over a simplex of rotations the inverse rotations take the
standard disc to the start of the deformation. -/
theorem invApp_smulApp_discMap {L : SimplexCategoryᵒᵖ} (g : planeRotations.obj L) :
    smulApp planeRotations ((fieldBord (frameType 2 2)).obj discIndex) (invApp planeRotations g)
        (discMap.app L ((SSet.const standardDiscVertex : planeRotations ⟶ _).app L g)) =
      discMap.app L (spinStart.app L g) := by
  have hs : (TopCat.of Discs).toSSetObjEquiv L (spinStart.app L g) =
      spin.comp ((orthogonalPart (a := L.unop) g).prodMk (.const _ 0)) := by
    refine (Equiv.apply_symm_apply _ _).trans (ContinuousMap.ext fun s ↦ ?_)
    refine congrArg (fun t ↦ spin ((orthogonalPart (a := L.unop) g s), t)) ?_
    refine Set.projIcc_of_le_left zero_le_one ?_
    exact ((map_const_coe 0 1 s).trans (if_neg (by decide))).le
  have h₀ : (TopCat.of Discs).toSSetObjEquiv L
      ((SSet.const standardDiscVertex : planeRotations ⟶ _).app L g) =
        ContinuousMap.const _ standardDisc := rfl
  change changeFrames (a := L.unop) _
      ((CobordismLow.DimensionTwo.Framed.forgetLabels.app discIndex).app L
        (discFamily (a := L.unop) ((TopCat.of Discs).toSSetObjEquiv L _))) =
    (CobordismLow.DimensionTwo.Framed.forgetLabels.app discIndex).app L
      (discFamily (a := L.unop) ((TopCat.of Discs).toSSetObjEquiv L _))
  rw [hs, h₀, discFamily_spin_zero]
  refine StructuredFamily.eq_of_value_eq
    (family_discFamily_congr fun _ ↦ rfl) fun p hp hp' ↦ ?_
  obtain ⟨i, u, hu, he⟩ := (isPlaced_discPatches.mem_total_family_iff _ p).1 hp'
  have hl := isPlaced_discPatches.value_labelled continuousOn_discTag
    (turnedFrameDisc.comp (orthogonalPart (a := L.unop) g)) ⟨p, hp'⟩ hu he
  have hr := isPlaced_discPatches.value_labelled continuousOn_discTag
    (ContinuousMap.const _ standardDisc) ⟨p, hp⟩ (i := i) (u := u) hu he
  refine (congrArg (Canon.frameSMul _) (congrArg Prod.fst hr)).trans
    (Eq.trans ?_ (congrArg Prod.fst hl).symm)
  funext j
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  simp only [Canon.frameSMul, ← map_smul, ← map_sum]
  refine congrArg (inclLinear 2 4) (congrArg _ ?_)
  refine (collarFrame_sum u _ _).symm.trans (congrArg (collarFrame u) ?_)
  funext k
  simp [turnedFrameDisc, standardDisc, spin, orthogonalPart, stdRestrict, Pi.single_apply]
  rfl

end FusionFieldTheory.RotationSphere
