import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseModelMap
import Canon.CobordismProgram.Wall.Proofs.Collar.Hessian
import Canon.CobordismProgram.Wall.Proofs.Models.MorseStep

/-!
# Morse data across the wall in the slots of the steps

Natural Morse data split along the wall give maps into the slots of the steps along the wall,
which read as their framings in the hyperplane and go straight to the standard models of these.
So the reading of a slot is a weak equivalence as soon as, after a weak equivalence onto the slot,
its families deform to such data.

## Main definitions

* `CobordismProgram.Models.wallDataMap`: natural data as a map into the labelled bordisms.
* `CobordismProgram.Models.wallSlotDataMap`: natural Morse data as a map into a slot.
* `CobordismProgram.Models.standardWallSlotMap`: the standard models of the framings.

## Main results

* `CobordismProgram.Models.wallSlotDataMap_reading`: data read as their framings.
* `CobordismProgram.Models.isHomotopic_wallSlotDataMap`: data deform to the standard models.
* `CobordismProgram.Models.isWeakEquivalence_wallMorseReading_of_models`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Index Sub boundary part vertexMap)
open CobordismGeneral (labelType CriticalData IsCriticalIn isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (Coord FramingSpace QuadraticData IsNewPoint cubeIndex slotMap
  offLabel vertexMap_ends standardMorse isMorseData_standardMorse sameAt_standardMorseData
  isOpenCondition_isInFiltration readAt_eq isReadable_framingRows)
open CobordismProgram.Collar (collarSub keepsCentresOnWall_collarSub hasWallSplit_collarSub)
open CobordismProgram.Relative (WallFramingSpace wallMorseStep atWall isPointProperty_atWall
  isCentredStepIn_wallMorseStep wallMorseReading exists_newSection newPointsAreCentres_atWall)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Models

variable {n k : ℕ} {d : Index (n + 1)} {K : SSet.{0}}

section Map

variable (β : Fin (Bridge.toCanonGamma.obj d.1).card)
  {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsWallData (X x))
  (hD : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (X x).IsAdmissible θ)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))

/-- **The map of natural data split along the wall**: over each simplex the family of its model
with the positions of the wall. -/
def wallDataMap : K ⟶ (fieldBord (labelType (n + 1))).obj d where
  app _ := ↾fun x ↦ (h x).family (hD x) β (ContinuousMap.id _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    ((h (K.map f x)).family_congr (hD (K.map f x)) β (ContinuousMap.id _) (h x) (hD x)
        ((ContinuousMap.id _).comp (Canon.TopologicalSimplex.map f.unop))
        fun s ↦ hX f x s).trans
      ((h x).family_comp_map (hD x) β (ContinuousMap.id _) f.unop)

end Map

variable (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

/-- The new families of a slot of the step along the wall. -/
abbrev wallSlotPart :=
  Sub.slotPart
    (isCentredStepIn_wallMorseStep hk (keepsCentresOnWall_collarSub n)).step.mem_of_simplicial
    (slotMap ((isCentredStepIn_wallMorseStep hk
      (keepsCentresOnWall_collarSub n)).step.isSiteMarking d)) t

/-- The reading of a slot. -/
abbrev wallSlotReading : (wallSlotPart hk t : SSet.{0}) ⟶
    TopCat.toSSet.obj (TopCat.of (WallFramingSpace k n)) :=
  (wallSlotPart hk t).ι ≫
    wallMorseReading hk (keepsCentresOnWall_collarSub n) (hasWallSplit_collarSub n) d

section Data

variable {R : DimensionOne.SimplexReading K (WallFramingSpace k n)}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsWallData (X x))
  (hM : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    (X x).IsMorseData ((framingOfWall k n).comp (R.read x)) fun r ↦ vertexMap t.1 r)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))

/-- Natural Morse data split along the wall as a map into the new families of their slot. -/
def wallSlotDataMap : K ⟶ (wallSlotPart hk t : SSet.{0}) :=
  SSet.Subcomplex.lift
    (SSet.Subcomplex.lift (wallDataMap (offLabel t) h (fun _ x ↦ (hM x).admissible) hX) (by
      rintro L _ ⟨x, rfl⟩
      exact (h x).member_mem_wallNewPart (hM x) (ContinuousMap.id _) hk
        (keepsCentresOnWall_collarSub n)))
    (by
      rintro L _ ⟨x, rfl⟩
      exact (h x).member_mem_wallSlotPart (hM x) (ContinuousMap.id _) hk
        (keepsCentresOnWall_collarSub n))

/-- **They read as their framings.** -/
theorem wallSlotDataMap_reading :
    wallSlotDataMap hk t h hM hX ≫ wallSlotReading hk t = Sites.readingMap R := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg ((TopCat.of (WallFramingSpace k n)).toSSetObjEquiv L).symm
      (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨hnew, hs⟩ := (exists_newSection
    (isCentredStepIn_wallMorseStep hk (keepsCentresOnWall_collarSub n)).step
    ((wallSlotDataMap hk t h hM hX).app L x).1).choose_spec s
  refine ((h x).readAt_framingRows (hM x) (offLabel t) (ContinuousMap.id _) _
    (newPointsAreCentres_atWall _ _ _ hnew.2)).trans ?_
  exact congrArg (fun s ↦ (R.read x s).1) hs

end Data

/-- The standard models over the framings in the hyperplane, as families of the slot. -/
def standardWallSlotMap : TopCat.toSSet.obj (TopCat.of (WallFramingSpace k n)) ⟶
    (wallSlotPart hk t : SSet.{0}) :=
  wallSlotDataMap hk t (R := Sites.singReading (WallFramingSpace k n))
    (X := fun _ u ↦ standardMorse (fun r ↦ vertexMap t.1 r)
      ((framingOfWall k n).comp ((Sites.singReading (WallFramingSpace k n)).read u)))
    (fun _ u ↦ isWallData_standardMorse _ fun p i ↦
      ((Sites.singReading (WallFramingSpace k n)).read u p).2.2 i)
    (fun _ _ ↦ isMorseData_standardMorse (vertexMap_ends t) _)
    (sameAt_standardMorseData
      { read := fun _ u ↦ (framingOfWall k n).comp
          ((Sites.singReading (WallFramingSpace k n)).read u)
        read_map := fun _ _ f u ↦ by
          rw [(Sites.singReading (WallFramingSpace k n)).read_map f u]
          rfl })

variable {R : DimensionOne.SimplexReading K (WallFramingSpace k n)}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsWallData (X x))
  (hM : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    (X x).IsMorseData ((framingOfWall k n).comp (R.read x)) fun r ↦ vertexMap t.1 r)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))

include h in
/-- The paths to the standard models keep to data split along the wall. -/
theorem isWallData_toStandard {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    IsWallData (hM x).toStandard :=
  (h x).toStandard (fun p i ↦ (R.read x p).2.2 i) (hM x)

/-- The paths to the standard models, as a sweep of families with the positions of the wall. -/
def wallStraightSweep : CobordismLow.Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) where
  value _ x b w := (isWallData_toStandard t h hM x).family (hM x).isMorseData_toStandard.admissible
    (offLabel t) (a := ⦋b⦌) w
  map_value _ x b b' α w :=
    ((isWallData_toStandard t h hM x).family_comp_map (hM x).isMorseData_toStandard.admissible
      (offLabel t) (a := ⦋b⦌) (b := ⦋b'⦌) w α).symm
  value_map _ _ f x b w :=
    (isWallData_toStandard t h hM (K.map f x)).family_congr
      (hM (K.map f x)).isMorseData_toStandard.admissible (offLabel t) (a := ⦋b⦌) w
      (isWallData_toStandard t h hM x) (hM x).isMorseData_toStandard.admissible
      (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w) fun s ↦
      (hM (K.map f x)).sameAt_toStandard (hM x) (hX f x (w s).1)
        (congrArg (framingOfWall k n) (DFunLike.congr_fun (R.read_map f x) (w s).1)) (w s).2

/-- **Data deform to the standard models** of their framings within the slot. -/
theorem isHomotopic_wallSlotDataMap :
    Canon.IsHomotopic (wallSlotDataMap hk t h hM hX)
      (Sites.readingMap R ≫ standardWallSlotMap hk t) := by
  have hC : Relative.KeepsCentresOnWall (collarSub n) := keepsCentresOnWall_collarSub n
  refine (((wallStraightSweep t h hM hX).lift _ fun L x b w ↦
      (isWallData_toStandard t h hM x).member_mem_wallNewPart (hM x).isMorseData_toStandard
        (L := op ⦋b⦌) w hk hC).lift _ fun L x b w ↦
      (isWallData_toStandard t h hM x).member_mem_wallSlotPart (hM x).isMorseData_toStandard
        (L := op ⦋b⦌) w hk hC).isHomotopic
    (fun L x ↦ Subtype.ext (Subtype.ext ?_)) fun L x ↦ Subtype.ext (Subtype.ext ?_)
  · exact (isWallData_toStandard t h hM x).family_congr
      (hM x).isMorseData_toStandard.admissible (offLabel t) (a := L.unop) _ (h x)
      (hM x).admissible (ContinuousMap.id _) fun s ↦ (hM x).sameAt_toStandard_zero s
  · refine (isWallData_toStandard t h hM x).family_congr
      (hM x).isMorseData_toStandard.admissible (offLabel t) (a := L.unop) _
      (isWallData_standardMorse _ fun p i ↦ ((Sites.singReading (WallFramingSpace k n)).read
        ((Sites.readingMap R).app L x) p).2.2 i)
      (isMorseData_standardMorse (vertexMap_ends t) _).admissible (ContinuousMap.id _) fun s ↦
      (hM x).sameAt_toStandard_one (congrArg (framingOfWall k n) (DFunLike.congr_fun
        (Equiv.apply_symm_apply
          ((TopCat.of (WallFramingSpace k n)).toSSetObjEquiv L) _).symm s))

/-- **The reading of a slot along the wall is a weak equivalence** when, after a weak equivalence
onto the slot, the families deform to natural Morse data split along the wall. -/
theorem isWeakEquivalence_wallMorseReading_of_models {π : K ⟶ (wallSlotPart hk t : SSet.{0})}
    (hπ : Canon.IsWeakEquivalence π)
    (hdef : Canon.IsHomotopic π (wallSlotDataMap hk t h hM hX)) :
    Canon.IsWeakEquivalence (wallSlotReading hk t) := by
  have hid : standardWallSlotMap hk t ≫ wallSlotReading hk t = 𝟙 _ :=
    (wallSlotDataMap_reading hk t _ _ _).trans (Sites.readingMap_singReading _)
  have hread : Canon.IsHomotopic (π ≫ wallSlotReading hk t) (Sites.readingMap R) :=
    (hdef.postcomp (wallSlotReading hk t)).trans (.of_eq (wallSlotDataMap_reading hk t h hM hX))
  have hfinal : Canon.IsHomotopic (π ≫ wallSlotReading hk t ≫ standardWallSlotMap hk t) π :=
    .trans (.of_eq (Category.assoc _ _ _).symm) ((hread.postcomp (standardWallSlotMap hk t)).trans
      ((isHomotopic_wallSlotDataMap hk t h hM hX).symm.trans hdef.symm))
  exact Canon.IsWeakEquivalence.of_comp_comp ((Canon.IsWeakEquivalence.comp_iff_right hπ).1
    (hπ.congr_isHomotopic hfinal.symm)) (hid ▸ Canon.IsWeakEquivalence.id _)

end CobordismProgram.Models
