import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMap
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMember
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseModelMap

/-!
# The reading of a slot is an equivalence once its families deform to models

At the step of Morse points of one index the standard models over the framings lie in each slot
and read as the framings.  Morse data natural over a simplicial set give a map into the slot which
is homotopic there to the standard models of their framings.  So the reading of the slot is a weak
equivalence as soon as, after a weak equivalence onto the slot, the families deform to Morse data.

## Main definitions

* `CobordismGeneral.Generation.slotDataMap`: natural Morse data as a map into a slot.
* `CobordismGeneral.Generation.standardSlotMap`: the standard models over the framings.

## Main results

* `CobordismGeneral.Generation.isHomotopic_slotDataMap`: data deform to the standard models.
* `CobordismGeneral.Generation.isWeakEquivalence_morseReading_of_models`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub boundary part vertexMap)

variable {n k : ℕ} {d : Index (n + 1)}
  {hG : Tower.IsPartProperty
    (stepPart (IsMorseStepData k : CriticalData (n + 1) → Prop) (CriticalData.IsInFiltration k)
      (morseFormPart n k))}
  (hstep : IsCentredStep
    (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)) (morseStepSub hG))
  (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d) {K : SSet.{0}}

section Data

variable {R : DimensionOne.SimplexReading K (FramingSpace k (n + 1))}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    (X x).IsMorseData (R.read x) fun r ↦ vertexMap t.1 r)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))

/-- Natural Morse data as a map into the new families of their slot. -/
def slotDataMap : K ⟶ (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t :
    SSet.{0}) :=
  SSet.Subcomplex.lift
    (SSet.Subcomplex.lift (dataMap (offLabel t) (fun _ x ↦ (h x).admissible) hX) (by
      rintro L _ ⟨x, rfl⟩
      exact (h x).mem_newPart (ContinuousMap.id _) hstep))
    (by
      rintro L _ ⟨x, rfl⟩
      exact (h x).mem_slotPart (ContinuousMap.id _) hstep)

variable (W : morseStepSub hG ≤ criticalSub fun J ↦ J.IsBeforeBirths k)

/-- Natural Morse data read as their framings. -/
theorem slotDataMap_reading :
    (slotDataMap hstep t h hX ≫
        (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).ι) ≫
      morseReading W hstep d = Sites.readingMap R :=
  comp_morseReading_of_morseData (offLabel t) (fun _ x ↦ (h x).admissible) W hstep R h _
    fun _ _ ↦ rfl

end Data

/-- The standard models over the framings, as families of the slot. -/
def standardSlotMap : framingSimplices k (n + 1) ⟶
    (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t : SSet.{0}) :=
  slotDataMap hstep t (R := Sites.singReading (FramingSpace k (n + 1)))
    (fun _ u ↦ isMorseData_standardMorse (vertexMap_ends t)
      ((Sites.singReading (FramingSpace k (n + 1))).read u))
    (sameAt_standardMorseData (Sites.singReading (FramingSpace k (n + 1))))

/-- **Morse data deform to the standard models** of their framings within the slot. -/
theorem isHomotopic_slotDataMap {R : DimensionOne.SimplexReading K (FramingSpace k (n + 1))}
    {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      (X x).IsMorseData (R.read x) fun r ↦ vertexMap t.1 r)
    (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
      (s : Canon.TopologicalSimplex L'.unop.len),
        (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s)) :
    Canon.IsHomotopic (slotDataMap hstep t h hX)
      (Sites.readingMap R ≫ standardSlotMap hstep t) := by
  have hmem : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L) (b : ℕ)
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
      (straightSweep (offLabel t) h hX).value x w ∈
        (Sub.newPart (W := morseStepSub hG) hstep.mem_of_simplicial d).obj _ := fun L x b w ↦
    (h x).isMorseData_toStandard.mem_newPart (L := op ⦋b⦌) w hstep
  refine (((straightSweep (offLabel t) h hX).lift _ hmem).lift _ fun L x b w ↦
    (h x).isMorseData_toStandard.mem_slotPart (L := op ⦋b⦌) w hstep).isHomotopic
      (fun L x ↦ Subtype.ext (Subtype.ext ?_)) fun L x ↦ Subtype.ext (Subtype.ext ?_)
  · exact (h x).isMorseData_toStandard.admissible.family_congr (h x).admissible (offLabel t)
      (a := L.unop) _ (ContinuousMap.id _) fun s ↦ (h x).sameAt_toStandard_zero s
  · exact (h x).isMorseData_toStandard.admissible.family_congr
      (isMorseData_standardMorse (vertexMap_ends t)
        ((Sites.singReading (FramingSpace k (n + 1))).read
          ((Sites.readingMap R).app L x))).admissible
      (offLabel t) (a := L.unop) _ (ContinuousMap.id _) fun s ↦ (h x).sameAt_toStandard_one
        (DFunLike.congr_fun
          (Equiv.apply_symm_apply ((TopCat.of (FramingSpace k (n + 1))).toSSetObjEquiv L) _) s)

variable (W : morseStepSub hG ≤ criticalSub fun J ↦ J.IsBeforeBirths k)

/-- **The reading of a slot is a weak equivalence** when, after a weak equivalence onto the slot,
the families deform to natural Morse data. -/
theorem isWeakEquivalence_morseReading_of_models {M : SSet.{0}}
    {π : M ⟶ (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t :
      SSet.{0})}
    (hπ : Canon.IsWeakEquivalence π)
    {R : DimensionOne.SimplexReading M (FramingSpace k (n + 1))}
    {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, M.obj L →
      QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
    (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : M.obj L),
      (X x).IsMorseData (R.read x) fun r ↦ vertexMap t.1 r)
    (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : M.obj L)
      (s : Canon.TopologicalSimplex L'.unop.len),
        (X (M.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))
    (hdef : Canon.IsHomotopic π (slotDataMap hstep t h hX)) :
    Canon.IsWeakEquivalence
      ((Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).ι ≫
        morseReading W hstep d) := by
  set i := (Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).ι
  refine hstep.isWeakEquivalence_reading_of_model (isReadable_framingRows k)
    (isCriticalIn_isMorse_of_isNewPoint W) linearIndependent_framingRows_ofJet i
    (standardSlotMap hstep t) ?_ hπ ?_
  · intro L u p hp
    exact (isMorseData_standardMorse (vertexMap_ends t)
      ((Sites.singReading (FramingSpace k (n + 1))).read u)).readAt_of_isNewPoint
        (ContinuousMap.id _) p hp
  · have hread : Canon.IsHomotopic (π ≫ i ≫ morseReading W hstep d) (Sites.readingMap R) :=
      (hdef.postcomp (i ≫ morseReading W hstep d)).trans
        (.of_eq ((Category.assoc _ _ _).symm.trans (slotDataMap_reading hstep t h hX W)))
    have hfinal := (hread.postcomp (standardSlotMap hstep t)).trans
      ((isHomotopic_slotDataMap hstep t h hX).symm.trans hdef.symm)
    simpa only [Category.assoc] using hfinal

end CobordismGeneral.Generation
