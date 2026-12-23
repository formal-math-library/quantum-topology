import Canon.CobordismGeneral.Generation.Proofs.Models.MorseCritical
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseStandard
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached
import Canon.CobordismGeneral.Generation.Proofs.Steps.ReadingEquivalence

/-!
# Maps given by Morse data, read at their new points

Quadratic data over each simplex of a simplicial set, the same at the parameters of each face,
give a map into the labelled bordisms.  For Morse data whose families are new at the step of their
index, the reading of such a map is the map of the framings.  The standard models of framings read
over a simplicial set are the same at the parameters of faces.

## Main definitions

* `CobordismGeneral.Generation.dataMap`: the map of natural quadratic data.

## Main results

* `CobordismGeneral.Generation.comp_morseReading_of_morseData`: the reading is the framing.
* `CobordismGeneral.Generation.sameAt_standardMorseData`: the standard models are natural.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub)

variable {n c : ℕ} {d : Index (n + 1)} {K : SSet.{0}}
  {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2}
  {D : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (β : Fin (Bridge.toCanonGamma.obj d.1).card)
  (hD : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : K.obj L), (D u).IsAdmissible θ)
  (hnat : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (u : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
      (D (K.map f u)).SameAt s (D u) (Canon.TopologicalSimplex.map f.unop s))

/-- **The map of natural quadratic data**: over each simplex the family of its model. -/
def dataMap : K ⟶ (fieldBord (labelType (n + 1))).obj d where
  app _ := ↾fun u ↦ (hD u).family β (ContinuousMap.id _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun u ↦
    ((hD (K.map f u)).family_congr (hD u) β (ContinuousMap.id _)
        ((ContinuousMap.id _).comp (Canon.TopologicalSimplex.map f.unop))
        fun s ↦ hnat f u s).trans
      ((hD u).family_comp_map β (ContinuousMap.id _) f.unop)

section Reading

variable {W : Sub (fieldBord (labelType (n + 1)))}
  (hW : W ≤ criticalSub fun J ↦ J.IsBeforeBirths c)
  (hstep : IsCentredStep
    (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) c)) W)
  (V : DimensionOne.SimplexReading K (FramingSpace c (n + 1)))
  (hV : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : K.obj L), (D u).IsMorseData (V.read u) θ)
  (j : K ⟶ (Sub.newPart (W := W) hstep.mem_of_simplicial d : SSet.{0}))
  (hj : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (u : K.obj L),
    ((j.app L u).1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) =
      (hD u).family β (ContinuousMap.id _))

include hV hj in
/-- **Families of Morse data read as their framings.** -/
theorem comp_morseReading_of_morseData :
    j ≫ morseReading hW hstep d = Sites.readingMap V := by
  refine hstep.comp_reading (isReadable_framingRows c) (isCriticalIn_isMorse_of_isNewPoint hW)
    linearIndependent_framingRows_ofJet j V fun L u p hp ↦ ?_
  revert p
  rw [hj u]
  intro p hp
  have hp' : ¬ IsCriticalIn (CriticalData.IsInFiltration c) ((hD u).family β (ContinuousMap.id _))
      ⟨p.1, hp.1⟩ := hp.2
  exact (hV u).readAt_centre β (ContinuousMap.id _) p
    (((hV u).not_isCriticalIn_iff β (ContinuousMap.id _) le_rfl ⟨p.1, hp.1⟩).1 hp')

end Reading

variable (V : DimensionOne.SimplexReading K (FramingSpace c (n + 1)))

/-- The standard models are the same at the parameters of faces. -/
theorem sameAt_standardMorseData ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (u : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len) :
    (standardMorse θ (V.read (K.map f u))).SameAt s (standardMorse θ (V.read u))
      (Canon.TopologicalSimplex.map f.unop s) := by
  have e : V.read (K.map f u) s = V.read u (Canon.TopologicalSimplex.map f.unop s) := by
    rw [V.read_map f u]
    rfl
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, ?_, ?_, ?_⟩
  · simp only [standardMorse, standardRows_apply, e]
  · simp only [standardMorse, modelForm_self_apply, e]
  · simp [standardMorse, framingLabel, e]

end CobordismGeneral.Generation
