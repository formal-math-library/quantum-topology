/-
The curves of the handles of an input of the circle with their twists.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ChainTwists
import Canon.Lemmas.BordismPresentation.Generation.Proofs.JunctionJoin
import Canon.Lemmas.BordismPresentation.Generation.Proofs.LongitudeTwist

/-!
# The curves of the handles with realised twists

In the model of an anomaly-free input of the circle the twists about the meridians are realised,
and so are those about the curves of the junctions, each absorbed by a join along that curve.
These joins, one component higher, realise the twists about the longitudes.  So every standard
component carries curves of the handles with realised twists.

## Main results

* `BordismPresentation.Generation.exists_handleCurves_circleInput`: the curves with their twists.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A)

noncomputable section

namespace BordismPresentation.Generation

variable {I : BuildInput}

/-- **The curves of the handles of every standard component, with their twists.** -/
theorem exists_handleCurves_circleInput (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree)
    (g : ℕ) :
    ∃ a b v : ℕ → Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
        (modelOfData.{1, 1, 1, 0} I.data hA).hom (closedComponentSentence g)).carrier,
      IsHandleCurves g a b v ∧
        (∀ i < g, i < 2 → HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (a i)) ∧
        (∀ i < g, HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (b i)) ∧
        ∀ i, i + 1 < g → HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (v i) := by
  obtain ⟨ι, hι, hjoin⟩ := exists_junctionJoins hI hA
  have ht : 0 < collarWidth / 2 := half_pos collarWidth_mem.1
  refine exists_handleCurves_builtModel hA hι ht g
    (fun i hi _ => hasRealisedTwist_componentMeridian hI hA g i hi) (fun i hi => ?_)
    fun i j hij f hf hl hr => ?_
  · obtain ⟨V, hV', hV⟩ := exists_isHandleCurves_axis (g := g + 1) hι ht
      (isSimpleClosedCurve_junctionCurve hι) (isInteriorPoint_junctionCurve hι)
      (crossOnce_glueL_junctionCurve hι) (crossOnce_junctionCurve_glueR hι)
      (disjoint_junctionCurve_legLevel hι _)
    obtain ⟨f, hf, hl, hr, e⟩ := hV' ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
    refine hasRealisedTwist_componentLongitude_of_join hI hι hA hi hV ?_
    rw [show V i = f '' junctionCurve I.mul ι from e]
    exact hjoin (g + 1) _ _ rfl f hf hl hr
  · obtain ⟨-, -, q, -, hq, hqt, -⟩ := hjoin g i j hij f hf hl hr
    exact ⟨q, hqt, hq⟩

end BordismPresentation.Generation
