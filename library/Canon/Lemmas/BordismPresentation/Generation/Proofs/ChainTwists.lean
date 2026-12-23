/-
The curves of the handles of a built input with their twists.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionCurve
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistSystem

/-!
# The twists of the chain of a built input

On the standard components of the model of an input of the circle the meridians, the longitudes
and the doubles of the imaginary axis in the junctions are the curves of the handles.  Realised
twists about them give the curves of the handles with realised twists, from which
`BordismPresentation.Generation.isRealised_closedStandard_of_handleCurves` realises every
diffeomorphism between standard surfaces.

## Main results

* `BordismPresentation.Generation.exists_handleCurves_builtModel`: the curves with their twists.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

variable {I : BuildInput} (hA : I.data.IsAnomalyFree)

/-- The curves of the handles of a standard component with their twists: `f` runs over the
inclusions of the junctions of neighbouring handles. -/
theorem exists_handleCurves_builtModel {ι : I.mul.carrier → ℂ}
    (hW : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) {t : ℝ} (ht : 0 < t)
    (g : ℕ)
    (ha : ∀ i < g, i < 2 → HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g
      (componentMeridian (I := I) t g i))
    (hb : ∀ i < g, HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g
      (componentLongitude (I := I) ι g i))
    (hv : ∀ (i j : Fin g), (i : ℕ) + 1 = j → ∀ f : (glue I.mul (BordismB.reverse I.mul)).carrier →
        (valueBordism (fun _ => I.data.obj) (dataHom I.data)
          (closedComponentSentence.{0} g)).carrier,
      IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
        (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)) f →
      (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
        componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p)) →
      (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
        componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) →
      HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (f '' junctionCurve I.mul ι)) :
    ∃ a b v : ℕ → Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
        (modelOfData.{1, 1, 1, 0} I.data hA).hom (closedComponentSentence g)).carrier,
      IsHandleCurves g a b v ∧
        (∀ i < g, i < 2 → HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (a i)) ∧
        (∀ i < g, HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (b i)) ∧
        ∀ i, i + 1 < g → HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g (v i) := by
  obtain ⟨v', hv', h⟩ := exists_isHandleCurves_axis (g := g) hW ht
    (isSimpleClosedCurve_junctionCurve hW) (isInteriorPoint_junctionCurve hW)
    (crossOnce_glueL_junctionCurve hW) (crossOnce_junctionCurve_glueR hW)
    (disjoint_junctionCurve_legLevel hW t)
  refine ⟨_, _, v', h, ha, hb, fun i hi => ?_⟩
  obtain ⟨f, hf, hl, hr, e⟩ := hv' ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  rw [show v' i = f '' junctionCurve I.mul ι from e]
  exact hv ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl f hf hl hr

end BordismPresentation.Generation
