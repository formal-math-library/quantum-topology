import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Bridge.Proofs.InfinityCat.VertexFibre
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre

/-!
# Fibres of slices are mapping spaces

In a quasicategory the fibre over `x` of the slice over `y` is weakly equivalent to the mapping
space from `x` to `y`.

## Main results

* `InfinityCat.KanExtensions.exists_fibre_toHomSpace`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

variable [Quasicategory C] [Quasicategory D]

omit [Quasicategory D] in
/-- The fibre of the slice over `y` over `x` is weakly equivalent to the mapping space, by a map
whose cylinder is the collapsing one. -/
theorem exists_fibre_toHomSpace (x y : C _⦋0⦌) {σ : (Δ[0] : SSet.{u}) ⟶ C} (hσ : σ = const x) :
    ∃ φ : (vertexFibre (overVertex.forget y) σ : SSet.{u}) ⟶ homSpace C x y,
      (β_ _ _).hom ≫ homSpaceCylinder φ =
        (vertexFibre (overVertex.forget y) σ).ι ▷ Δ[1] ≫ altSliceOver.slimCocone y ∧
      Canon.IsWeakEquivalence φ := by
  subst hσ
  let V := vertexFibre (overVertex.forget y) (const x)
  have hV := isPullback_vertexFibre (overVertex.forget y) (const x)
  let φ : (V : SSet.{u}) ⟶ homSpace C x y := altSliceOver.isPullback_ofHomSpace.lift
    (V.ι ≫ altSliceOver.ofSlim y) (toPt_o _)
    (by rw [Category.assoc, altSliceOver.ofSlim_forget]; exact hV.w)
  have hφ : φ ≫ altSliceOver.ofHomSpace x y = V.ι ≫ altSliceOver.ofSlim y :=
    IsPullback.lift_fst _ _ _ _
  refine ⟨φ, ?_, ?_⟩
  · rw [← altSliceOver.comp_ofHomSpace_cocone, hφ, comp_whiskerRight_assoc,
      altSliceOver.ofSlim_cocone]
  · have := kanComplex_homSpace_of_quasicategory x y
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (Export.isWeakEquivalence_of_isHomotopyEquivalence
        (altSliceOver.isHomotopyEquivalence_fibre_ofSlim hV altSliceOver.isPullback_ofHomSpace φ
          hφ))

variable {f : C ⟶ D}

variable [Quasicategory E]

end InfinityCat.KanExtensions
