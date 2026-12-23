import Canon.FockGoncharov.DecorationInvolution.Sanity
import Canon.FockGoncharov.ExtendedAtlas

/-!
# Tests for the `A`-atlas with the charts moved by the involutions of the holes

The charts without a rescaled hole are the charts of the ribbon graphs, the charts rescaled at all
the holes are new; the group permutes the charts and the family is a positive atlas, with at
most as many good positive Laurent polynomials. A flip and a rescaling have the expected
coordinates on the punctured torus and on the sphere with three holes.
-/

namespace FockGoncharov

namespace ExtendedAtlasSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity AtlasSanity

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The charts are the charts of the tests for the atlases. -/
theorem extendedAAtlas_eq_extendedChart : extendedAAtlas Γ = extendedChart Γ := rfl

/-- The charts without a rescaled hole are those of the ribbon graphs. -/
theorem extendedAAtlas_empty (w : List E) : extendedAAtlas Γ (∅, w) = aAtlas Γ w :=
  extendedChart_empty Γ w

/-- A moved chart is reached by the same flips from the rescaled coordinates of `Γ`. -/
theorem extendedAAtlas_eq_aChart (σ : Finset Γ.Hole) (w : List E) :
    extendedAAtlas Γ (σ, w) = aChart Γ (twist Γ σ coord) w :=
  extendedChart_eq Γ (σ, w)

/-- The charts moved at all the holes are not charts of ribbon graphs. -/
theorem extendedAAtlas_univ_ne (w w' : List E) (e : E) :
    extendedAAtlas Γ (Finset.univ, w) e ≠ aAtlas Γ w' e :=
  extendedChart_univ_ne Γ w w' e

/-- The involutions permute the charts. -/
theorem decorationInvolution_extendedAAtlas (σ τ : Finset Γ.Hole) (w : List E) (e : E) :
    decorationInvolution Γ σ (extendedAAtlas Γ (τ, w) e) = extendedAAtlas Γ (symmDiff σ τ, w) e :=
  DecorationInvolutionSanity.decorationInvolution_extendedChart Γ σ τ w e

/-- The family is a positive atlas. -/
theorem isPositiveAtlas_extendedAAtlas : IsPositiveAtlas (extendedAAtlas Γ) :=
  PositiveSpaceSanity.isPositiveAtlas_extendedChart Γ

/-- It has more conditions on a good Laurent polynomial than the atlas of the ribbon graphs. -/
theorem goodPositive_extendedAAtlas_le :
    goodPositive (extendedAAtlas Γ) ≤ goodPositive (aAtlas Γ) := by
  refine le_of_le_of_eq (PositiveSpaceSanity.goodPositive_le_comp
    (isPositiveAtlas_extendedAAtlas Γ) fun w : List E => ((∅ : Finset Γ.Hole), w)) ?_
  exact congrArg goodPositive (funext fun w => extendedAAtlas_empty Γ w)

/-- On the punctured torus a flip gives the Ptolemy value. -/
theorem extendedAAtlas_torus_flip :
    extendedAAtlas torus (∅, [0]) 0 =
      (coord 1 * coord 1 + coord 2 * coord 2) / coord (0 : Fin 3) := by
  rw [extendedAAtlas_empty]
  simp [aAtlas, aChart, aFlip, TrivalentRibbonGraph.IsLoop, torus]

/-- On the punctured torus the moved chart has the coordinates times the square of the horocycle
length. -/
theorem extendedAAtlas_torus_twist (p : torus.Hole) (e : Fin 3) :
    extendedAAtlas torus ({p}, []) e = coord e * horocycleLength torus coord p ^ 2 :=
  extendedChart_torus_twist p e

/-- On the sphere with three holes the chart moved at the hole between two edges takes twice
the third coordinate divided by the other. -/
theorem extendedAAtlas_pants_twist :
    extendedAAtlas pants ({pants.hole (1, false)}, []) 2 = 2 * coord 0 / coord 1 :=
  PositiveSpaceSanity.extendedChart_pants_twist

end ExtendedAtlasSanity

end FockGoncharov
