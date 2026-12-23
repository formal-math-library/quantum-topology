import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Varieties over a commutative ring

A scheme over a commutative ring `R` is a variety when it is flat, proper, of finite presentation,
geometrically reduced and geometrically connected.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The five properties of a scheme over a ring that make it a variety. -/
def varietyProperty : Fin 5 → MorphismProperty Scheme.{u}
  | 0 => @Flat
  | 1 => @IsProper
  | 2 => @LocallyOfFinitePresentation
  | 3 => @GeometricallyReduced
  | 4 => @GeometricallyConnected

instance (i : Fin 5) : (varietyProperty.{u} i).RespectsIso :=
  have : (varietyProperty.{u} i).IsStableUnderBaseChange :=
    match i with
    | 0 => inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @Flat)
    | 1 => inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @IsProper)
    | 2 => inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @LocallyOfFinitePresentation)
    | 3 => inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @GeometricallyReduced)
    | 4 => inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @GeometricallyConnected)
  MorphismProperty.IsStableUnderBaseChange.respectsIso

end ComplementaryLemmas.Spectral

end
