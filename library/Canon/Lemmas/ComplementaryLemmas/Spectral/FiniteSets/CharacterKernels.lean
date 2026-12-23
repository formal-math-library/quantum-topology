import Canon.Lemmas.ComplementaryLemmas.Spectral.BimultiplicativeKernel
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.FreeModules
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.FunctionBiextensions
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The sign character

An additive character `ψ : R → K` of a finite ring gives the function `ψ(xy)` on `R × R`. For the
field with two elements this is `(-1)^(xy)`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonObj SSet Simplicial
open AlgebraicGeometry.Spectral AlgebraicGeometry.Spectral.AlgSpaceContext
open ComplementaryLemmas.NerveMonoids ComplementaryLemmas.Spectral.CategoryStacks
open ComplementaryLemmas.Spectral.BimultiplicativeKernel ComplementaryLemmas.Spectral.FiniteSets.Functions

noncomputable section

namespace ComplementaryLemmas.Spectral.CharacterKernels

variable {D : Type (u + 1)} [Category.{u + 1} D]

section Ring

open FiniteSets

variable (R : Type (u + 1)) [CommRing R]

variable {R}

variable [Finite R] (K : Type (u + 1)) [Field K] (ψ : AddChar R K)

/-- The character `x ↦ (-1)^x` of the field with two elements. -/
def signCharacter : AddChar (ULift.{u + 1} (ZMod 2)) K :=
  (AddChar.zmodChar 2 (neg_one_sq (R := K))).compAddMonoidHom AddEquiv.ulift.toAddMonoidHom

end Ring

end ComplementaryLemmas.Spectral.CharacterKernels
