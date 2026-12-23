/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Equations
import Mathlib.GroupTheory.PresentedGroup

/-!
# Quadratic words: products of commutators and squares

A *quadratic word* on a set of generators is a product of factors, each of which is the
commutator `[a, b]` of two generators or the square `c²` of a generator, no generator being used
twice.  The one-relator groups of these words are the fundamental groups of the closed surfaces:
the orientable ones when every factor is a commutator, the non-orientable ones otherwise.

## Main definitions

* `CharacterVariety.QuadraticFactor α`: a commutator of two generators or the square of one.
* `CharacterVariety.QuadraticFactor.word`, `CharacterVariety.QuadraticFactor.support`: the word
  of a factor and the generators it uses.
* `CharacterVariety.quadraticWord fs`: the product of the words of a list of factors.
* `CharacterVariety.IsQuadraticSystem fs`: every generator is used exactly once.
-/

namespace CharacterVariety

variable {α : Type*}

/-- A factor of a quadratic word: the commutator of two generators, or the square of one. -/
inductive QuadraticFactor (α : Type*) : Type _
  /-- The commutator `a b a⁻¹ b⁻¹`. -/
  | comm (a b : α) : QuadraticFactor α
  /-- The square `c c`. -/
  | sq (c : α) : QuadraticFactor α

namespace QuadraticFactor

/-- The word of a factor: `a b a⁻¹ b⁻¹` or `c c`. -/
def word : QuadraticFactor α → FreeGroup α
  | comm a b => FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹
  | sq c => FreeGroup.of c * FreeGroup.of c

/-- The generators that a factor uses. -/
def support : QuadraticFactor α → List α
  | comm a b => [a, b]
  | sq c => [c]

end QuadraticFactor

/-- The quadratic word of a list of factors: the product of their words. -/
def quadraticWord (fs : List (QuadraticFactor α)) : FreeGroup α :=
  (fs.map QuadraticFactor.word).prod

/-- The factors use every generator exactly once. -/
def IsQuadraticSystem (fs : List (QuadraticFactor α)) : Prop :=
  (fs.flatMap QuadraticFactor.support).Nodup ∧ ∀ a : α, a ∈ fs.flatMap QuadraticFactor.support

end CharacterVariety
