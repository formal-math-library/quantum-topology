import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle
import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.ChernCharacter

/-!
# Higgs bundles of semiharmonic and of harmonic type

Let `X` be a scheme with a polarisation over a subfield of `ℂ`. By the nonabelian Hodge theorem the
semistable Higgs bundles on `X` with vanishing rational Chern classes correspond to the
representations of the fundamental group, and the direct sums of stable ones to the semisimple
representations.

## Main definitions

* `AlgebraicGeometry.Scheme.HiggsBundle.IsSemiharmonic`.
* `AlgebraicGeometry.Scheme.HiggsBundle.IsHarmonic`.
-/

namespace AlgebraicGeometry.Scheme.HiggsBundle

variable {X : Scheme.{0}} {H : X.HilbertPolynomialData} [Algebra H.baseField ℂ]

/-- Semiharmonic type (over a point): semistable with vanishing rational Chern classes.
See more: simpson-moduli-ii, p. 17, prose (§6).
Catalogue: rt-def-higgs-bundles-semiharmonic-harmonic-type. -/
def IsSemiharmonic (E : X.HiggsBundle H) : Prop :=
  E.IsSemistable ∧
    ∃ c : RationalChernCharacter H.structureMorphism E.sheaf, ∀ i, 0 < i → c.ch i = 0

/-- Harmonic type: a direct sum of stable Higgs bundles with vanishing rational Chern classes.
See more: simpson-moduli-ii, p. 17, prose (§6).
Catalogue: rt-def-higgs-bundles-semiharmonic-harmonic-type. -/
def IsHarmonic (E : X.HiggsBundle H) : Prop :=
  E.IsDirectSumOf fun F => F.IsStable ∧
    ∃ c : RationalChernCharacter H.structureMorphism F.sheaf, ∀ i, 0 < i → c.ch i = 0

end AlgebraicGeometry.Scheme.HiggsBundle
