/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.FurtherNotions.LevelCoordinates
import Canon.FurtherNotions.TwistingClass

/-!
# The twistings transgressed from levels

A level of a compact, simply connected group `G`, a class in `H⁴(BG; ℤ)`, transgresses to
`H³_G(G; ℤ)`, where `G` acts on itself by conjugation.  A twisting with this class is transgressed
from the level.

## Main definitions

* `Supplements.IsTransgressedTwisting`: the twistings transgressed from a level.
-/

noncomputable section

open AlgebraicTopology KTheory LieAlgebra.IsKilling QuantumGroup TopGSpace

namespace Supplements

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] (φ : L →ₗ[ℂ] Matrix n n ℂ) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} {I : J → Type}
  [∀ j, Fintype (I j)] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]

/-- A twisting `τ` of a compact, simply connected group `G` acting on itself by conjugation is
**transgressed from the level `k`**: its class in `H³_G(G; ℤ)` is the transgression of the level in
`H⁴(BG; ℤ)` with the coordinates `k`, one integer for each simple factor
(`Supplements.isTransgressedTwisting_iff_hasTwistingClass`). Every twisting is transgressed from
exactly one level (`Supplements.existsUnique_isTransgressedTwisting`), and every level is that of
a twisting (`Supplements.exists_isTransgressedTwisting`).

See more: freed-remarks-chern-simons p.21
Convention: `G` is simply connected, so that `H⁴(BG; ℤ)` is `ℤ^J` and a level is given by its coordinates `k`; a twisting is known by its class; any model of `EG` will do; the source's shift by a constant twisting is no part of this notion: it is made in the level, `k j + h_j^∨` in place of `k j`. -/
def IsTransgressedTwisting (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (k : J → ℤ) : Prop :=
  ∃ (EG : TopGSpace G) (hEG : IsUniversalFree G EG)
    (lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4),
    HasLevelCoordinates φ H C e EG lam k ∧ HasTwistingClass τ EG (transgression EG hEG 3 lam)

end Supplements
