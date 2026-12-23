/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.Reduced
import Canon.Lemmas.CharacterVariety.QuadraticWord.SmallCases

/-!
# The skein algebra of the group of a quadratic word is reduced

For every quadratic system, a product of commutators `[a, b]` and squares `c²` that uses each of
finitely many generators exactly once, the skein algebra over `ℂ` of the one-relator group of the
word is reduced.  These groups are the fundamental groups of all closed surfaces, orientable or
not.

On at least four generators the representation scheme is a reduced complete intersection
(`CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord`); on fewer than four generators the
group is trivial, the group of the torus, the group of the Klein bottle, or has an odd number of
generators and then a smooth representation scheme
(`CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord_of_card_lt_four`).

## Main results

* `CharacterVariety.isReduced_groupSkeinAlgebra_quadraticWord_of_isQuadraticSystem`: the skein
  algebra over `ℂ` of the group of a quadratic system is reduced.
-/

namespace CharacterVariety

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The skein algebra over `ℂ` of the group of a quadratic word is reduced**, for every
quadratic system on finitely many generators. -/
theorem isReduced_groupSkeinAlgebra_quadraticWord_of_isQuadraticSystem
    (fs : List (QuadraticFactor α)) (hfs : IsQuadraticSystem fs) :
    IsReduced (GroupSkeinAlgebra ℂ (PresentedGroup {quadraticWord fs})) := by
  rcases lt_or_ge (Fintype.card α) 4 with h4 | h4
  · exact isReduced_groupSkeinAlgebra_quadraticWord_of_card_lt_four fs hfs h4
  · exact isReduced_groupSkeinAlgebra_quadraticWord fs hfs h4

end CharacterVariety
