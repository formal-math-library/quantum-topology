/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.NUple

/-!
# Steps of cells

The cells of a 3-uple simplicial space with `a` steps in the first, `b` steps in the second and no
step in the third direction.

## Main definitions

* `AdditionalLemmas.CircleCore.steps a b`: the numbers of steps.
* `AdditionalLemmas.CircleCore.columnMap`, `AdditionalLemmas.CircleCore.levelMap`: selected cuts in the first
  and in the second direction.
-/

open CategoryTheory Simplicial HigherCat
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The numbers of steps of a cell with `a` steps in the first and `b` steps in the second
direction. -/
abbrev steps (a b : ℕ) (i : Fin 3) : ℕ :=
  ((consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1)) i).len

/-- Selected cuts in the first direction. -/
def columnMap {a a' : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) (i : Fin 3) :
    Fin (steps a' b i + 1) →o Fin (steps a b i + 1) :=
  ((consFunctor 2).map (α ×ₘ 𝟙 ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) i).toOrderHom

/-- Selected cuts in the second direction. -/
def levelMap (a : ℕ) {b b' : ℕ} (β : ⦋b'⦌ ⟶ ⦋b⦌) (i : Fin 3) :
    Fin (steps a b' i + 1) →o Fin (steps a b i + 1) :=
  ((consFunctor 2).map (𝟙 ⦋a⦌ ×ₘ (consFunctor 1).map (β ×ₘ 𝟙 (zeroIndex 1))) i).toOrderHom

end AdditionalLemmas.CircleCore

end
