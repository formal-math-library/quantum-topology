/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Coherent modules over a sheaf of rings

## Main definitions

* `SheafOfModules.IsCoherentSheaf`: coherence of a module over a sheaf of rings.
-/

universe u

open CategoryTheory

namespace SheafOfModules

/-- A left module `M` over a sheaf of rings is coherent if it is locally finitely generated and, for
every open `U`, every locally finitely generated submodule of the restriction of `M` to `U` is
locally finitely presented.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules (draft v6, 2013/2017), Section 3.2; Schnell, Algebraic
D-modules (lecture notes), Definition 10.9 -/
def IsCoherentSheaf {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R) : Prop :=
  M.IsFiniteType ∧ ∀ (U : C) (N : SheafOfModules.{u} (R.over U)) (i : N ⟶ M.over U) [Mono i],
    N.IsFiniteType → N.IsFinitePresentation

end SheafOfModules
