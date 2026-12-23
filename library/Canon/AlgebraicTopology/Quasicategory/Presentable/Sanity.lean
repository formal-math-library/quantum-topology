/-
Tests for Grothendieck toposes.
-/
import Canon.AlgebraicTopology.Quasicategory.Presentable
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.PUnit

/-!
# Tests for Grothendieck toposes
-/

namespace CategoryTheory

open Limits

universe u

/-- Sets form a Grothendieck topos: they are the sheaves on a point with the coarsest topology. -/
theorem isGrothendieckTopos_types : IsGrothendieckTopos (Type u) := by
  refine ⟨Discrete PUnit.{u + 1}, inferInstance, ⊥, ⟨?_⟩⟩
  exact Functor.equiv.symm.trans
    ((Discrete.opposite PUnit.{u + 1}).congrLeft.symm.trans (sheafBotEquivalence (Type u)).symm)

/-- A category without objects is no Grothendieck topos, for a topos has a terminal object. -/
theorem not_isGrothendieckTopos_pempty : ¬ IsGrothendieckTopos (Discrete PEmpty.{u + 1}) :=
  fun ⟨_, _, J, ⟨e⟩⟩ =>
    (e.inverse.obj (Sheaf.terminal J Types.isTerminalPUnit)).as.elim

end CategoryTheory
