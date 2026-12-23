/-
First facts on the darts of a combinatorial link diagram, shared by the lemma files on diagrams.
-/
import Canon.Diagram.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Darts of a combinatorial link diagram

The most basic facts on the maps `rot`, `opp` and `edge` of a diagram code `D : Diagram.PD` and on
the count `Diagram.numCycles`, collected in one place so that every lemma file on diagrams can
import them.
-/

namespace Diagram

/-- The number of cycles of a permutation is the cardinality of the quotient by the relation of
lying on the same cycle. -/
theorem numCycles_eq_natCard {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  unfold numCycles
  exact Fintype.card_eq_nat_card

namespace PD

variable (D : PD)

/-- The rotation permutation applied to a dart. -/
theorem rotPerm_apply (d : D.Dart) : D.rotPerm d = D.rot d :=
  rfl

/-- The arc permutation applied to a dart. -/
theorem edgePerm_apply (d : D.Dart) : D.edgePerm d = D.edge d :=
  rfl

/-- The opposite-dart permutation applied to a dart. -/
theorem oppPerm_apply (d : D.Dart) : D.oppPerm d = D.opp d :=
  rfl

/-- The opposite dart is reached by two quarter turns. -/
theorem rot_rot (d : D.Dart) : D.rot (D.rot d) = D.opp d := by
  obtain ⟨c, i⟩ := d
  change (c, i + 1 + 1) = (c, i + 2)
  rw [add_assoc]
  rfl

/-- Passing across a crossing twice returns to the same dart. -/
theorem opp_opp (d : D.Dart) : D.opp (D.opp d) = d := by
  have h : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  exact Prod.ext rfl (h d.2)

/-- The opposite dart at a crossing is a different dart. -/
theorem opp_ne (d : D.Dart) : D.opp d ≠ d := by
  have h : ∀ i : ZMod 4, i + 2 ≠ i := by decide
  intro h'
  exact h d.2 (congrArg Prod.snd h')

/-- A smoothing joins darts of the same crossing. -/
theorem smooth_fst (s : D.State) (d : D.Dart) : (D.smooth s d).1 = d.1 := by
  unfold smooth
  split <;> rfl

end PD

end Diagram
