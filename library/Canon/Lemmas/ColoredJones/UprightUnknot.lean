/-
The coloured Jones function of the round circle with the vertical field.
-/
import Canon.ColoredJones.LinkFunction
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.ColoredJones.OneColour

/-!
# The coloured Jones function of the round unknot

The round circle `t ↦ (cos t, sin t, 0)` with the constant vertical field is the closed braid of
the empty word on one strand with its blackboard framing, the unknot with framing `0`.  Its
coloured Jones function is read off this presentation.

## Main results

* `ColoredJones.isColoredJonesFunction_upright_unknot`: the round circle with the vertical field
  has the coloured Jones function `n ↦ [n]`.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The round circle with the vertical field, the unknot with framing `0`, has the coloured
Jones function `n ↦ [n]`: it is the closed braid of the empty word on one strand, whose quantum
trace at the colour `n` is the quantum integer `[n]`. -/
theorem isColoredJonesFunction_upright_unknot :
    IsColoredJonesFunction (Braid.upright Knot.unknot Braid.isBraided_unknot)
      fun n : Fin 1 → ℕ => QuantumGroup.qInt v (n 0) := by
  obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
  exact ⟨1, [], Braid.upright Knot.unknot Braid.isBraided_unknot, fun _ => 0,
    Braid.ClosedBraid.isClosedBraid_nil_unknot, Braid.isBlackboard_upright _ _,
    Knot.FramedLink.IsotopicB.refl _,
    fun k k' => by
      rw [Subsingleton.elim k k']
      exact iff_of_true rfl (Equiv.Perm.SameCycle.refl _ _),
    fun k => ⟨0, by
      rw [Subsingleton.elim k (f 0)]
      exact Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf 0⟩,
    fun n => (quantumTrace_const_one_nil (n 0)).symm⟩

end ColoredJones
