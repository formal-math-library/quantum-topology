import Canon.Braid.BlackboardClosure
import Canon.ColoredJones.LinkFunction
import Canon.Lemmas.Braid.BlackboardClosure

/-!
# A closure of a braid with the blackboard framing has a coloured Jones function

A framed oriented link in `ℝ³` that is a closure of a braid with the blackboard framing is
isotopic to the closed braid of a braid word with the vertical field.  The components of the
closed braid pass through the starting points of the strands of their cycles, so the quantum
trace of the word, coloured along the components, is a coloured Jones function of the link.
With Alexander's theorem for framed links this gives a coloured Jones function for every framed
link.

Everything here is a helper for proofs and tests; no notion of the library is defined in this
file.
-/

open LaurentPolynomial
open scoped Manifold

namespace ColoredJones

/-- A closed braid whose components start in the slots `f j` passes through the points of all
slots: the component `j` through the points `(m - k, 0, 0)` of the slots `k` in the cycle of the
slot `f j`. -/
theorem exists_apply_eq_of_isClosedBraidFrom {m p : ℕ} {w : List (Fin (m - 1) × Bool)}
    {f : Fin p → Fin m}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}
    (h : Braid.IsClosedBraidFrom w f L) {j : Fin p} {k : Fin m}
    (hjk : (Braid.strandPerm w).SameCycle (f j) k) :
    ∃ t : ℝ, L j t = !₂[(m : ℝ) - k, 0, 0] := by
  obtain ⟨i, hi⟩ := hjk
  have hN : (0 : ℝ) < Function.minimalPeriod (Braid.strandPerm w) (f j) := by
    exact_mod_cast Braid.ClosedBraid.minimalPeriod_pos _ _
  refine ⟨i * (2 * Real.pi) / Function.minimalPeriod (Braid.strandPerm w) (f j), ?_⟩
  have h1 := Braid.ClosedBraid.apply_add_int_mul_two_pi (Braid.strandPerm w)
    (Braid.ClosedBraid.strandPos w) (Braid.ClosedBraid.strandPos_add_two_pi w) i (f j) 0
  have h2 := Braid.ClosedBraid.cyl_add_int_mul_two_pi ((m : ℝ) - (k : ℕ), 0) 0 i
  rw [zero_add] at h1 h2
  rw [h.2 j, mul_div_cancel₀ _ hN.ne', h1, hi, Braid.ClosedBraid.strandPos_zero, h2]
  simp [Braid.ClosedBraid.cyl]

/-- A framed oriented link in `ℝ³` that is a closure of a braid with the blackboard framing has
a coloured Jones function: it is isotopic to the closed braid of a word with the vertical field,
and the quantum trace of the word, with each strand coloured by the variable of the component
that closes its cycle, is a coloured Jones function of the link. -/
theorem exists_isColoredJonesFunction_of_isBlackboardClosure {m p : ℕ} {β : Braid.BraidGroup m}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} (h : Braid.IsBlackboardClosure β L) :
    ∃ J : (Fin p → ℕ) → ℤ[T;T⁻¹], IsColoredJonesFunction L J := by
  obtain ⟨w, K, -, ⟨f, hf⟩, hb, hiso⟩ := h
  choose c hc hcu using hf.1
  refine ⟨fun n => quantumTraceB w fun k => n (c k), m, w, K, c, ⟨f, hf⟩, hb, hiso,
    fun k k' => ⟨fun h => ?_, fun h => hcu k' (c k) ((hc k).trans h)⟩,
    fun k => exists_apply_eq_of_isClosedBraidFrom hf (hc k), fun _ => rfl⟩
  have h1 := hc k
  rw [h] at h1
  exact h1.symm.trans (hc k')

end ColoredJones
