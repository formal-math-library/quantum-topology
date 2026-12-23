import Canon.Lemmas.Analysis.UnitaryGroup.Basic

/-!
# One-parameter unitary groups and unitary operators

* `UnitaryGroup.iff_forall_mem_unitary`: a strongly continuous one-parameter unitary group is a
  strongly continuous family of unitary operators with the group law.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- **Reed and Simon's definition**: on a Hilbert space a strongly continuous one-parameter unitary
group is a family of unitary operators `U t` with `U (s + t) = U s * U t` for which every
`t ↦ U t x` is continuous. -/
theorem UnitaryGroup.iff_forall_mem_unitary :
    UnitaryGroup U ↔ (∀ t, U t ∈ unitary (H →L[ℂ] H)) ∧ (∀ s t, U (s + t) = U s * U t) ∧
      ∀ x, Continuous fun t => U t x := by
  refine ⟨fun h => ⟨fun t => ?_, h.map_add, h.continuous⟩, fun ⟨h, h', hc⟩ => ⟨?_, h', fun t x =>
    ContinuousLinearMap.norm_map_of_mem_unitary (h t) x, hc⟩⟩
  · rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h.adjoint_map, ← h.map_add,
      ← h.map_add, neg_add_cancel, add_neg_cancel, h.map_zero]
    exact ⟨rfl, rfl⟩
  · have h₀ := h' 0 0
    rw [add_zero] at h₀
    calc U 0 = star (U 0) * U 0 * U 0 := by rw [(Unitary.mem_iff.1 (h 0)).1, one_mul]
      _ = star (U 0) * U 0 := by rw [mul_assoc, ← h₀]
      _ = 1 := (Unitary.mem_iff.1 (h 0)).1
