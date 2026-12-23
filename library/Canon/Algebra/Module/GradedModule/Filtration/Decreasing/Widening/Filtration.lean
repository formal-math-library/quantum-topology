import Canon.Algebra.Module.GradedModule.Filtration.Decreasing

namespace GradedModule.Widening.Filtration

open GradedModule

/-- The filtration of the graded `ℤ`-module with `ℤ` in every degree given by `F_p = ℤ` for
`p ≥ -1` and `F_p = 0` for `p < -1`: an instance of the declaration with `F_{-1} ≠ 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.2.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-filtration. -/
def shifted : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece p _ := if -1 ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The declaration holds at the instance: `shifted` is convergent, with union `F_{-1} = ℤ` and
intersection `F_{-2} = 0` in every degree.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.2.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-filtration. -/
theorem shifted_isConvergent : shifted.IsConvergent := fun _ =>
  ⟨eq_top_iff.2 (le_iSup_of_le (-1) (by simp [shifted])),
    eq_bot_iff.2 (iInf_le_of_le (-2) (by simp [shifted]))⟩

/-- The dropped assumption fails at the instance: `F_{-1}` of `shifted` is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-filtration. -/
theorem not_shifted_piece_neg_one_eq_bot : ¬ ∀ n, shifted.piece (-1) n = ⊥ := by
  intro h
  have h0 := h 0
  simp [shifted] at h0

/-- One instance of the standard case: the trivial filtration has `F_{-1} = 0` and is convergent.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.2.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-filtration. -/
theorem trivial_piece_neg_one_eq_bot_isConvergent :
    (∀ n, (Filtration.trivial : Filtration ℤ (fun _ : ℤ => ℤ)).piece (-1) n = ⊥) ∧
      (Filtration.trivial : Filtration ℤ (fun _ : ℤ => ℤ)).IsConvergent :=
  ⟨fun _ => by simp [Filtration.trivial], fun _ =>
    ⟨eq_top_iff.2 (le_iSup_of_le 0 (by simp [Filtration.trivial])),
      eq_bot_iff.2 (iInf_le_of_le (-1) (by simp [Filtration.trivial]))⟩⟩

/-- The graded module of the instance is not concentrated in one degree: for every `d` there is
a degree `n ≠ d` with `A_n = ℤ` nonzero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 9.2.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-filtration. -/
theorem not_concentrated : ¬ ∃ d : ℤ, ∀ n : ℤ, n ≠ d → Subsingleton ((fun _ : ℤ => ℤ) n) := by
  rintro ⟨d, hd⟩
  have h := (hd (d + 1) (by omega)).elim (0 : ℤ) 1
  exact zero_ne_one h

end GradedModule.Widening.Filtration
