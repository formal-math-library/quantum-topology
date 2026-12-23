import Canon.Algebra.Module.GradedModule.Filtration.Decreasing

namespace GradedModule.Widening.BoundedFiltration

open GradedModule

/-- The filtration of the graded `ℤ`-module with `ℤ` in every degree given by `F_p = ℤ` for
`p ≥ -1` and `F_p = 0` for `p < -1`. It is the trivial filtration moved down by one step, so
`F_{-1}` is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
def shifted : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece p _ := if -1 ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The declaration holds at the instance: `shifted` is bounded, with `F_{-2} = 0` and
`F_{-1} = A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem shifted_isBounded : shifted.IsBounded :=
  ⟨⟨-2, fun _ => by simp [shifted]⟩, ⟨-1, fun _ => by simp [shifted]⟩⟩

/-- The dropped assumption fails at the instance: `F_{-1}` of `shifted` is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem not_shifted_piece_neg_one_eq_bot : ¬ ∀ n, shifted.piece (-1) n = ⊥ := by
  intro h
  have h0 := h 0
  simp [shifted] at h0

/-- Under the convention `F_{-1} = 0` every filtration is bounded below at `s = -1`: the standard
regime given back.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem isBoundedBelow_of_piece_neg_one_eq_bot {R : Type*} [CommRing R] {A : ℤ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (F : Filtration R A)
    (h : ∀ n, F.piece (-1) n = ⊥) : F.IsBoundedBelow :=
  ⟨-1, h⟩

/-- The constant filtration `F_p = ℤ` of the graded module with `ℤ` in every degree.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
def constTop : Filtration ℤ (fun _ : ℤ => ℤ) where
  piece _ _ := ⊤
  mono := monotone_const

/-- The predicate is not vacuous without the convention: `constTop` is not bounded below, and
its `F_{-1}` is not `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem not_constTop_isBoundedBelow :
    ¬ constTop.IsBoundedBelow ∧ ¬ ∀ n, constTop.piece (-1) n = ⊥ := by
  refine ⟨?_, fun h => top_ne_bot (h 0)⟩
  rintro ⟨s, hs⟩
  exact top_ne_bot (hs 0)

/-- The standard case: the trivial filtration has `F_{-1} = 0` and is bounded.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem trivial_piece_neg_one_eq_bot_isBounded :
    (∀ n, (Filtration.trivial : Filtration ℤ (fun _ : ℤ => ℤ)).piece (-1) n = ⊥) ∧
      (Filtration.trivial : Filtration ℤ (fun _ : ℤ => ℤ)).IsBounded :=
  ⟨fun _ => by simp [Filtration.trivial],
    ⟨-1, fun _ => by simp [Filtration.trivial]⟩, ⟨0, fun _ => by simp [Filtration.trivial]⟩⟩

/-- The graded module of the instance is not concentrated in one degree: for every `d` there is
a degree `n ≠ d` with `A_n = ℤ` nonzero.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 242.
See more: Stacks Project, Tag 0120.
Catalogue: ht-def-bounded-filtration. -/
theorem not_concentrated : ¬ ∃ d : ℤ, ∀ n : ℤ, n ≠ d → Subsingleton ((fun _ : ℤ => ℤ) n) := by
  rintro ⟨d, hd⟩
  have h := (hd (d + 1) (by omega)).elim (0 : ℤ) 1
  exact zero_ne_one h

end GradedModule.Widening.BoundedFiltration
