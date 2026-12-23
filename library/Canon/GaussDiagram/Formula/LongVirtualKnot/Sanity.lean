import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.GaussDiagram.SubdiagramMap.Sanity
import Canon.GaussDiagram.BasedRealizable
import Canon.GaussDiagram.Formula.Witnesses.SecondOrder
import Canon.Lemmas.GaussDiagram.Formula.CutMoves
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Tests for long virtual knots and their finite type invariants

Examples of the three moves and pairs of diagrams that no move relates, an invariant of long
virtual knots that shows that not all of them are trivial (the odd writhe), and the first
properties of invariants of finite type. A move of cut-open diagrams is a move of the diagrams on
the circle from which they are cut.
-/

namespace BasedGaussDiagram

namespace LongVirtualSanity

open Tests

/-! ### Examples of the moves -/

/-- The subdiagram without arrows. -/
theorem restrict_eq_empty (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (h : S = ∅) : D.restrict S = Tests.empty := by
  subst h
  exact restrict_empty D

/-- A kink of any direction and sign may be inserted into the empty diagram. -/
theorem isMove_oneArrow (b : Bool) (s : ℤˣ) :
    IsReidemeisterMove Tests.empty (oneArrow b s) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (card_isHead (oneArrow b s))
  change (oneArrow b s).heads = {a} at ha
  have hh : (oneArrow b s).isHead a = true :=
    (Finset.mem_filter.1 (ha.ge (Finset.mem_singleton_self a))).2
  refine Or.inl ⟨a, hh, ?_, ?_⟩
  · have h2 : ∀ i : Fin 2, (i : ℕ) + 1 = (![1, 0] : Fin 2 → Fin 2) i ∨
        ((![1, 0] : Fin 2 → Fin 2) i : ℕ) + 1 = i := by decide
    exact h2 a
  · rw [restrict_eq_empty _ (by rw [ha, sdiff_self]; rfl)]

/-- Two arrows with tails `0`, `1` and heads `2`, `3`, of opposite signs: a second move. -/
def bigon : BasedGaussDiagram where
  arrows := 2
  partner := ![3, 2, 1, 0]
  isHead := ![false, false, true, true]
  sign := ![1, -1, -1, 1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The two arrows of opposite signs may be inserted together. -/
theorem isMove_bigon : IsReidemeisterMove Tests.empty bigon := by
  refine Or.inr (Or.inl ⟨(2 : Fin 4), (3 : Fin 4), rfl, rfl, by decide,
    Or.inl rfl, Or.inr rfl, ?_⟩)
  refine (restrict_eq_empty _ ?_).symm
  refine Finset.sdiff_eq_empty_iff_subset.2 fun x hx => ?_
  have hx' := (Finset.mem_filter.1 hx).2
  have h2 : ∀ y : Fin 4, (![false, false, true, true] : Fin 4 → Bool) y = true →
      y ∈ ({2, 3} : Finset (Fin 4)) := by decide
  exact h2 x hx'

/-- Two crossed arrows with neighbouring tails, neighbouring heads and opposite signs. -/
def crossedBigon : BasedGaussDiagram where
  arrows := 2
  partner := ![2, 3, 0, 1]
  isHead := ![false, false, true, true]
  sign := ![1, -1, 1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- Two crossed arrows of opposite signs may be inserted together as well, the version of the
second move with strands of one direction. -/
theorem isMove_crossedBigon : IsReidemeisterMove Tests.empty crossedBigon := by
  refine Or.inr (Or.inl ⟨(2 : Fin 4), (3 : Fin 4), rfl, rfl, by decide,
    Or.inl rfl, Or.inl rfl, ?_⟩)
  refine (restrict_eq_empty _ ?_).symm
  refine Finset.sdiff_eq_empty_iff_subset.2 fun x hx => ?_
  have hx' := (Finset.mem_filter.1 hx).2
  have h2 : ∀ y : Fin 4, (![false, false, true, true] : Fin 4 → Bool) y = true →
      y ∈ ({2, 3} : Finset (Fin 4)) := by decide
  exact h2 x hx'

/-- Two arrows of opposite signs with heads `0`, `1` and tails `2`, `3`: the strand that lies
below comes first on the line. -/
def underBigon : BasedGaussDiagram where
  arrows := 2
  partner := ![3, 2, 1, 0]
  isHead := ![true, true, false, false]
  sign := ![1, -1, -1, 1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The strand of a second move that lies below may come before the one that lies above. -/
theorem isMove_underBigon : IsReidemeisterMove Tests.empty underBigon := by
  refine Or.inr (Or.inl ⟨(0 : Fin 4), (1 : Fin 4), rfl, rfl, by decide,
    Or.inl rfl, Or.inr rfl, ?_⟩)
  refine (restrict_eq_empty _ ?_).symm
  refine Finset.sdiff_eq_empty_iff_subset.2 fun x hx => ?_
  have hx' := (Finset.mem_filter.1 hx).2
  have h2 : ∀ y : Fin 4, (![true, true, false, false] : Fin 4 → Bool) y = true →
      y ∈ ({0, 1} : Finset (Fin 4)) := by decide
  exact h2 x hx'

/-- Three strands crossing pairwise as three lines in the plane: top over middle at the arrow
with ends `0`, `2`, top over bottom at `1`, `5`, middle over bottom at `3`, `4`. -/
def triangle : BasedGaussDiagram where
  arrows := 3
  partner := ![2, 5, 0, 4, 3, 1]
  isHead := ![false, false, true, false, true, true]
  sign := ![1, -1, 1, -1, -1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The three lines after the middle crossing has passed the other two: on every strand the two
crossings are met in the other order. -/
def triangle' : BasedGaussDiagram where
  arrows := 3
  partner := ![4, 3, 5, 1, 0, 2]
  isHead := ![false, false, false, true, true, true]
  sign := ![-1, 1, -1, 1, -1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The two triangles are related by a third move. -/
theorem isMove_triangle : IsReidemeisterMove triangle triangle' := by
  refine Or.inr (Or.inr ⟨(2 : Fin 6), (5 : Fin 6), (4 : Fin 6), -1,
    (by decide : (2 : Fin 6) ≠ 5), (by decide : (2 : Fin 6) ≠ 4), (by decide : (5 : Fin 6) ≠ 4),
    rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩)
  refine ext_of_val rfl ?_ ?_ ?_ <;> decide

/-- Three lines with signs `1`, `1`, `-1` of the crossings top over middle, top over bottom and
middle over bottom: on the top strand the crossing with the bottom comes first, on the middle
strand the crossing with the top, on the bottom strand the crossing with the top. -/
def mixedTriangle : BasedGaussDiagram where
  arrows := 3
  partner := ![4, 2, 1, 5, 0, 3]
  isHead := ![false, false, true, false, true, true]
  sign := ![1, 1, 1, -1, 1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The mixed triangle after the third move: on every strand the two crossings are met in the
other order. -/
def mixedTriangle' : BasedGaussDiagram where
  arrows := 3
  partner := ![3, 5, 4, 0, 2, 1]
  isHead := ![false, false, false, true, true, true]
  sign := ![1, 1, -1, 1, -1, 1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- A third move with two different signs over the bottom strand, in both directions: one reads
the bottom strand forwards, the other backwards. -/
theorem isMove_mixedTriangle :
    IsReidemeisterMove mixedTriangle mixedTriangle' ∧
      IsReidemeisterMove mixedTriangle' mixedTriangle := by
  constructor
  · refine Or.inr (Or.inr ⟨(2 : Fin 6), (4 : Fin 6), (5 : Fin 6), 1,
      (by decide : (2 : Fin 6) ≠ 4), (by decide : (2 : Fin 6) ≠ 5), (by decide : (4 : Fin 6) ≠ 5),
      rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩)
    refine ext_of_val rfl ?_ ?_ ?_ <;> decide
  · refine Or.inr (Or.inr ⟨(3 : Fin 6), (5 : Fin 6), (4 : Fin 6), -1,
      (by decide : (3 : Fin 6) ≠ 5), (by decide : (3 : Fin 6) ≠ 4), (by decide : (5 : Fin 6) ≠ 4),
      rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩)
    refine ext_of_val rfl ?_ ?_ ?_ <;> decide

/-- The braid `σ₁σ₂σ₁` if `s` is `1`, its reflection `σ₂⁻¹σ₁⁻¹σ₂⁻¹` if `s` is `-1`, with the top
strand first on the line and the bottom one last: all three crossings have the sign `s`. -/
def braidTriangle (s : ℤˣ) : BasedGaussDiagram where
  arrows := 3
  partner := ![2, 4, 0, 5, 1, 3]
  isHead := ![false, false, true, false, true, true]
  sign := fun _ => s
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- The braid `σ₂σ₁σ₂` or its reflection `σ₁⁻¹σ₂⁻¹σ₁⁻¹`, read in the same way. -/
def braidTriangle' (s : ℤˣ) : BasedGaussDiagram where
  arrows := 3
  partner := ![5, 3, 4, 1, 2, 0]
  isHead := ![false, false, false, true, true, true]
  sign := fun _ => s
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- The braid relation is a third move, for positive and for negative crossings alike. -/
theorem isMove_braidTriangle (s : ℤˣ) :
    IsReidemeisterMove (braidTriangle s) (braidTriangle' s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  all_goals
    refine Or.inr (Or.inr ⟨(2 : Fin 6), (4 : Fin 6), (5 : Fin 6), 1,
      (by decide : (2 : Fin 6) ≠ 4), (by decide : (2 : Fin 6) ≠ 5), (by decide : (4 : Fin 6) ≠ 5),
      rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩)
    refine ext_of_val rfl ?_ ?_ ?_ <;> decide

/-- The triangle with the sign of the first arrow changed cannot be drawn with three lines, and
admits no third move. -/
def falseTriangle : BasedGaussDiagram where
  arrows := 3
  partner := ![2, 5, 0, 4, 3, 1]
  isHead := ![false, false, true, false, true, true]
  sign := ![-1, -1, -1, -1, -1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- A sign is `1` or `-1`. -/
theorem units_val_eq' (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- No third move applies to the false triangle. -/
theorem not_isOmega3_falseTriangle (D' : BasedGaussDiagram) : ¬ IsOmega3 falseTriangle D' := by
  rintro ⟨a, b, c, o, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
  have key : ∀ a : Fin 6, (![false, false, true, false, true, true] : Fin 6 → Bool) a = true →
      ∀ b : Fin 6, (![false, false, true, false, true, true] : Fin 6 → Bool) b = true →
      ∀ c : Fin 6, (![false, false, true, false, true, true] : Fin 6 → Bool) c = true →
      ∀ o ∈ ({1, -1} : Finset ℤ), ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((((![2, 5, 0, 4, 3, 1] : Fin 6 → Fin 6) b : ℕ) : ℤ) -
          ((![2, 5, 0, 4, 3, 1] : Fin 6 → Fin 6) a : ℕ) = o) ∧
        ((((![2, 5, 0, 4, 3, 1] : Fin 6 → Fin 6) c : ℕ) : ℤ) - (a : ℕ) = o) ∧
        ((c : ℕ) : ℤ) - (b : ℕ) = o) := by decide
  have hsg : ∀ x, falseTriangle.sign x = -1 := by
    change ∀ x : Fin 6, (![-1, -1, -1, -1, -1, -1] : Fin 6 → ℤˣ) x = -1
    decide
  have hu : (o : ℤ) ∈ ({1, -1} : Finset ℤ) := by
    rcases units_val_eq' o with e | e <;> simp [e]
  simp only [hsg, mul_neg, mul_one, neg_neg] at h7 h8
  exact key a h4 b h5 c h6 o hu ⟨h1, h2, h3, h7, h8, h9⟩

/-- A first move adds one arrow. -/
theorem arrows_of_isOmega1 {D D' : BasedGaussDiagram} (h : IsOmega1 D D') :
    D'.arrows = D.arrows + 1 := by
  obtain ⟨a, ha, -, rfl⟩ := h
  rw [restrict_arrows _ Finset.sdiff_subset, Finset.card_sdiff_of_subset (s := {a})
    (t := D'.heads) (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)),
    Finset.card_singleton]
  have h2 := card_isHead D'
  change D'.heads.card = D'.arrows at h2
  have h3 : 0 < D'.heads.card :=
    Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
  omega

/-- A second move adds two arrows. -/
theorem arrows_of_isOmega2 {D D' : BasedGaussDiagram} (h : IsOmega2 D D') :
    D'.arrows = D.arrows + 2 := by
  obtain ⟨a, b, ha, hb, -, hab, -, rfl⟩ := h
  have hne : a ≠ b := by
    rintro rfl
    rcases hab with h | h <;> omega
  have hsub : ({a, b} : Finset (Fin (2 * D'.arrows))) ⊆ D'.heads := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, ha⟩
    · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
  have h2 := card_isHead D'
  change D'.heads.card = D'.arrows at h2
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h3
  rw [restrict_arrows _ Finset.sdiff_subset, Finset.card_sdiff_of_subset hsub,
    Finset.card_pair hne]
  omega

/-- A third move keeps the number of arrows. -/
theorem arrows_of_isOmega3 {D D' : BasedGaussDiagram} (h : IsOmega3 D D') :
    D'.arrows = D.arrows := by
  obtain ⟨a, b, c, o, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  rfl

/-- No move inserts two arrows of equal signs into the empty diagram. -/
theorem not_isMove_crossed (h₀ h₁ : Bool) :
    ¬ IsReidemeisterMove Tests.empty (crossed h₀ h₁) := by
  rintro (h | h | h)
  · exact absurd (arrows_of_isOmega1 h) (by change ¬ (2 = 0 + 1); decide)
  · obtain ⟨a, b, -, -, hs, -⟩ := h
    exact absurd hs (by change ¬ ((1 : ℤˣ) * 1 = -1); decide)
  · exact absurd (arrows_of_isOmega3 h) (by change ¬ (2 = 0); decide)

/-- Two nested arrows: the outer one positive, from the first point to the last, the inner one
negative. -/
def nested : BasedGaussDiagram where
  arrows := 2
  partner := ![3, 2, 1, 0]
  isHead := ![false, false, true, true]
  sign := ![1, -1, -1, 1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- The first and the last point are not neighbours: the outer arrow is no kink. -/
theorem not_isMove_nested :
    ¬ IsReidemeisterMove (oneArrow false (-1)) nested := by
  rintro (⟨a, ha, hn, hD⟩ | h | h)
  · have h2 : ∀ x : Fin 4, (![false, false, true, true] : Fin 4 → Bool) x = true →
        ((x : ℕ) + 1 = ((![3, 2, 1, 0] : Fin 4 → Fin 4) x : ℕ) ∨
          ((![3, 2, 1, 0] : Fin 4 → Fin 4) x : ℕ) + 1 = (x : ℕ)) → x = 2 := by
      decide
    obtain rfl : a = (2 : Fin 4) := h2 a ha hn
    obtain ⟨ι, -, hι, h'⟩ := exists_strictMono_restrict nested (nested.heads \ {(2 : Fin 4)})
    obtain ⟨j, hj⟩ := (hι (3 : Fin 4)).1 (by decide)
    have hs := (h' j).2.2
    rw [hj] at hs
    have : ∀ (E : BasedGaussDiagram) (j : Fin (2 * E.arrows)), E = oneArrow false (-1) →
        E.sign j = -1 := by rintro E j rfl; rfl
    rw [this _ j hD.symm] at hs
    exact absurd hs (by decide)
  · exact absurd (arrows_of_isOmega2 h) (by change ¬ (2 = 1 + 2); decide)
  · exact absurd (arrows_of_isOmega3 h) (by change ¬ (2 = 1); decide)

/-- The false triangle has no move to a diagram with three arrows. -/
theorem not_isMove_falseTriangle (D' : BasedGaussDiagram) (h' : D'.arrows = 3) :
    ¬ IsReidemeisterMove falseTriangle D' := by
  rintro (h | h | h)
  · exact absurd (h'.symm.trans (arrows_of_isOmega1 h)) (by change ¬ (3 = 3 + 1); decide)
  · exact absurd (h'.symm.trans (arrows_of_isOmega2 h)) (by change ¬ (3 = 3 + 2); decide)
  · exact not_isOmega3_falseTriangle D' h

/-- A kink with its head first may be inserted. -/
theorem isMove_oneArrow_head_first : IsReidemeisterMove Tests.empty (oneArrow true 1) :=
  isMove_oneArrow true 1

/-- Two arrows of equal signs are never inserted by a second move. -/
theorem not_isOmega2_crossed (D : BasedGaussDiagram) : ¬ IsOmega2 D (crossed true true) := by
  rintro ⟨a, b, -, -, hs, -⟩
  exact absurd hs (by change ¬ ((1 : ℤˣ) * 1 = -1); decide)

/-- Deleting the outer one of the nested arrows is no first move. -/
theorem not_isOmega1_nested_outer :
    ¬ IsOmega1 (nested.restrict (nested.heads \ {(3 : Fin 4)})) nested := by
  intro h
  have e : nested.restrict (nested.heads \ {(3 : Fin 4)}) = oneArrow false (-1) := by
    refine (eq_restrict_of_strictMono nested _ (oneArrow false (-1)) (![1, 2] : Fin 2 → Fin 4)
      ?_ ?_ ?_).symm
    · intro a b
      revert a b
      decide
    · change ∀ i : Fin 4, (if (![false, false, true, true] : Fin 4 → Bool) i = true then i
          else (![3, 2, 1, 0] : Fin 4 → Fin 4) i) ∈ (Finset.univ.filter fun i : Fin 4 =>
            (![false, false, true, true] : Fin 4 → Bool) i = true) \ {(3 : Fin 4)} ↔
        ∃ j : Fin 2, (![1, 2] : Fin 2 → Fin 4) j = i
      decide
    · change ∀ j : Fin 2, (![1, 2] : Fin 2 → Fin 4) ((![1, 0] : Fin 2 → Fin 2) j) =
          (![3, 2, 1, 0] : Fin 4 → Fin 4) ((![1, 2] : Fin 2 → Fin 4) j) ∧
        (![false, !false] : Fin 2 → Bool) j =
          (![false, false, true, true] : Fin 4 → Bool) ((![1, 2] : Fin 2 → Fin 4) j) ∧
        (-1 : ℤˣ) = (![1, -1, -1, 1] : Fin 4 → ℤˣ) ((![1, 2] : Fin 2 → Fin 4) j)
      decide
  rw [e] at h
  exact not_isMove_nested (Or.inl h)

/-- The outer one of the nested arrows is neither inserted nor deleted by a move: the basepoint
lies between its ends. -/
theorem not_isMove_nested_outer :
    ¬ IsReidemeisterMove (nested.restrict (nested.heads \ {(3 : Fin 4)})) nested := by
  rintro (h | h | h)
  · exact not_isOmega1_nested_outer h
  · have := arrows_of_isOmega2 h
    rw [restrict_arrows _ Finset.sdiff_subset] at this
    exact absurd this (by decide)
  · have := arrows_of_isOmega3 h
    rw [restrict_arrows _ Finset.sdiff_subset] at this
    exact absurd this (by decide)

/-- Three arrows: two of opposite signs with neighbouring heads `1`, `2` and tails `3`, `5` that
are separated by the head of the third. -/
def splitTails : BasedGaussDiagram where
  arrows := 3
  partner := ![4, 3, 5, 1, 0, 2]
  isHead := ![false, true, true, false, true, false]
  sign := ![1, 1, -1, 1, 1, -1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- A second move inserts two arrows with neighbouring tails as well as neighbouring heads. -/
theorem not_isMove_splitTails : ¬ IsReidemeisterMove (oneArrow false 1) splitTails := by
  rintro (h | h | h)
  · exact absurd (arrows_of_isOmega1 h) (by change ¬ (3 = 1 + 1); decide)
  · obtain ⟨a, b, ha, hb, -, -, hn, -⟩ := h
    have key : ∀ x y : Fin 6, (![false, true, true, false, true, false] : Fin 6 → Bool) x = true →
        (![false, true, true, false, true, false] : Fin 6 → Bool) y = true →
        ¬ (((![4, 3, 5, 1, 0, 2] : Fin 6 → Fin 6) x : ℕ) + 1 =
            ((![4, 3, 5, 1, 0, 2] : Fin 6 → Fin 6) y : ℕ) ∨
          ((![4, 3, 5, 1, 0, 2] : Fin 6 → Fin 6) y : ℕ) + 1 =
            ((![4, 3, 5, 1, 0, 2] : Fin 6 → Fin 6) x : ℕ)) := by decide
    exact key a b ha hb hn
  · exact absurd (arrows_of_isOmega3 h) (by change ¬ (3 = 1); decide)

/-! ### The moves on the circle -/

/-- A move that avoids the basepoint is, on the Gauss diagrams from which the two based diagrams
are cut, one virtual Reidemeister move. -/
theorem isVirtualReidemeisterMove_of_isCutOf {D D' : BasedGaussDiagram} {G G' : GaussDiagramB 1}
    (h : IsReidemeisterMove D D') (hG : D.IsCutOf G) (hG' : D'.IsCutOf G') :
    G.IsVirtualReidemeisterMove G' :=
  isVirtualReidemeisterMove_of_cut h hG hG'

/-- On the circle the outer one of the nested arrows is a kink: there the two diagrams that no
move on the line relates differ by one move. -/
theorem exists_cut_of_nested :
    ∃ G G' : GaussDiagramB 1, (oneArrow false (-1)).IsCutOf G ∧ nested.IsCutOf G' ∧
      G.IsVirtualReidemeisterMove G' := by
  refine ⟨⟨1, fun _ => ↑[((0 : Fin 1), false), (0, true)], by decide, by decide, fun _ => -1⟩,
    ⟨2, fun _ => ↑[((0 : Fin 2), false), (1, false), (1, true), (0, true)], by decide, by decide,
      ![1, -1]⟩, ⟨![((0 : Fin 1), false), (0, true)], rfl, fun i => ?_⟩,
    ⟨![((0 : Fin 2), false), (1, false), (1, true), (0, true)], rfl, ?_⟩, ?_⟩
  · change Fin 2 at i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  · intro i
    change Fin 4 at i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  · decide +kernel

/-! ### The odd writhe -/

/-- The odd writhe: the sum of the signs of the arrows with an odd number of points between
their ends. -/
def oddWrithe (D : BasedGaussDiagram) : ℤ :=
  ∑ i ∈ D.heads.filter (fun i : Fin (2 * D.arrows) => Even ((i : ℕ) + D.partner i)), (D.sign i : ℤ)

/-- Deleting arrows whose ends leave an even number of deleted points before every kept point
changes the odd writhe by their contribution alone. -/
theorem oddWrithe_restrict (D : BasedGaussDiagram) (S : Finset (Fin (2 * D.arrows)))
    (hS : S ⊆ D.heads)
    (hev : ∀ x, D.headOf x ∈ S →
      Even ((Finset.univ.filter fun y => D.headOf y ∉ S ∧ y < x).card)) :
    oddWrithe (D.restrict S) = ∑ i ∈ S.filter (fun i : Fin (2 * D.arrows) => Even ((i : ℕ) + D.partner i)),
      (D.sign i : ℤ) := by
  obtain ⟨ι, hι, hrange, h⟩ := exists_strictMono_restrict D S
  have hpos : ∀ j, ((ι j : ℕ) + j) % 2 = 0 := fun j => by
    have hsplit : Finset.univ.filter (fun y => y < ι j) = (Finset.univ.filter (· < j)).image ι ∪
        Finset.univ.filter (fun y => D.headOf y ∉ S ∧ y < ι j) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hy
        by_cases hk : D.headOf y ∈ S
        · obtain ⟨k, rfl⟩ := (hrange y).1 hk
          exact Or.inl ⟨k, hι.lt_iff_lt.1 hy, rfl⟩
        · exact Or.inr ⟨hk, hy⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨-, hy⟩)
        · exact hι hk
        · exact hy
    have hdisj : Disjoint ((Finset.univ.filter (· < j)).image ι)
        (Finset.univ.filter fun y => D.headOf y ∉ S ∧ y < ι j) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hy').2.1 ((hrange _).2 ⟨k, rfl⟩)
    have hcard := congrArg Finset.card hsplit
    have hlt : ∀ {n : ℕ} (k : Fin n), (Finset.univ.filter (· < k)).card = k := fun k =>
      (congrArg Finset.card (by ext; simp)).trans (Fin.card_Iio k)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hι.injective,
      hlt, hlt] at hcard
    obtain ⟨m, hm⟩ := hev (ι j) ((hrange _).2 ⟨j, rfl⟩)
    rw [hm] at hcard
    omega
  refine Finset.sum_bij' (fun j _ => ι j)
    (fun i hi => ((hrange i).1 (by
      have hb := (Finset.mem_filter.1 (hS (Finset.mem_filter.1 hi).1)).2
      rw [headOf, if_pos hb]
      exact (Finset.mem_filter.1 hi).1)).choose) (fun j hj => ?_) (fun i hi => ?_)
    (fun j hj => by generalize_proofs hp; exact hι.injective hp.choose_spec)
    (fun i hi => by generalize_proofs hp; exact hp.choose_spec) (fun j _ => by rw [(h j).2.2])
  · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hb : D.isHead (ι j) = true := (h j).2.1 ▸ (Finset.mem_filter.1 hj1).2
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · have := (hrange (ι j)).2 ⟨j, rfl⟩
      rwa [headOf, if_pos hb] at this
    · rw [← (h j).1]
      have := hpos j
      have := hpos ((D.restrict S).partner j)
      rw [Nat.even_iff] at hj2 ⊢
      omega
  · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    have hb := (Finset.mem_filter.1 (hS hi1)).2
    generalize_proofs hp
    have hs := hp.choose_spec
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [(h _).2.1, hs, hb]
    · have h1 := (h hp.choose).1
      rw [hs] at h1
      have e1 := hpos hp.choose
      have e2 := hpos ((D.restrict S).partner hp.choose)
      rw [hs] at e1
      rw [h1] at e2
      rw [Nat.even_iff] at hi2 ⊢
      omega

/-- Two neighbours lie on the same side of every other point. -/
theorem Neighbours.lt_iff {D : BasedGaussDiagram} {p q x : Fin (2 * D.arrows)}
    (h : D.Neighbours p q) (hp : x ≠ p) (hq : x ≠ q) : p < x ↔ q < x := by
  have := Fin.val_ne_of_ne hp
  have := Fin.val_ne_of_ne hq
  rw [Fin.lt_def, Fin.lt_def]
  rcases h with h | h <;> omega

/-- A head is no tail. -/
theorem head_ne_partner {D : BasedGaussDiagram} {y z : Fin (2 * D.arrows)}
    (hy : D.isHead y = true) (hz : D.isHead z = true) : y ≠ D.partner z := fun h => by
  rw [h, D.isHead_partner, hz] at hy
  exact absurd hy (by simp)

/-- The odd writhe is unchanged by a first move. -/
theorem oddWrithe_eq_of_isOmega1 {D D' : BasedGaussDiagram} (h : IsOmega1 D D') :
    oddWrithe D = oddWrithe D' := by
  obtain ⟨a, ha, hn, rfl⟩ := h
  have hout : ∀ x, D'.headOf x ∈ D'.heads \ {a} ↔ x ≠ a ∧ x ≠ D'.partner a := fun x => by
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨fun hx => ⟨?_, ?_⟩, fun hx => ⟨headOf_mem_heads D' x, ?_⟩⟩
    · rintro rfl
      exact hx.2 (if_pos ha)
    · rintro rfl
      rw [D'.headOf_partner] at hx
      exact hx.2 (if_pos ha)
    · unfold headOf
      split_ifs with hh
      · exact hx.1
      · exact fun h => hx.2 (by rw [← h, D'.partner_partner])
  rw [oddWrithe_restrict D' _ Finset.sdiff_subset fun x hx => ?_, oddWrithe, Finset.sum_filter,
    Finset.sum_filter,
    ← Finset.sum_sdiff (s₁ := {a}) (s₂ := D'.heads)
      (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)),
    Finset.sum_singleton, if_neg, add_zero]
  · rw [Nat.even_iff]
    rcases hn with hn | hn <;> omega
  · obtain ⟨hx1, hx2⟩ := (hout x).1 hx
    rw [show (Finset.univ.filter fun y => D'.headOf y ∉ D'.heads \ {a} ∧ y < x) =
        ({a, D'.partner a} : Finset (Fin (2 * D'.arrows))).filter (· < x) by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, Finset.mem_insert,
        Finset.mem_singleton]
      tauto]
    rw [Finset.card_filter, Finset.sum_pair (partner_ne D' a).symm]
    simp only [Neighbours.lt_iff hn hx1 hx2]
    exact ⟨_, rfl⟩

/-- The odd writhe is unchanged by a second move. -/
theorem oddWrithe_eq_of_isOmega2 {D D' : BasedGaussDiagram} (h : IsOmega2 D D') :
    oddWrithe D = oddWrithe D' := by
  obtain ⟨a, b, ha, hb, hs, hn, hn', rfl⟩ := h
  have hab : a ≠ b := by
    rintro rfl
    rcases hn with h | h <;> omega
  have hsub : ({a, b} : Finset (Fin (2 * D'.arrows))) ⊆ D'.heads := fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, ha⟩
    · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
  have hout : ∀ x, D'.headOf x ∈ D'.heads \ {a, b} ↔
      x ≠ a ∧ x ≠ b ∧ x ≠ D'.partner a ∧ x ≠ D'.partner b := fun x => by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hx => ⟨?_, ?_, ?_, ?_⟩, fun hx => ⟨headOf_mem_heads D' x, ?_, ?_⟩⟩
    · rintro rfl
      exact hx.2.1 (if_pos ha)
    · rintro rfl
      exact hx.2.2 (if_pos hb)
    · rintro rfl
      rw [D'.headOf_partner] at hx
      exact hx.2.1 (if_pos ha)
    · rintro rfl
      rw [D'.headOf_partner] at hx
      exact hx.2.2 (if_pos hb)
    · unfold headOf
      split_ifs
      · exact hx.1
      · exact fun h => hx.2.2.1 (by rw [← h, D'.partner_partner])
    · unfold headOf
      split_ifs
      · exact hx.2.1
      · exact fun h => hx.2.2.2 (by rw [← h, D'.partner_partner])
  rw [oddWrithe_restrict D' _ Finset.sdiff_subset fun x hx => ?_, oddWrithe, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sdiff (s₁ := {a, b}) (s₂ := D'.heads) hsub,
    Finset.sum_pair hab]
  · have hsame : Even (a.val + (D'.partner a).val) ↔ Even (b.val + (D'.partner b).val) := by
      rw [Nat.even_iff, Nat.even_iff]
      rcases hn with h | h <;> rcases hn' with h' | h' <;> omega
    have hsum : (D'.sign a : ℤ) + D'.sign b = 0 := by
      have := congrArg (fun u : ℤˣ => (u : ℤ)) hs
      simp only [Units.val_mul, Units.val_neg, Units.val_one] at this
      rcases units_val_eq' (D'.sign a) with e | e <;> rw [e] at this ⊢ <;> omega
    by_cases he : Even (a.val + (D'.partner a).val)
    · rw [if_pos he, if_pos (hsame.1 he), hsum, add_zero]
    · rw [if_neg he, if_neg (mt hsame.2 he), add_zero, add_zero]
  · obtain ⟨hx1, hx2, hx3, hx4⟩ := (hout x).1 hx
    rw [show (Finset.univ.filter fun y => D'.headOf y ∉ D'.heads \ {a, b} ∧ y < x) =
        ({a, b, D'.partner a, D'.partner b} : Finset (Fin (2 * D'.arrows))).filter (· < x) by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout, Finset.mem_insert,
        Finset.mem_singleton]
      tauto]
    have n1 : a ∉ ({b, D'.partner a, D'.partner b} : Finset (Fin (2 * D'.arrows))) := by
      simp [hab, head_ne_partner ha ha, head_ne_partner ha hb]
    have n2 : b ∉ ({D'.partner a, D'.partner b} : Finset (Fin (2 * D'.arrows))) := by
      simp [head_ne_partner hb ha, head_ne_partner hb hb]
    have n3 : D'.partner a ≠ D'.partner b := fun h => hab (by
      rw [← D'.partner_partner a, h, D'.partner_partner])
    rw [Finset.card_filter, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3]
    simp only [Neighbours.lt_iff hn hx1 hx2, Neighbours.lt_iff hn' hx3 hx4]
    refine ⟨(if b < x then 1 else 0) + (if D'.partner b < x then 1 else 0), ?_⟩
    ring

/-- The odd writhe is unchanged by a third move. -/
theorem oddWrithe_eq_of_isOmega3 {D D' : BasedGaussDiagram} (h : IsOmega3 D D') :
    oddWrithe D = oddWrithe D' := by
  obtain ⟨a, b, c, o, hab, hac, hbc, ha, hb, hc, h1, h2, h3, rfl⟩ := h
  obtain ⟨π, hπ⟩ : ∃ π, π = Equiv.swap (D.partner a) (D.partner b) *
      Equiv.swap a (D.partner c) * Equiv.swap b c := ⟨_, rfl⟩
  rw [← hπ]
  have hinj : ∀ {y z : Fin (2 * D.arrows)}, y ≠ z → D.partner y ≠ D.partner z :=
    fun {y z} hyz h => hyz (by rw [← D.partner_partner y, h, D.partner_partner])
  have happ : ∀ x, π x = Equiv.swap (D.partner a) (D.partner b)
      (Equiv.swap a (D.partner c) (Equiv.swap b c x)) := fun x => by rw [hπ]; rfl
  have ea : π a = D.partner c := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hinj hac.symm) (hinj hbc.symm)]
  have epa : π (D.partner a) = D.partner b := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (head_ne_partner hb ha).symm
      (head_ne_partner hc ha).symm, Equiv.swap_apply_of_ne_of_ne (head_ne_partner ha ha).symm
      (hinj hac), Equiv.swap_apply_left]
  have eb : π b = c := by
    rw [happ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm
      (head_ne_partner hc hc), Equiv.swap_apply_of_ne_of_ne (head_ne_partner hc ha)
      (head_ne_partner hc hb)]
  have epb : π (D.partner b) = D.partner a := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (head_ne_partner hb hb).symm
      (head_ne_partner hc hb).symm, Equiv.swap_apply_of_ne_of_ne (head_ne_partner ha hb).symm
      (hinj hbc), Equiv.swap_apply_right]
  have ec : π c = b := by
    rw [happ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm
      (head_ne_partner hb hc), Equiv.swap_apply_of_ne_of_ne (head_ne_partner hb ha)
      (head_ne_partner hb hb)]
  have epc : π (D.partner c) = a := by
    rw [happ, Equiv.swap_apply_of_ne_of_ne (head_ne_partner hb hc).symm
      (head_ne_partner hc hc).symm, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (head_ne_partner ha ha) (head_ne_partner ha hb)]
  have hfix : ∀ x, D.isHead x = true → x ≠ a → x ≠ b → x ≠ c →
      π x = x ∧ π (D.partner x) = D.partner x := fun x hx e1 e2 e3 => by
    refine ⟨?_, ?_⟩
    · rw [happ, Equiv.swap_apply_of_ne_of_ne e2 e3,
        Equiv.swap_apply_of_ne_of_ne e1 (head_ne_partner hx hc),
        Equiv.swap_apply_of_ne_of_ne (head_ne_partner hx ha) (head_ne_partner hx hb)]
    · rw [happ, Equiv.swap_apply_of_ne_of_ne (head_ne_partner hb hx).symm
        (head_ne_partner hc hx).symm, Equiv.swap_apply_of_ne_of_ne (head_ne_partner ha hx).symm
        (hinj e3), Equiv.swap_apply_of_ne_of_ne (hinj e1) (hinj e2)]
  have hsymm : ∀ x, D.isHead x = true → π.symm x = π x ∧
      π.symm (D.partner x) = π (D.partner x) := fun x hx => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    by_cases e1 : x = a
    · subst e1; rw [ea, epc, epa, epb]; exact ⟨rfl, rfl⟩
    by_cases e2 : x = b
    · subst e2; rw [eb, ec, epb, epa]; exact ⟨rfl, rfl⟩
    by_cases e3 : x = c
    · subst e3; rw [ec, eb, epc, ea]; exact ⟨rfl, rfl⟩
    obtain ⟨f1, f2⟩ := hfix x hx e1 e2 e3
    rw [f1, f1, f2, f2]; exact ⟨rfl, rfl⟩
  have hpar : ∀ x, D.isHead x = true →
      (Even ((π.symm x).val + (π.symm (D.partner x)).val) ↔
        Even (x.val + (D.partner x).val)) := fun x hx => by
    obtain ⟨f1, f2⟩ := hsymm x hx
    rw [f1, f2, Nat.even_iff, Nat.even_iff]
    have u1 := units_val_eq' (o * D.sign a * D.sign c)
    have u2 := units_val_eq' (o * D.sign a * D.sign b)
    have u3 := units_val_eq' o
    rw [← h1] at u1
    rw [← h2] at u2
    rw [← h3] at u3
    by_cases e1 : x = a
    · subst e1; rw [ea, epa]; omega
    by_cases e2 : x = b
    · subst e2; rw [eb, epb]; omega
    by_cases e3 : x = c
    · subst e3; rw [ec, epc]; omega
    obtain ⟨f1, f2⟩ := hfix x hx e1 e2 e3
    rw [f1, f2]
  refine Finset.sum_bij' (fun x _ => π.symm x) (fun i _ => π i) (fun x hx => ?_)
    (fun i hi => ?_) (fun x _ => Equiv.apply_symm_apply _ x)
    (fun i _ => Equiv.symm_apply_apply _ i) (fun x _ => ?_)
  · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    replace hx1 : D.isHead x = true := (Finset.mem_filter.1 hx1).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change D.isHead (π (π.symm x)) = true
      rw [Equiv.apply_symm_apply, hx1]
    · change Even ((π.symm x).val + (π.symm (D.partner (π (π.symm x)))).val)
      rw [Equiv.apply_symm_apply]
      exact (hpar x hx1).2 hx2
  · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    replace hi1 : D.isHead (π i) = true := (Finset.mem_filter.1 hi1).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩, ?_⟩
    refine (hpar _ hi1).1 ?_
    exact (congrArg (fun z : Fin (2 * D.arrows) => Even (z.val + (π.symm (D.partner (π i))).val))
      (π.symm_apply_apply i)).mpr hi2
  · simp only [permute, Equiv.apply_symm_apply]

/-- The odd writhe is unchanged by every move. -/
theorem oddWrithe_eq_of_isMove {D D' : BasedGaussDiagram} (h : IsReidemeisterMove D D') :
    oddWrithe D = oddWrithe D' := by
  rcases h with h | h | h
  · exact oddWrithe_eq_of_isOmega1 h
  · exact oddWrithe_eq_of_isOmega2 h
  · exact oddWrithe_eq_of_isOmega3 h

/-- Two crossed positive arrows have odd writhe `2`. -/
theorem oddWrithe_crossed : oddWrithe (crossed false false) = 2 := by decide

/-- The diagram without arrows has odd writhe `0`. -/
theorem oddWrithe_empty : oddWrithe Tests.empty = 0 := by decide

end LongVirtualSanity

end BasedGaussDiagram

namespace Virtual.VirtualLongKnot.Sanity

open BasedGaussDiagram BasedGaussDiagram.Tests BasedGaussDiagram.LongVirtualSanity

/-- Diagrams related by a move give one long virtual knot. -/
theorem ofDiagram_eq_of_isMove {D D' : BasedGaussDiagram} (h : IsReidemeisterMove D D') :
    ofDiagram D = ofDiagram D' :=
  Quot.sound h

/-- Every long virtual knot has a diagram. -/
theorem ofDiagram_surjective : Function.Surjective ofDiagram :=
  fun x => Quot.exists_rep x

/-- The moves are the only relations: two diagrams give one knot exactly when a chain of moves
in either direction joins them. -/
theorem ofDiagram_eq_iff (D D' : BasedGaussDiagram) :
    ofDiagram D = ofDiagram D' ↔ Relation.EqvGen IsReidemeisterMove D D' :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- A function of diagrams that the moves preserve is a function of long virtual knots. -/
theorem exists_lift_iff {α : Type*} (f : BasedGaussDiagram → α) :
    (∃ v : VirtualLongKnot → α, ∀ D, v (ofDiagram D) = f D) ↔
      ∀ D D', IsReidemeisterMove D D' → f D = f D' :=
  ⟨fun ⟨v, hv⟩ D D' h => by rw [← hv, ← hv, ofDiagram_eq_of_isMove h],
    fun h => ⟨Quot.lift f h, fun _ => rfl⟩⟩

/-- A kink gives the trivial long virtual knot. -/
theorem ofDiagram_oneArrow (b : Bool) (s : ℤˣ) :
    ofDiagram (oneArrow b s) = ofDiagram Tests.empty :=
  (ofDiagram_eq_of_isMove (isMove_oneArrow b s)).symm

/-- The odd writhe of a long virtual knot. -/
def oddWritheInvariant : VirtualLongKnot → ℤ :=
  Quot.lift oddWrithe fun _ _ h => oddWrithe_eq_of_isMove h

/-- Two crossed positive arrows do not give the trivial long virtual knot. -/
theorem ofDiagram_crossed_ne :
    ofDiagram (crossed false false) ≠ ofDiagram Tests.empty := fun h => by
  have := congrArg oddWritheInvariant h
  change oddWrithe (crossed false false) = oddWrithe Tests.empty at this
  rw [oddWrithe_crossed, oddWrithe_empty] at this
  exact absurd this (by decide)

/-- Two crossed arrows give different long virtual knots with both signs positive and with both
signs negative: the class of a diagram remembers the signs. -/
theorem ofDiagram_crossed_sign_ne :
    ofDiagram (crossed false false) ≠
      ofDiagram { crossed false false with sign := fun _ => -1, sign_partner := fun _ => rfl } :=
  fun h => by
  have := congrArg oddWritheInvariant h
  change oddWrithe (crossed false false) =
    oddWrithe { crossed false false with sign := fun _ => -1, sign_partner := fun _ => rfl } at this
  revert this
  decide

variable {A : Type*} [AddCommGroup A]

/-- A constant is of finite type of order at most `0`. -/
theorem isFiniteTypeLE_const (n : ℕ) (a : A) : IsFiniteTypeLE n fun _ => a := by
  intro D S _ hS
  rw [← Finset.sum_smul, Finset.sum_powerset_neg_one_pow_card_of_nonempty
    (Finset.card_pos.1 (by omega)), zero_smul]

/-- An invariant of order at most `n` has order at most every larger number. -/
theorem isFiniteTypeLE_mono {n m : ℕ} (h : n ≤ m) {v : VirtualLongKnot → A}
    (hv : IsFiniteTypeLE n v) : IsFiniteTypeLE m v :=
  fun D S hS hm => hv D S hS (h.trans_lt hm)

/-- An invariant of order at most `0` is constant: arrows may be deleted one at a time. -/
theorem eq_of_isFiniteTypeLE_zero {v : VirtualLongKnot → A} (hv : IsFiniteTypeLE 0 v)
    (D : BasedGaussDiagram) : v (ofDiagram D) = v (ofDiagram Tests.empty) := by
  suffices h : ∀ m (E : BasedGaussDiagram), E.arrows = m →
      v (ofDiagram E) = v (ofDiagram Tests.empty) from h _ D rfl
  intro m
  induction m with
  | zero => exact fun E hE => by rw [eq_empty_of_arrows_eq_zero E hE]
  | succ m ih =>
    intro E hE
    have hc : E.heads.card = m + 1 := (card_isHead E).trans hE
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < E.heads.card by omega)
    have h := hv E {a} (Finset.singleton_subset_iff.2 ha) (by simp)
    rw [show ({a} : Finset _).powerset = {∅, {a}} by
        ext T; simp [Finset.subset_singleton_iff],
      Finset.sum_pair (Finset.singleton_ne_empty a).symm, Finset.sdiff_empty,
      restrict_eq_self _ subset_rfl] at h
    simp only [Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_smul,
      neg_smul, add_neg_eq_zero] at h
    rw [h]
    refine ih _ ?_
    rw [restrict_arrows _ Finset.sdiff_subset, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.2 ha), Finset.card_singleton, hc]
    rfl

/-- The constant `1` is of order at most `0`. -/
theorem isFiniteTypeLE_zero_one : IsFiniteTypeLE 0 fun _ : VirtualLongKnot => (1 : ℤ) :=
  isFiniteTypeLE_const 0 1

/-- The constant `1` is of order at most `1`. -/
theorem isFiniteTypeLE_one_one : IsFiniteTypeLE 1 fun _ : VirtualLongKnot => (1 : ℤ) :=
  isFiniteTypeLE_const 1 1

/-- The odd writhe is not of order at most `0`. -/
theorem not_isFiniteTypeLE_zero_oddWrithe : ¬ IsFiniteTypeLE 0 oddWritheInvariant := fun h => by
  have := eq_of_isFiniteTypeLE_zero h (crossed false false)
  change oddWrithe (crossed false false) = oddWrithe Tests.empty at this
  rw [oddWrithe_crossed, oddWrithe_empty] at this
  exact absurd this (by decide)

/-- The signed count of crossed pairs of arrows is of order at most `2`: with three dashed
arrows, one of them lies outside every pair. -/
theorem isFiniteTypeLE_two_crossedInvariant : IsFiniteTypeLE 2 crossedInvariant := by
  intro D S hS hcard
  simp only [crossedInvariant_ofDiagram, crossedSum_restrict D Finset.sdiff_subset, smul_eq_mul]
  have expand : ∀ T ∈ S.powerset, (∑ x ∈ D.heads \ T, ∑ y ∈ D.heads \ T, D.crossedTerm x y) =
      ∑ x ∈ D.heads, ∑ y ∈ D.heads, if x ∉ T ∧ y ∉ T then D.crossedTerm x y else 0 := fun T _ => by
    simp_rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T <;> simp [hx]
  rw [Finset.sum_congr rfl fun T hT => congrArg ((-1 : ℤ) ^ T.card * ·) (expand T hT)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  have hf : S.powerset.filter (fun T => x ∉ T ∧ y ∉ T) = (S \ {x, y}).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
      Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  rw [hf, ← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty ?_, zero_mul]
  refine Finset.sdiff_nonempty.2 fun hsub => ?_
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- The signed count of crossed pairs is not of order at most `1`. -/
theorem not_isFiniteTypeLE_one_crossedInvariant : ¬ IsFiniteTypeLE 1 crossedInvariant := by
  intro h
  have h2 := h (crossed false true) (crossed false true).heads subset_rfl (by decide)
  simp only [crossedInvariant_ofDiagram, crossedSum_restrict _ Finset.sdiff_subset] at h2
  revert h2
  decide

end Virtual.VirtualLongKnot.Sanity
