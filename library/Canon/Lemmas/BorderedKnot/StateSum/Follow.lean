/-
Following a smoothed oriented row diagram permutes its entering ends.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Climb
import Canon.Lemmas.Diagram.SlicedEnds

/-!
# The walk along a smoothed row diagram

With the crossings in the rows of `S` smoothed, following an oriented closed row diagram is a
permutation of the ends at which strands enter pieces.  The point through which a strand enters a
piece lies on the line `levelOf`; a walk leaves a line downwards only through the row below it, so
the lowest line of a cycle carries a turn.

## Main results

* `BorderedKnot.StateSum.stepPerm`: the walk as a permutation.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced

variable {w : List (List Elementary)} {o : List (List Bool)} {S : Finset ℕ} {j p q : ℕ}
variable {e : Elementary}

/-- An oriented closed row diagram. -/
structure IsRowDiagram (w : List (List Elementary)) (o : List (List Bool)) : Prop where
  sliced : IsSliced w 0 0
  one_turn : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1
  oriented : IsOrientation w o
  ne_nil : w ≠ []

/-- The shape of a row. -/
theorem IsRowDiagram.shape (hd : IsRowDiagram w o) (hj : j < w.length) :
    ∃ q, RowShape w o j (turnAt (layer w j)) (turnPiece (layer w j)) q :=
  RowShape.exists hd.sliced hd.one_turn hd.oriented hj

/-- The line on which the strand through an entering end enters the piece. -/
def levelOf (g : ℕ × Bool × ℕ) : ℕ := if g.2.1 then g.1 else g.1 + 1

/-- The two entering ends of a crossing. -/
theorem RowShape.isEntering_in (h : RowShape w o j p e q) (hc : e.isCross = true) :
    IsEntering w o (inLeft o j p) ∧ IsEntering w o (inRight o j p) := by
  obtain ⟨hx₀, hx₁⟩ := h.cross hc
  have het : e.ends true = 2 ∧ e.ends false = 2 := by
    cases e <;> simp_all [Elementary.isCross, Elementary.ends]
  have htop := h.top
  have hbot : simpleEnds (layer w j) false = p + e.ends false + q := h.bottom_eq.trans h.bottom
  rw [het.1] at htop
  rw [het.2] at hbot
  constructor
  · cases ha : dir o j p
    · simp only [inLeft, ha, Bool.false_eq_true, if_false]
      exact ⟨show p < simpleEnds (layer w j) true by omega,
        show (!dir o j p) = true by simp [ha]⟩
    · simp only [inLeft, ha, if_true]
      exact ⟨show p + 1 < simpleEnds (layer w j) false by omega,
        show dir o (j + 1) (p + 1) = true from hx₁.trans ha⟩
  · cases ha : dir o j (p + 1)
    · simp only [inRight, ha, Bool.false_eq_true, if_false]
      exact ⟨show p + 1 < simpleEnds (layer w j) true by omega,
        show (!dir o j (p + 1)) = true by simp [ha]⟩
    · simp only [inRight, ha, if_true]
      exact ⟨show p < simpleEnds (layer w j) false by omega,
        show dir o (j + 1) p = true from hx₀.trans ha⟩

/-- The row of the two entering ends of a crossing. -/
theorem inLeft_fst (o : List (List Bool)) (j p : ℕ) :
    (inLeft o j p).1 = j ∧ (inRight o j p).1 = j := by
  unfold inLeft inRight
  constructor <;> split_ifs <;> rfl

/-- The exchange at smoothed crossings stays in the row. -/
theorem flipEnd_fst (g : ℕ × Bool × ℕ) : (flipEnd w o S g).1 = g.1 := by
  unfold flipEnd
  split_ifs
  · rw [Equiv.swap_apply_def]
    split_ifs <;> simp [inLeft_fst]
  · rfl

/-- The exchange at smoothed crossings is an involution. -/
theorem flipEnd_flipEnd (g : ℕ × Bool × ℕ) : flipEnd w o S (flipEnd w o S g) = g := by
  rw [flipEnd, flipEnd_fst]
  split_ifs with h
  · rw [flipEnd, if_pos h, Equiv.swap_apply_self]
  · exact flipEnd_of_not _ h

/-- The exchange at smoothed crossings keeps entering ends. -/
theorem IsEntering.flipEnd (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEntering w o g) :
    IsEntering w o (flipEnd w o S g) := by
  rw [StateSum.flipEnd]
  split_ifs with h
  swap
  · exact hg
  obtain ⟨q, hs⟩ := hd.shape (lt_length_of_lt_simpleEnds hg.1)
  obtain ⟨hl, hr⟩ := hs.isEntering_in h.2
  rw [Equiv.swap_apply_def]
  split_ifs
  exacts [hr, hl, hg]

/-- An entering end leads to a leaving one. -/
theorem IsEntering.along_exit (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ}
    (hg : IsEntering w o g) : along o (exit w g) = false := by
  obtain ⟨j, side, a⟩ := g
  obtain ⟨hend, halong⟩ := hg
  obtain ⟨q, h⟩ := hd.shape (lt_length_of_lt_simpleEnds hend)
  set p := turnAt (layer w j)
  set e := turnPiece (layer w j)
  have hval : ∀ j side a, along o (j, side, a) =
      if side then !dir o j a else dir o (j + 1) a := fun j side a => by
    cases side <;> rfl
  have ha : a < p + e.ends side + q := by
    have h₀ : a < simpleEnds (layer w j) side := hend
    cases side
    · rwa [h.bottom_eq, h.bottom] at h₀
    · rwa [h.top] at h₀
  rcases lt_or_ge a p with hap | hap
  · cases side
    · rw [(h.exit_side.1 a hap).2]
      rw [hval] at halong ⊢
      simp_all [h.left a hap]
    · rw [(h.exit_side.1 a hap).1]
      rw [hval] at halong ⊢
      simp_all [h.left a hap]
  rcases le_or_gt (p + e.ends side) a with haq | haq
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + e.ends side + i := ⟨a - (p + e.ends side), by omega⟩
    cases side
    · rw [(h.exit_side.2 i (by omega)).2]
      rw [hval] at halong ⊢
      simp_all [h.right i]
    · rw [(h.exit_side.2 i (by omega)).1]
      rw [hval] at halong ⊢
      simp_all [h.right i]
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + i := ⟨a - p, by omega⟩
    rw [h.exit_turn (by omega)]
    rw [hval] at halong ⊢
    have hne := h.ne_id
    have hi : i < e.ends side := by omega
    have hx := h.cross
    have hM := h.max_turn
    have hm := h.min_turn
    clear_value e
    cases e <;> cases side <;> simp [Elementary.ends] at hi hne <;>
      rcases i with _ | _ | i <;> simp_all [Elementary.through, Elementary.isCross]

/-- Following an oriented diagram leads from entering ends to entering ends. -/
theorem IsEntering.next (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEntering w o g) :
    IsEntering w o (Sliced.next w g) := by
  refine ⟨hg.1.next hd.sliced, ?_⟩
  have h₁ := hg.along_exit hd
  have h₂ := hg.1.exit.isOuter hd.sliced
  rw [Sliced.next]
  revert h₁ h₂
  generalize exit w g = z
  obtain ⟨j, side, a⟩ := z
  intro h₁ h₂
  cases side
  · simp only [along, Sliced.cross, Bool.false_eq_true, if_false] at h₁ ⊢
    simpa using h₁
  · simp only [along, Sliced.cross, if_true, isOuter, decide_eq_false_iff_not] at h₁ h₂ ⊢
    simp only [Bool.false_eq_true, if_false, show j - 1 + 1 = j by omega]
    simpa using h₁

/-- Following a smoothed diagram leads from entering ends to entering ends. -/
theorem IsEntering.stepEnd (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEntering w o g) :
    IsEntering w o (stepEnd w o S g) :=
  (hg.flipEnd hd).next hd

/-- Following a smoothed diagram is injective on the entering ends. -/
theorem IsEntering.stepEnd_inj (hd : IsRowDiagram w o) {g g' : ℕ × Bool × ℕ}
    (hg : IsEntering w o g) (hg' : IsEntering w o g')
    (h : StateSum.stepEnd w o S g = StateSum.stepEnd w o S g') : g = g' := by
  have := (hg.flipEnd hd).1.next_inj hd.sliced (hg'.flipEnd hd).1 h
  rw [← flipEnd_flipEnd (w := w) (o := o) (S := S) g, this, flipEnd_flipEnd]

/-- The entering ends of an oriented diagram. -/
abbrev Entering (w : List (List Elementary)) (o : List (List Bool)) : Type :=
  {g : ℕ × Bool × ℕ // IsEntering w o g}

noncomputable instance : Fintype (Entering w o) :=
  @Fintype.ofFinite _ (Set.Finite.to_subtype ((allEnds w).toFinset.finite_toSet.subset
    fun g hg => by simpa using mem_allEnds_iff_isEnd.2 (hg : IsEntering w o g).1))

/-- **The walk along the smoothed diagram**, as a permutation of the entering ends. -/
noncomputable def stepPerm (hd : IsRowDiagram w o) (S : Finset ℕ) :
    Equiv.Perm (Entering w o) :=
  Equiv.ofBijective (fun g => ⟨stepEnd w o S g.1, g.2.stepEnd hd⟩)
    (Finite.injective_iff_bijective.1 fun g g' h =>
      Subtype.ext (g.2.stepEnd_inj hd g'.2 (congrArg Subtype.val h)))

/-- The walk is the step to the next entering end. -/
theorem stepPerm_val (hd : IsRowDiagram w o) (S : Finset ℕ) (g : Entering w o) :
    (stepPerm hd S g).1 = stepEnd w o S g.1 := rfl

/-- An iterate of the walk is an iterate of the step. -/
theorem stepPerm_iterate_val (hd : IsRowDiagram w o) (S : Finset ℕ) (g : Entering w o) (n : ℕ) :
    ((stepPerm hd S)^[n] g).1 = (stepEnd w o S)^[n] g.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepPerm_val, ih]

/-- A strand that turns back up in a row came from that row. -/
theorem fst_eq_levelOf_stepEnd (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ}
    (hg : IsEntering w o g) (hup : (stepEnd w o S g).2.1 = false) :
    g.1 = levelOf (stepEnd w o S g) := by
  have h := (hg.flipEnd (S := S) hd).1.exit.isOuter hd.sliced
  have hfst : (exit w (flipEnd w o S g)).1 = g.1 := (rfl : (exit w _).1 = _).trans (flipEnd_fst g)
  unfold stepEnd next at hup ⊢
  revert h hfst hup
  generalize exit w (flipEnd w o S g) = z
  obtain ⟨j, side, a⟩ := z
  cases side <;> simp [Sliced.cross, levelOf, isOuter]
  omega

end BorderedKnot.StateSum
