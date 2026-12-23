import Canon.Braid.ClosureDiagram
import Canon.Diagram.Presents
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.ClosureDiagram.Arcs

/-!
# The closure diagram of a braid word is a diagram of its closed braid

The closure of a braid is described twice: as a link in space, the closed braid of a word
(`Braid.IsClosedBraid`, `Braid.IsClosure`), and as a code of a link diagram
(`Braid.closureDiagram`, `Braid.closureOrientation`). This file proves that the two descriptions
agree: seen from above, the closed braid of a word `w` is a plane diagram
(`Braid.IsClosedBraidFrom.planeDiagram`) whose code is `closureDiagram w`, directed by
`closureOrientation w`.

The darts of the closure diagram are placed on the plane diagram as follows. The strands of the
closed braid are followed turn by turn; the strand through the dart `d` of the `j`-th letter
starts its turn in the slot `Braid.dartSlot w d`, and it passes through the crossing of the
letter at the angle `Braid.ClosedBraid.letterAngle w j`, half way through the letter.

## Main results

* `Braid.IsClosedBraidFrom.isMarking`: the darts of `closureDiagram w` sit on every plane
  diagram that is the vertical projection of a closed braid of `w`, as `Diagram.PD.IsMarking`
  requires.
* `Braid.IsClosedBraid.isDiagramOf`: `closureDiagram w` with `closureOrientation w` is a diagram
  of every closed braid of `w`.
* `Braid.IsClosure.exists_isDiagramOf`, `Braid.IsClosure.exists_isDiagramOfSphere`: a closure of
  a braid has the closure diagram of one of the words of the braid as a diagram, in `ℝ³` and in
  the 3-sphere.
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-! ### The positions of the strands after the first letters of a word -/

/-- The position, after the first `j` letters of the word `w`, of the strand that starts at the
point `k`: the permutation of the strands of the first `j` letters. -/
def posAt (w : List (Fin (n - 1) × Bool)) (j : ℕ) : Equiv.Perm (Fin n) :=
  strandPerm (w.take j)

/-- After all the letters of a word the positions of the strands are given by the permutation
of the word. -/
theorem posAt_length (w : List (Fin (n - 1) × Bool)) : posAt w w.length = strandPerm w := by
  rw [posAt, List.take_length]

/-- One more letter composes the positions of the strands with the transposition of the
letter. -/
theorem posAt_succ (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    posAt w (j.val + 1) = BraidGroup.adjSwap n (w.get j).1 * posAt w j.val := by
  have h : w.take (j.val + 1) = w.take j.val ++ [w.get j] := by
    rw [List.take_add_one, List.getElem?_eq_getElem j.isLt]
    rfl
  rw [posAt, h, strandPerm_append]
  rfl

/-- A letter that does not cross at the position of a strand leaves the strand in place. -/
theorem posAt_succ_val_of_ne (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n)
    (h1 : (posAt w j.val k).val ≠ (w.get j).1.val)
    (h2 : (posAt w j.val k).val ≠ (w.get j).1.val + 1) :
    (posAt w (j.val + 1) k).val = (posAt w j.val k).val := by
  rw [posAt_succ, Equiv.Perm.mul_apply, adjSwap_val_other _ h1 h2]

/-- A letter moves the strand at its left position to its right position. -/
theorem posAt_succ_val_of_left (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n)
    (h : (posAt w j.val k).val = (w.get j).1.val) :
    (posAt w (j.val + 1) k).val = (w.get j).1.val + 1 := by
  rw [posAt_succ, Equiv.Perm.mul_apply, adjSwap_val_left _ h]

/-- A letter moves the strand at its right position to its left position. -/
theorem posAt_succ_val_of_right (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n)
    (h : (posAt w j.val k).val = (w.get j).1.val + 1) :
    (posAt w (j.val + 1) k).val = (w.get j).1.val := by
  rw [posAt_succ, Equiv.Perm.mul_apply, adjSwap_val_right _ h]

/-- A strand stays at the position `q` as long as no letter crosses at `q`. -/
theorem posAt_val_eq_of_forall (w : List (Fin (n - 1) × Bool)) (k : Fin n) {q j₁ j₂ : ℕ}
    (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ w.length) (hq : (posAt w j₁ k).val = q)
    (h : ∀ i : Fin w.length, j₁ ≤ i.val → i.val < j₂ →
      q ≠ (w.get i).1.val ∧ q ≠ (w.get i).1.val + 1) :
    (posAt w j₂ k).val = q := by
  induction j₂ with
  | zero =>
    have : j₁ = 0 := Nat.le_zero.1 h12
    rw [← this]
    exact hq
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h12 with h1 | h1
    · rw [← h1]
      exact hq
    · have hj : j < w.length := hj₂
      have ih' := ih (Nat.lt_succ_iff.1 h1) hj.le
        (fun i hi1 hi2 => h i hi1 (Nat.lt_succ_of_lt hi2))
      have hne := h ⟨j, hj⟩ (Nat.lt_succ_iff.1 h1) (Nat.lt_succ_self j)
      have := posAt_succ_val_of_ne w ⟨j, hj⟩ k (by rw [ih']; exact hne.1) (by rw [ih']; exact hne.2)
      rw [this]
      exact ih'

/-! ### The two strands at the middle of a letter -/

/-- At the middle of a letter the strand at its left position is behind the strand at its right
position if the letter is a generator, and in front of it if the letter is the inverse of a
generator. -/
theorem strand_im_lt_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {k k' : Fin n}
    (hk : (posAt w j.val k).val = (w.get j).1.val)
    (hk' : (posAt w j.val k').val = (w.get j).1.val + 1) :
    (strand w k' (j.val + 1 / 2)).im < (strand w k (j.val + 1 / 2)).im ↔ (w.get j).2 = true := by
  rw [strand_mid_left_im w k j hk, strand_mid_right_im w k' j hk']
  cases (w.get j).2 <;> norm_num

end Braid

open scoped ContDiff

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-! ### Turns and depths -/

/-- Full turns carry a strand to the strand of the slot in which it arrives. -/
theorem strandPos_add_int (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) (q : ℤ) :
    strandPos w k (θ + q * (2 * Real.pi)) = strandPos w ((strandPerm w ^ q) k) θ :=
  apply_add_int_mul_two_pi (strandPerm w) (strandPos w) (strandPos_add_two_pi w) q k θ

/-- At every angle, closed strands of distinct slots lie on distinct strands of the word. -/
theorem lapStrand_injective (w : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    Function.Injective fun k => lapStrand w k θ :=
  (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋).injective

/-- An angle of the first turn contains no full turn. -/
theorem floor_div_two_pi_eq_zero {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
    ⌊θ / (2 * Real.pi)⌋ = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · simpa using div_nonneg h0 hpi.le
  · simpa using (div_lt_one hpi).2 h1

/-- During the first turn the closed strand of a slot lies on the strand of the word that
starts in the slot. -/
theorem lapStrand_of_mem_Ico (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ < 2 * Real.pi) : lapStrand w k θ = k := by
  rw [lapStrand, floor_div_two_pi_eq_zero h0 h1, zpow_zero, Equiv.Perm.one_apply]

/-- During the first turn the depth in the braid is proportional to the angle. -/
theorem lapDepth_of_mem_Ico (w : List (Fin (n - 1) × Bool)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ < 2 * Real.pi) : lapDepth w θ = w.length * (θ / (2 * Real.pi)) := by
  rw [lapDepth, Int.fract, floor_div_two_pi_eq_zero h0 h1]
  simp

/-! ### The angles of the letters -/

/-- The angle, in the first turn, at which the strands are at the middle of the `j`-th letter
of the word. -/
noncomputable def letterAngle (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) : ℝ :=
  2 * Real.pi * ((j.val + 1 / 2) / w.length)

/-- The angle of a letter is positive. -/
theorem letterAngle_pos (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    0 < letterAngle w j := by
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  unfold letterAngle
  positivity

/-- The angle of a letter is less than a full turn. -/
theorem letterAngle_lt (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    letterAngle w j < 2 * Real.pi := by
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val : ℝ) + 1 ≤ w.length := by exact_mod_cast j.isLt
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold letterAngle
  have : ((j.val : ℝ) + 1 / 2) / w.length < 1 := by
    rw [div_lt_one hl]
    linarith
  nlinarith

/-- The angle of the `j`-th letter is the part `(j + 1 / 2) / w.length` of a full turn. -/
theorem letterAngle_div (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (w.length : ℝ) * (letterAngle w j / (2 * Real.pi)) = j.val + 1 / 2 := by
  have hl : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  unfold letterAngle
  field_simp

/-- At the angle of the `j`-th letter the depth in the braid is `j + 1 / 2`, the middle of the
letter. -/
theorem lapDepth_letterAngle (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    lapDepth w (letterAngle w j) = j.val + 1 / 2 := by
  rw [lapDepth_of_mem_Ico w (letterAngle_pos w j).le (letterAngle_lt w j), letterAngle_div]

/-- At the angle of a letter the closed strand of a slot lies on the strand of the word that
starts in the slot. -/
theorem lapStrand_letterAngle (w : List (Fin (n - 1) × Bool)) (k : Fin n) (j : Fin w.length) :
    lapStrand w k (letterAngle w j) = k :=
  lapStrand_of_mem_Ico w k (letterAngle_pos w j).le (letterAngle_lt w j)

/-- The angles of the letters increase along the word. -/
theorem letterAngle_lt_letterAngle (w : List (Fin (n - 1) × Bool)) {j j' : Fin w.length} :
    letterAngle w j < letterAngle w j' ↔ j < j' := by
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold letterAngle
  rw [mul_lt_mul_iff_right₀ hpi, div_lt_div_iff_of_pos_right hl]
  constructor
  · intro h
    have : (j.val : ℝ) < j'.val := by linarith
    exact_mod_cast this
  · intro h
    have : (j.val : ℝ) < j'.val := by exact_mod_cast h
    linarith

/-- Distinct letters have distinct angles. -/
theorem letterAngle_injective (w : List (Fin (n - 1) × Bool)) :
    Function.Injective (letterAngle w) := by
  intro j j' h
  rcases lt_trichotomy j j' with h1 | h1 | h1
  · exact absurd h ((letterAngle_lt_letterAngle w).2 h1).ne
  · exact h1
  · exact absurd h ((letterAngle_lt_letterAngle w).2 h1).ne'

/-- The strands are at the middle of the `j`-th letter only at the angle of that letter, up to
full turns. -/
theorem eq_letterAngle_add_of_lapDepth_eq (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    {θ : ℝ} (h : lapDepth w θ = j.val + 1 / 2) :
    θ = letterAngle w j + ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) := by
  have hl : (w.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h' : θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋ = (j.val + 1 / 2) / w.length := by
    rw [eq_div_iff hl, ← h, lapDepth, Int.fract]
    ring
  have h2 : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by field_simp
  unfold letterAngle
  rw [← h']
  linarith

/-! ### Where two strands of a closed braid are at the same distance from the axis -/

/-- Two distinct strands of the closed braid of a word are at the same distance from the axis
exactly at the middle of a letter that exchanges them. -/
theorem strandPos_fst_eq_iff (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} (hkk' : k ≠ k')
    (θ : ℝ) : (strandPos w k θ).1 = (strandPos w k' θ).1 ↔
      ∃ j : Fin w.length, lapDepth w θ = j.val + 1 / 2 ∧
        (((posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val ∧
            (posAt w j.val (lapStrand w k' θ)).val = (w.get j).1.val + 1) ∨
          ((posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val + 1 ∧
            (posAt w j.val (lapStrand w k' θ)).val = (w.get j).1.val)) := by
  have key := strand_re_eq_iff w (fun h => hkk' (lapStrand_injective w θ h)) (lapDepth w θ)
  constructor
  · intro h
    refine key.1 ?_
    simp only [strandPos_eq_pagePos, pagePos] at h
    linarith
  · intro h
    have h' := key.2 h
    simp only [strandPos_eq_pagePos, pagePos]
    linarith

/-- The strand of the slot `k` is, at the angle `θ`, at the same distance from the axis as
another strand: its point there lies over or under a point of another strand. -/
def IsCrossPt (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) : Prop :=
  ∃ k', k' ≠ k ∧ (strandPos w k' θ).1 = (strandPos w k θ).1

/-- Full turns carry the crossing points of a closed strand to those of the closed strand of
the slot in which it arrives. -/
theorem isCrossPt_add_int (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) (q : ℤ) :
    IsCrossPt w k (θ + q * (2 * Real.pi)) ↔ IsCrossPt w ((strandPerm w ^ q) k) θ := by
  constructor
  · rintro ⟨k', hk', h⟩
    rw [strandPos_add_int, strandPos_add_int] at h
    exact ⟨(strandPerm w ^ q) k', fun h' => hk' ((strandPerm w ^ q).injective h'), h⟩
  · rintro ⟨k', hk', h⟩
    refine ⟨(strandPerm w ^ q).symm k', fun h' => hk' ?_, ?_⟩
    · rw [← h', Equiv.apply_symm_apply]
    · rw [strandPos_add_int, strandPos_add_int, Equiv.apply_symm_apply]
      exact h

/-- The point of a strand of a closed braid lies over or under another strand exactly at the
middle of a letter that crosses at the position of the strand. -/
theorem isCrossPt_iff (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    IsCrossPt w k θ ↔ ∃ j : Fin w.length, lapDepth w θ = j.val + 1 / 2 ∧
      ((posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val ∨
        (posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val + 1) := by
  constructor
  · rintro ⟨k', hk', h⟩
    obtain ⟨j, hj, hj'⟩ := (strandPos_fst_eq_iff w hk' θ).1 h
    refine ⟨j, hj, ?_⟩
    rcases hj' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact Or.inr h2
    · exact Or.inl h2
  · rintro ⟨j, hj, hj'⟩
    have hlt : (w.get j).1.val < n := lt_of_lt_of_le (w.get j).1.isLt (Nat.sub_le n 1)
    have hlt' : (w.get j).1.val + 1 < n := Nat.add_lt_of_lt_sub (w.get j).1.isLt
    -- the slot of the other strand of the letter
    have key : ∀ p : Fin n, p ≠ posAt w j.val (lapStrand w k θ) →
        ∃ k', k' ≠ k ∧ posAt w j.val (lapStrand w k' θ) = p := by
      intro p hp
      refine ⟨(strandPerm w ^ ⌊θ / (2 * Real.pi)⌋).symm ((posAt w j.val).symm p), ?_, ?_⟩
      · intro h
        apply hp
        rw [← h, lapStrand, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [lapStrand, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rcases hj' with h | h
    · obtain ⟨k', hk', hp⟩ := key ⟨(w.get j).1.val + 1, hlt'⟩
        (fun h' => by have := congrArg Fin.val h'; simp only at this; omega)
      refine ⟨k', hk', (strandPos_fst_eq_iff w hk' θ).2 ⟨j, hj, Or.inr ⟨?_, h⟩⟩⟩
      rw [hp]
    · obtain ⟨k', hk', hp⟩ := key ⟨(w.get j).1.val, hlt⟩
        (fun h' => by have := congrArg Fin.val h'; simp only at this; omega)
      refine ⟨k', hk', (strandPos_fst_eq_iff w hk' θ).2 ⟨j, hj, Or.inl ⟨?_, h⟩⟩⟩
      rw [hp]

/-! ### Heights and speeds at a crossing -/

/-- At the middle of a letter the strand at its left position is below the strand at its right
position exactly when the letter is a generator. -/
theorem strandPos_snd_lt_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {k k' : Fin n}
    {θ : ℝ} (hθ : lapDepth w θ = j.val + 1 / 2)
    (hk : (posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val)
    (hk' : (posAt w j.val (lapStrand w k' θ)).val = (w.get j).1.val + 1) :
    (strandPos w k θ).2 < (strandPos w k' θ).2 ↔ (w.get j).2 = true := by
  rw [← strand_im_lt_iff w j hk hk', ← hθ]
  simp only [strandPos_eq_pagePos, pagePos]
  exact neg_lt_neg_iff

/-- Near an angle that is not a multiple of the full turn, a strand of the closed braid follows
one strand of the geometric braid of the word. -/
theorem strandPos_eventuallyEq (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ}
    (hθ : Int.fract (θ / (2 * Real.pi)) ≠ 0) :
    (fun θ' => strandPos w k θ') =ᶠ[nhds θ] fun θ' =>
      pagePos n (strand w (lapStrand w k θ)
        (w.length * (θ' / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set q : ℤ := ⌊θ / (2 * Real.pi)⌋ with hq
  have h1 : (q : ℝ) < θ / (2 * Real.pi) := by
    have := Int.fract_nonneg (θ / (2 * Real.pi))
    have h2 : 0 < Int.fract (θ / (2 * Real.pi)) := lt_of_le_of_ne this (Ne.symm hθ)
    rw [Int.fract] at h2
    linarith
  have h2 : θ / (2 * Real.pi) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hmem : Set.Ioo (2 * Real.pi * q) (2 * Real.pi * (q + 1)) ∈ nhds θ := by
    apply Ioo_mem_nhds
    · rw [lt_div_iff₀ hpi] at h1
      linarith
    · rw [div_lt_iff₀ hpi] at h2
      linarith
  filter_upwards [hmem] with θ' hθ'
  have hfl : ⌊θ' / (2 * Real.pi)⌋ = q := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hpi]
      linarith [hθ'.1]
    · rw [div_lt_iff₀ hpi]
      linarith [hθ'.2]
  simp only [strandPos, lapStrand, Int.fract, hfl, ← hq]

/-- At the middle of a letter the strand at its left position approaches the axis: its distance
from the axis decreases at the rate `w.length / 2`. -/
theorem hasDerivAt_fst_strandPos_left (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    {k : Fin n} {θ : ℝ} (hθ : lapDepth w θ = j.val + 1 / 2)
    (hk : (posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val) :
    HasDerivAt (fun θ' => (strandPos w k θ').1) (-((w.length : ℝ) / 2)) θ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  have hfr : Int.fract (θ / (2 * Real.pi)) ≠ 0 := by
    intro h
    rw [lapDepth, h, mul_zero] at hθ
    have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    linarith
  have hin : HasDerivAt (fun θ' : ℝ => (w.length : ℝ) * (θ' / (2 * Real.pi) -
      ⌊θ / (2 * Real.pi)⌋)) ((w.length : ℝ) * (1 / (2 * Real.pi))) θ :=
    (((hasDerivAt_id θ).div_const (2 * Real.pi)).sub_const _).const_mul _
  have hval : (w.length : ℝ) * (θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) = j.val + 1 / 2 := hθ
  have hout := hasDerivAt_strand_re_left w _ j hk
  rw [← hval] at hout
  have h1 : HasDerivAt (fun θ' : ℝ => (n : ℝ) - (strand w (lapStrand w k θ)
      ((w.length : ℝ) * (θ' / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋))).re)
      (-(Real.pi * ((w.length : ℝ) * (1 / (2 * Real.pi))))) θ :=
    (HasDerivAt.comp θ hout hin).const_sub _
  have h2 : -(Real.pi * ((w.length : ℝ) * (1 / (2 * Real.pi)))) = -((w.length : ℝ) / 2) := by
    field_simp
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [strandPos_eventuallyEq w k hfr] with θ' hθ'
  rw [hθ']
  rfl

/-- At the middle of a letter the strand at its right position moves away from the axis: its
distance from the axis increases at the rate `w.length / 2`. -/
theorem hasDerivAt_fst_strandPos_right (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    {k : Fin n} {θ : ℝ} (hθ : lapDepth w θ = j.val + 1 / 2)
    (hk : (posAt w j.val (lapStrand w k θ)).val = (w.get j).1.val + 1) :
    HasDerivAt (fun θ' => (strandPos w k θ').1) ((w.length : ℝ) / 2) θ := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  have hfr : Int.fract (θ / (2 * Real.pi)) ≠ 0 := by
    intro h
    rw [lapDepth, h, mul_zero] at hθ
    have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    linarith
  have hin : HasDerivAt (fun θ' : ℝ => (w.length : ℝ) * (θ' / (2 * Real.pi) -
      ⌊θ / (2 * Real.pi)⌋)) ((w.length : ℝ) * (1 / (2 * Real.pi))) θ :=
    (((hasDerivAt_id θ).div_const (2 * Real.pi)).sub_const _).const_mul _
  have hval : (w.length : ℝ) * (θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋) = j.val + 1 / 2 := hθ
  have hout := hasDerivAt_strand_re_right w _ j hk
  rw [← hval] at hout
  have h1 : HasDerivAt (fun θ' : ℝ => (n : ℝ) - (strand w (lapStrand w k θ)
      ((w.length : ℝ) * (θ' / (2 * Real.pi) - ⌊θ / (2 * Real.pi)⌋))).re)
      (-(-Real.pi * ((w.length : ℝ) * (1 / (2 * Real.pi))))) θ :=
    (HasDerivAt.comp θ hout hin).const_sub _
  have h2 : -(-Real.pi * ((w.length : ℝ) * (1 / (2 * Real.pi)))) = (w.length : ℝ) / 2 := by
    field_simp
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [strandPos_eventuallyEq w k hfr] with θ' hθ'
  rw [hθ']
  rfl

end ClosedBraid

end Braid

open scoped Manifold ContDiff

open Diagram

namespace Braid

open ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

namespace ClosedBraid

/-- The vertical projection of a point given in cylindrical coordinates. -/
theorem vertProj_cyl (p : ℝ × ℝ) (θ : ℝ) :
    vertProj (cyl p θ) = !₂[p.1 * Real.cos θ, p.1 * Real.sin θ] :=
  rfl

end ClosedBraid

namespace IsClosedBraidFrom

/-- A power of the permutation of the strands by a multiple of the period of a slot fixes the
slot. -/
theorem zpow_minimalPeriod_mul_apply (c : Fin m) (z : ℤ) :
    (strandPerm w ^ ((Function.minimalPeriod (strandPerm w) (f c) : ℤ) * z)) (f c) = f c := by
  rw [zpow_mul, zpow_natCast]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod_apply _ _) z

/-- The point of a closed braid at the parameter `t` of the component `c`, read on the strand
on which it lies `q` turns later. -/
theorem apply_eq (h : IsClosedBraidFrom w f L) (c : Fin m) (t : ℝ) (q : ℤ) :
    L c t = cyl (strandPos w ((strandPerm w ^ q) (f c)) (Function.minimalPeriod (strandPerm w) (f c)
        * t - q * (2 * Real.pi)))
      (Function.minimalPeriod (strandPerm w) (f c) * t - q * (2 * Real.pi)) := by
  have h1 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t = (Function.minimalPeriod
      (strandPerm w) (f c) * t - q * (2 * Real.pi)) + q * (2 * Real.pi) := by ring
  rw [h.2 c t]
  conv_lhs => rw [h1]
  rw [strandPos_add_int, cyl_add_int_mul_two_pi]

/-- Two parameters of a closed braid are the same point of the circles exactly when their angles
differ by full turns that carry the base slot of the one to the base slot of the other. -/
theorem sameParam_iff_exists_zpow (h : IsClosedBraidFrom w f L) (c c' : Fin m) (t t' : ℝ) :
    SameParam c c' t t' ↔ ∃ q : ℤ, (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t -
        Function.minimalPeriod (strandPerm w) (f c') * t' = q * (2 * Real.pi) ∧
      (strandPerm w ^ q) (f c) = f c' := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨(Function.minimalPeriod (strandPerm w) (f c) : ℤ) * k, ?_, zpow_minimalPeriod_mul_apply
        c k⟩
    push_cast
    rw [← mul_sub, hk]
    ring
  · rintro ⟨q, hq, hk⟩
    have hc : c = c' := eq_of_sameCycle_base h.1 ⟨q, hk⟩
    subst hc
    refine ⟨rfl, ?_⟩
    obtain ⟨j, rfl⟩ := minimalPeriod_dvd_of_zpow_apply (strandPerm w) (f c) hk
    refine ⟨j, ?_⟩
    have hd := h.period_pos c
    have : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * (t - t') = Function.minimalPeriod
        (strandPerm w) (f c) * (j * (2 * Real.pi)) := by
      push_cast at hq
      linarith
    exact mul_left_cancel₀ hd.ne' this

/-- Two points of a closed braid have the same vertical projection exactly when their angles
differ by full turns after which their strands are at the same distance from the axis. -/
theorem vertProj_apply_eq_iff (h : IsClosedBraidFrom w f L) (c c' : Fin m) (t t' : ℝ) :
    vertProj (L c t) = vertProj (L c' t') ↔
      ∃ q : ℤ, (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t - Function.minimalPeriod
          (strandPerm w) (f c') * t' = q * (2 * Real.pi) ∧
        (strandPos w ((strandPerm w ^ q) (f c)) (Function.minimalPeriod (strandPerm w) (f c') *
            t')).1 =
          (strandPos w (f c') (Function.minimalPeriod (strandPerm w) (f c') * t')).1 := by
  have hpos : ∀ k θ, 0 < (strandPos w k θ).1 := fun k θ =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)
  rw [h.2 c t, h.2 c' t', vertProj_cyl_eq_iff (hpos _ _) (hpos _ _)]
  constructor
  · rintro ⟨hr, q, hq⟩
    refine ⟨q, hq, ?_⟩
    have h1 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t = Function.minimalPeriod
        (strandPerm w) (f c') * t' + q * (2 * Real.pi) := by linarith
    rw [← hr, h1, strandPos_add_int]
  · rintro ⟨q, hq, hr⟩
    refine ⟨?_, q, hq⟩
    have h1 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t = Function.minimalPeriod
        (strandPerm w) (f c') * t' + q * (2 * Real.pi) := by linarith
    rw [← hr, h1, strandPos_add_int]

/-- The rate of change, along a component of a closed braid, of the distance from the axis. -/
theorem hasDerivAt_fst (c : Fin m) {t θ ρ : ℝ} {q : ℤ}
    (hq : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t = θ + q * (2 * Real.pi))
    (hρ : HasDerivAt (fun θ' => (strandPos w ((strandPerm w ^ q) (f c)) θ').1) ρ θ) :
    HasDerivAt (fun t' : ℝ => (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) *
        t')).1) (ρ * Function.minimalPeriod (strandPerm w) (f c)) t := by
  have h1 : (fun t' : ℝ => (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t')).1)
      = fun t' : ℝ =>
      (strandPos w ((strandPerm w ^ q) (f c)) (Function.minimalPeriod (strandPerm w) (f c) * t' - q
          * (2 * Real.pi))).1 := by
    funext t'
    have h2 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t' = (Function.minimalPeriod
        (strandPerm w) (f c) * t' - q * (2 * Real.pi)) + q * (2 * Real.pi) := by ring
    conv_lhs => rw [h2]
    rw [strandPos_add_int]
  have hin : HasDerivAt (fun t' : ℝ => (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t' - q *
      (2 * Real.pi)) (Function.minimalPeriod (strandPerm w) (f c) : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (Function.minimalPeriod (strandPerm w) (f c) :
        ℝ)).sub_const (q * (2 * Real.pi))
  have hθ : θ = (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t - q * (2 * Real.pi) := by
      linarith
  rw [hθ] at hρ
  rw [h1]
  exact HasDerivAt.comp (h₂ := fun θ' => (strandPos w ((strandPerm w ^ q) (f c)) θ').1) t hρ hin

/-- The determinant of the horizontal velocities of a closed braid at two points with the same
vertical projection, in terms of the rates at which the two strands change their distance from
the axis. -/
theorem planeDet_vertProj_deriv (h : IsClosedBraidFrom w f L) {c c' : Fin m} {t t' θ : ℝ}
    {q q' : ℤ} (hq : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * t = θ + q * (2 * Real.pi))
    (hq' : (Function.minimalPeriod (strandPerm w) (f c') : ℝ) * t' = θ + q' * (2 * Real.pi))
    (hR : (strandPos w ((strandPerm w ^ q) (f c)) θ).1 =
      (strandPos w ((strandPerm w ^ q') (f c')) θ).1) {ρ ρ' : ℝ}
    (hρ : HasDerivAt (fun θ' => (strandPos w ((strandPerm w ^ q) (f c)) θ').1) ρ θ)
    (hρ' : HasDerivAt (fun θ' => (strandPos w ((strandPerm w ^ q') (f c')) θ').1) ρ' θ) :
    planeDet (vertProj (deriv (L c) t)) (vertProj (deriv (L c') t')) =
      (strandPos w ((strandPerm w ^ q') (f c')) θ).1 * (Function.minimalPeriod (strandPerm w) (f c)
          * Function.minimalPeriod (strandPerm w) (f c')) * (ρ - ρ') := by
  have hL : L c = fun t : ℝ => cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) *
      t)) (Function.minimalPeriod (strandPerm w) (f c) * t) :=
    funext fun t => h.2 c t
  have hL' : L c' = fun t : ℝ => cyl (strandPos w (f c') (Function.minimalPeriod (strandPerm w) (f
      c') * t)) (Function.minimalPeriod (strandPerm w) (f c') * t) :=
    funext fun t => h.2 c' t
  have d1 := deriv_cyl_apply (contDiff_strandPos w (f c)) (Function.minimalPeriod (strandPerm w) (f
      c)) t
  have d2 := deriv_cyl_apply (contDiff_strandPos w (f c')) (Function.minimalPeriod (strandPerm w) (f
      c')) t'
  rw [← hL] at d1
  rw [← hL'] at d2
  have a1 : deriv (fun t' : ℝ => (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) *
      t')).1) t = ρ * Function.minimalPeriod (strandPerm w) (f c) :=
    (hasDerivAt_fst c hq hρ).deriv
  have a2 : deriv (fun t : ℝ => (strandPos w (f c') (Function.minimalPeriod (strandPerm w) (f c') *
      t)).1) t' = ρ' * Function.minimalPeriod (strandPerm w) (f c') :=
    (hasDerivAt_fst c' hq' hρ').deriv
  have hr : (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t)).1 =
      (strandPos w ((strandPerm w ^ q') (f c')) θ).1 := by
    rw [hq, strandPos_add_int, hR]
  have hr' : (strandPos w (f c') (Function.minimalPeriod (strandPerm w) (f c') * t')).1 =
      (strandPos w ((strandPerm w ^ q') (f c')) θ).1 := by
    rw [hq', strandPos_add_int]
  have hcos : Real.cos (Function.minimalPeriod (strandPerm w) (f c) * t) = Real.cos θ := by
    rw [hq, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (Function.minimalPeriod (strandPerm w) (f c) * t) = Real.sin θ := by
    rw [hq, Real.sin_add_int_mul_two_pi]
  have hcos' : Real.cos (Function.minimalPeriod (strandPerm w) (f c') * t') = Real.cos θ := by
    rw [hq', Real.cos_add_int_mul_two_pi]
  have hsin' : Real.sin (Function.minimalPeriod (strandPerm w) (f c') * t') = Real.sin θ := by
    rw [hq', Real.sin_add_int_mul_two_pi]
  have v0 : ∀ p : EuclideanSpace ℝ (Fin 3), vertProj p 0 = p 0 := fun p => by simp [vertProj]
  have v1 : ∀ p : EuclideanSpace ℝ (Fin 3), vertProj p 1 = p 1 := fun p => by simp [vertProj]
  rw [planeDet, v0, v0, v1, v1, d1.1, d1.2, d2.1, d2.2, a1, a2, hr, hr', hcos, hsin, hcos', hsin']
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination ((strandPos w ((strandPerm w ^ q') (f c')) θ).1 * (Function.minimalPeriod
      (strandPerm w) (f c) * Function.minimalPeriod (strandPerm w) (f c')) *
    (ρ - ρ')) * hcs

/-! ### The points of the strands as points of the components -/

/-- Every slot is reached from the base slot of its component after some number of full
turns. -/
theorem exists_turn (h : IsClosedBraidFrom w f L) (k : Fin n) :
    ∃ (c : Fin m) (r : ℕ), (strandPerm w ^ r) (f c) = k := by
  obtain ⟨c, hc, -⟩ := h.1 k
  obtain ⟨r, hr⟩ := hc.exists_nat_pow_eq
  exact ⟨c, r, hr⟩

/-- The component of a closed braid on which the strand of the slot `k` lies. -/
noncomputable def baseOf (h : IsClosedBraidFrom w f L) (k : Fin n) : Fin m :=
  (h.exists_turn k).choose

/-- The number of full turns after which the component of the slot `k` passes through this
slot. -/
noncomputable def turnOf (h : IsClosedBraidFrom w f L) (k : Fin n) : ℕ :=
  (h.exists_turn k).choose_spec.choose

/-- The slot `k` is reached from the base slot of its component after `turnOf k` turns. -/
theorem pow_turnOf (h : IsClosedBraidFrom w f L) (k : Fin n) :
    (strandPerm w ^ h.turnOf k) (f (h.baseOf k)) = k :=
  (h.exists_turn k).choose_spec.choose_spec

/-- The slot `k` is reached from the base slot of its component after `turnOf k` turns, the
number of turns being read as an integer. -/
theorem zpow_turnOf (h : IsClosedBraidFrom w f L) (k : Fin n) :
    (strandPerm w ^ (h.turnOf k : ℤ)) (f (h.baseOf k)) = k := by
  rw [zpow_natCast]
  exact h.pow_turnOf k

/-- The parameter, on its component, of the point of the strand of the slot `k` at the angle
`θ`. -/
noncomputable def paramOf (h : IsClosedBraidFrom w f L) (k : Fin n) (θ : ℝ) : ℝ :=
  (θ + h.turnOf k * (2 * Real.pi)) / Function.minimalPeriod (strandPerm w) (f (h.baseOf k))

/-- At the parameter `paramOf k θ` the component of the slot `k` is at the angle `θ` of its
turn number `turnOf k`. -/
theorem mul_paramOf (h : IsClosedBraidFrom w f L) (k : Fin n) (θ : ℝ) :
    (Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) : ℝ) * h.paramOf k θ = θ + h.turnOf k *
        (2 * Real.pi) := by
  have := (h.period_pos (h.baseOf k)).ne'
  rw [paramOf]
  field_simp

/-- A step `x` of the parameter is a step of `x` times the period of the component in the
angle. -/
theorem paramOf_add (h : IsClosedBraidFrom w f L) (k : Fin n) (θ x : ℝ) :
    h.paramOf k θ + x = h.paramOf k (θ + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)))
        := by
  have := (h.period_pos (h.baseOf k)).ne'
  rw [paramOf, paramOf]
  field_simp
  ring

/-- The point of a closed braid at the parameter of a point of a strand is that point. -/
theorem apply_paramOf (h : IsClosedBraidFrom w f L) (k : Fin n) (θ : ℝ) :
    L (h.baseOf k) (h.paramOf k θ) = cyl (strandPos w k θ) θ := by
  have h1 : (Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) : ℝ) * h.paramOf k θ - (h.turnOf
      k : ℤ) * (2 * Real.pi) = θ := by
    rw [h.mul_paramOf]
    push_cast
    ring
  rw [h.apply_eq (h.baseOf k) (h.paramOf k θ) (h.turnOf k), h1, h.zpow_turnOf]

/-- Points of strands that differ by full turns have the same parameter point. -/
theorem sameParam_paramOf (h : IsClosedBraidFrom w f L) {k k' : Fin n} {θ θ' : ℝ} (q : ℤ)
    (hk : (strandPerm w ^ q) k = k') (hθ : θ = θ' + q * (2 * Real.pi)) :
    SameParam (h.baseOf k) (h.baseOf k') (h.paramOf k θ) (h.paramOf k' θ') := by
  rw [h.sameParam_iff_exists_zpow]
  refine ⟨-(h.turnOf k' : ℤ) + (q + h.turnOf k), ?_, ?_⟩
  · rw [h.mul_paramOf, h.mul_paramOf, hθ]
    push_cast
    ring
  · rw [zpow_add, zpow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.zpow_turnOf, hk,
      zpow_neg, Equiv.Perm.inv_eq_iff_eq, h.zpow_turnOf]

/-- Points of distinct strands at the same angle have distinct parameter points. -/
theorem not_sameParam_paramOf (h : IsClosedBraidFrom w f L) {k k' : Fin n} (hkk' : k ≠ k')
    (θ : ℝ) : ¬ SameParam (h.baseOf k) (h.baseOf k') (h.paramOf k θ) (h.paramOf k' θ) := by
  rw [h.sameParam_iff_exists_zpow]
  rintro ⟨q, hq, hk⟩
  rw [h.mul_paramOf, h.mul_paramOf] at hq
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hq' : ((h.turnOf k : ℤ) - (h.turnOf k' : ℤ) : ℤ) = q := by
    have : ((h.turnOf k : ℝ) - h.turnOf k') * (2 * Real.pi) = q * (2 * Real.pi) := by linarith
    have := mul_right_cancel₀ hpi this
    exact_mod_cast this
  apply hkk'
  have e := h.zpow_turnOf k'
  rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, ← hq'] at e
  have e' : (h.turnOf k' : ℤ) + ((h.turnOf k : ℤ) - h.turnOf k') = h.turnOf k := by ring
  rw [e', h.zpow_turnOf] at e
  exact e

/-! ### The crossings of the diagram of a closed braid -/

/-- The curves of a plane diagram of a closed braid, at the parameter of a point of a strand. -/
theorem diagram_paramOf (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (k : Fin n) (θ : ℝ) :
    D (h.baseOf k) (h.paramOf k θ) = vertProj (cyl (strandPos w k θ) θ) := by
  rw [hD.1, h.apply_paramOf]

/-- A point of a plane diagram of a closed braid is a crossing exactly when the strand through
it is, at its angle, at the same distance from the axis as another strand. -/
theorem mem_crossings_iff (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (c : Fin m) (t : ℝ) :
    D c t ∈ D.crossings ↔ IsCrossPt w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t) := by
  constructor
  · rintro ⟨i, j, s, u, hi, hj, hne⟩
    -- one of the two branches is not the branch through `(c, t)`
    have key : ∀ (i : Fin m) (s : ℝ), D i s = D c t → ¬ SameParam i c s t →
        IsCrossPt w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t) := by
      intro i s hi hne
      rw [hD.1, hD.1] at hi
      obtain ⟨q, hq, hR⟩ := (h.vertProj_apply_eq_iff i c s t).1 hi
      exact ⟨(strandPerm w ^ q) (f i),
        fun hk => hne ((h.sameParam_iff_exists_zpow i c s t).2 ⟨q, hq, hk⟩), hR⟩
    by_cases h1 : SameParam i c s t
    · exact key j u hj fun h2 => hne (h1.trans h2.symm)
    · exact key i s hi h1
  · rintro ⟨k', hk', hR⟩
    have e1 : D (h.baseOf k') (h.paramOf k' (Function.minimalPeriod (strandPerm w) (f c) * t)) = D c
        t := by
      rw [h.diagram_paramOf hD, hD.1, h.2 c t, vertProj_cyl, vertProj_cyl, hR]
    refine ⟨h.baseOf k', c, h.paramOf k' (Function.minimalPeriod (strandPerm w) (f c) * t), t, e1,
        rfl, ?_⟩
    rw [h.sameParam_iff_exists_zpow]
    rintro ⟨q, hq, hk⟩
    rw [h.mul_paramOf] at hq
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hq' : ((h.turnOf k' : ℤ) : ℤ) = q := by
      have : (h.turnOf k' : ℝ) * (2 * Real.pi) = q * (2 * Real.pi) := by linarith
      have := mul_right_cancel₀ hpi this
      exact_mod_cast this
    rw [← hq', h.zpow_turnOf] at hk
    exact hk' hk

/-- The point of a strand of a closed braid is a crossing of a plane diagram of the closed braid
exactly when the strand is there at the same distance from the axis as another strand. -/
theorem paramOf_mem_crossings_iff (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (k : Fin n) (θ : ℝ) :
    D (h.baseOf k) (h.paramOf k θ) ∈ D.crossings ↔ IsCrossPt w k θ := by
  rw [h.mem_crossings_iff hD, h.mul_paramOf]
  have := isCrossPt_add_int w (f (h.baseOf k)) θ (h.turnOf k)
  rw [h.zpow_turnOf] at this
  simpa using this

/-- The determinant of the tangent vectors of a plane diagram of a closed braid at the points of
two strands that are at the same distance from the axis. -/
theorem planeDet_deriv_paramOf (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) {k k' : Fin n} {θ : ℝ}
    (hR : (strandPos w k θ).1 = (strandPos w k' θ).1) {ρ ρ' : ℝ}
    (hρ : HasDerivAt (fun θ' => (strandPos w k θ').1) ρ θ)
    (hρ' : HasDerivAt (fun θ' => (strandPos w k' θ').1) ρ' θ) :
    planeDet (deriv (D (h.baseOf k)) (h.paramOf k θ))
        (deriv (D (h.baseOf k')) (h.paramOf k' θ)) =
      (strandPos w k' θ).1 * (Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) *
          Function.minimalPeriod (strandPerm w) (f (h.baseOf k'))) * (ρ - ρ') := by
  have hDL : ∀ i, D i = fun t => vertProj (L i t) := fun i => funext fun t => hD.1 i t
  rw [hDL, hDL, deriv_vertProj_comp ((L.contDiff _).differentiable (by simp) _),
    deriv_vertProj_comp ((L.contDiff _).differentiable (by simp) _)]
  have e1 : (Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) : ℝ) * h.paramOf k θ = θ +
      (h.turnOf k : ℤ) * (2 * Real.pi) := by
    rw [h.mul_paramOf]
    push_cast
    ring
  have e2 : (Function.minimalPeriod (strandPerm w) (f (h.baseOf k')) : ℝ) * h.paramOf k' θ = θ +
      (h.turnOf k' : ℤ) * (2 * Real.pi) := by
    rw [h.mul_paramOf]
    push_cast
    ring
  have key := h.planeDet_vertProj_deriv e1 e2 (by rw [h.zpow_turnOf, h.zpow_turnOf]; exact hR)
    (by rw [h.zpow_turnOf]; exact hρ) (by rw [h.zpow_turnOf]; exact hρ')
  rw [h.zpow_turnOf] at key
  exact key

end IsClosedBraidFrom

end Braid

open scoped Manifold ContDiff

open Diagram

namespace Braid

open ClosedBraid

variable {n m : ℕ}

/-! ### The next letter at a position -/

/-- In a strictly increasing list, the cyclic successor of an entry is either the next larger
entry, or the least entry if the entry is the largest. -/
theorem formPerm_cases {N : ℕ} {l : List (Fin N)} (hl : l.Pairwise (· < ·)) {x : Fin N}
    (hx : x ∈ l) :
    (x < l.formPerm x ∧ ∀ i, x < i → i < l.formPerm x → i ∉ l) ∨
      (l.formPerm x ≤ x ∧ (∀ i, x < i → i ∉ l) ∧ ∀ i, i < l.formPerm x → i ∉ l) := by
  have hnd : l.Nodup := hl.nodup
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
  have hmono : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j] :=
    List.pairwise_iff_getElem.1 hl
  have hmono' : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), l[i] < l[j] → i < j := by
    intro i j hi hj hlt
    by_contra hge
    rcases Nat.eq_or_lt_of_le (not_lt.1 hge) with h | h
    · subst h
      exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hmono j i hj hi h)
  rw [List.formPerm_apply_getElem l hnd a ha]
  by_cases hlast : a + 1 < l.length
  · left
    simp only [Nat.mod_eq_of_lt hlast]
    refine ⟨hmono a (a + 1) ha hlast (Nat.lt_succ_self a), ?_⟩
    intro i h1 h2 hi
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hi
    have := hmono' a b ha hb h1
    have := hmono' b (a + 1) hb hlast h2
    omega
  · right
    have hlen : a + 1 = l.length := by omega
    have e0 : (a + 1) % l.length = 0 := by
      rw [hlen]
      exact Nat.mod_self _
    simp only [e0]
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        exact le_rfl
      · exact (hmono 0 a (by omega) ha h0).le
    · intro i h1 hi
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hi
      have := hmono' a b ha hb h1
      omega
    · intro i h1 hi
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hi
      have := hmono' b 0 hb (by omega) h1
      omega

/-- The letters that cross at a position are listed in the order of the word. -/
theorem pairwise_lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) :
    (lettersAt w p).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- The next letter at a position is either a later letter, with no letter at the position in
between, or the first letter at the position, the given letter being the last one. -/
theorem nextLetterAt_cases (w : List (Fin (n - 1) × Bool)) (p : ℕ) {j : Fin w.length}
    (hj : j ∈ lettersAt w p) :
    (j < nextLetterAt w p j ∧ ∀ i, j < i → i < nextLetterAt w p j → i ∉ lettersAt w p) ∨
      (nextLetterAt w p j ≤ j ∧ (∀ i, j < i → i ∉ lettersAt w p) ∧
        ∀ i, i < nextLetterAt w p j → i ∉ lettersAt w p) :=
  formPerm_cases (pairwise_lettersAt w p) hj

/-- The next letter at a position, after a letter at this position, is a letter at this
position. -/
theorem nextLetterAt_mem (w : List (Fin (n - 1) × Bool)) (p : ℕ) {j : Fin w.length}
    (hj : j ∈ lettersAt w p) : nextLetterAt w p j ∈ lettersAt w p :=
  List.formPerm_mem_iff_mem.2 hj

/-- A letter is not at the position `p` exactly if `p` is neither of the two positions that it
crosses. -/
theorem not_mem_lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) (j : Fin w.length) :
    j ∉ lettersAt w p ↔ p ≠ (w.get j).1.val ∧ p ≠ (w.get j).1.val + 1 := by
  rw [mem_lettersAt, not_or]

/-! ### The strands through the darts -/

/-- The position, above the crossing of its letter, of the strand through the dart `d`: the
strand through the darts `1` and `3` comes from the right position of the letter, the strand
through the darts `0` and `2` from its left position. -/
def dartAbove (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) : Fin n :=
  if d.2 = 1 ∨ d.2 = 3 then ⟨(w.get d.1).1.val + 1, Nat.add_lt_of_lt_sub (w.get d.1).1.isLt⟩
  else ⟨(w.get d.1).1.val, lt_of_lt_of_le (w.get d.1).1.isLt (Nat.sub_le n 1)⟩

/-- The slot in which the strand through the dart `d` starts the turn: the strand that the
letters before the letter of `d` bring to the position of `d` above the crossing. -/
def dartSlot (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) : Fin n :=
  (posAt w d.1.val).symm (dartAbove w d)

/-- Before the letter of a dart, the strand through the dart is at the position of the dart
above the crossing. -/
theorem posAt_dartSlot (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (i : ZMod 4) :
    posAt w j.val (dartSlot w (j, i)) = dartAbove w (j, i) :=
  Equiv.apply_symm_apply _ _

/-- The darts `1` and `3` of a letter lie on the strand that comes from its right position. -/
theorem dartAbove_val_of_odd (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {i : ZMod 4}
    (hi : i = 1 ∨ i = 3) : (dartAbove w (j, i)).val = (w.get j).1.val + 1 := by
  rw [dartAbove, if_pos hi]

/-- The darts `0` and `2` of a letter lie on the strand that comes from its left position. -/
theorem dartAbove_val_of_even (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {i : ZMod 4}
    (hi : ¬(i = 1 ∨ i = 3)) : (dartAbove w (j, i)).val = (w.get j).1.val := by
  rw [dartAbove, if_neg hi]

/-- Opposite darts of a crossing lie on the same strand: they have the same position above the
crossing. -/
theorem dartAbove_opp (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (i : ZMod 4) :
    dartAbove w (j, i + 2) = dartAbove w (j, i) := by
  have key : ∀ i : ZMod 4, (i + 2 = 1 ∨ i + 2 = 3) ↔ (i = 1 ∨ i = 3) := by decide
  unfold dartAbove
  simp only [key]

/-- Opposite darts of a crossing lie on the same strand: their strands start the turn in the
same slot. -/
theorem dartSlot_opp (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (i : ZMod 4) :
    dartSlot w (j, i + 2) = dartSlot w (j, i) := by
  unfold dartSlot
  rw [dartAbove_opp]

/-- Above a crossing, the strand through a dart is at the position of the dart. -/
theorem dartAbove_val_of_above (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {i : ZMod 4}
    (hi : i = 1 ∨ i = 2) : (dartAbove w (j, i)).val = dartPosition w (j, i) := by
  rcases hi with rfl | rfl
  · rw [dartAbove_val_of_odd w j (Or.inl rfl), dartPosition, if_pos (Or.inr rfl)]
  · have h1 : ¬((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) := by decide
    have h2 : ¬((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
    rw [dartAbove_val_of_even w j h1, dartPosition, if_neg h2]

/-- Below a crossing, the strand through a dart is at the position of the dart. -/
theorem posAt_succ_dartSlot_of_below (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    {i : ZMod 4} (hi : i = 0 ∨ i = 3) :
    (posAt w (j.val + 1) (dartSlot w (j, i))).val = dartPosition w (j, i) := by
  rcases hi with rfl | rfl
  · have h0 : ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide
    have h1 : (posAt w j.val (dartSlot w (j, 0))).val = (w.get j).1.val := by
      rw [posAt_dartSlot, dartAbove_val_of_even w j h0]
    rw [posAt_succ_val_of_left w j _ h1, dartPosition, if_pos (Or.inl rfl)]
  · have h0 : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
    have h1 : (posAt w j.val (dartSlot w (j, 3))).val = (w.get j).1.val + 1 := by
      rw [posAt_dartSlot, dartAbove_val_of_odd w j (Or.inr rfl)]
    rw [posAt_succ_val_of_right w j _ h1, dartPosition, if_neg h0]

/-- At the angle of its letter the strand through the dart `0` or `2` is at the left position
of the letter. -/
theorem left_dartSlot (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {i : ZMod 4}
    (hi : ¬(i = 1 ∨ i = 3)) :
    (posAt w j.val (lapStrand w (dartSlot w (j, i)) (letterAngle w j))).val =
      (w.get j).1.val := by
  rw [lapStrand_letterAngle, posAt_dartSlot, dartAbove_val_of_even w j hi]

/-- At the angle of its letter the strand through the dart `1` or `3` is at the right position
of the letter. -/
theorem right_dartSlot (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) {i : ZMod 4}
    (hi : i = 1 ∨ i = 3) :
    (posAt w j.val (lapStrand w (dartSlot w (j, i)) (letterAngle w j))).val =
      (w.get j).1.val + 1 := by
  rw [lapStrand_letterAngle, posAt_dartSlot, dartAbove_val_of_odd w j hi]

/-- The dart `0` of a crossing is neither the dart `1` nor the dart `3`. -/
theorem zmod4_zero_not_odd : ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) := by decide

/-- The two strands of a crossing start the turn in distinct slots. -/
theorem dartSlot_zero_ne_one (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    dartSlot w (j, 0) ≠ dartSlot w (j, 1) := by
  intro h
  have h0 := left_dartSlot w j zmod4_zero_not_odd
  have h1 := right_dartSlot w j (i := 1) (Or.inl rfl)
  rw [h] at h0
  omega

/-- At the angle of a letter the two strands of the letter are at the same distance from the
axis. -/
theorem strandPos_fst_dartSlot (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (strandPos w (dartSlot w (j, 0)) (letterAngle w j)).1 =
      (strandPos w (dartSlot w (j, 1)) (letterAngle w j)).1 :=
  (strandPos_fst_eq_iff w (dartSlot_zero_ne_one w j) _).2 ⟨j, lapDepth_letterAngle w j,
    Or.inl ⟨left_dartSlot w j zmod4_zero_not_odd, right_dartSlot w j (Or.inl rfl)⟩⟩

/-- In the first turn, a strand that is at the position `q` after `j₁` letters has no point
over or under another strand before the middle of the `j₂`-th letter, if none of the letters
from the `j₁`-th to the one before the `j₂`-th crosses at `q`. -/
theorem not_isCrossPt_of_forall (w : List (Fin (n - 1) × Bool)) (k : Fin n) {q j₁ j₂ : ℕ}
    (hq : (posAt w j₁ k).val = q)
    (hfree : ∀ i : Fin w.length, j₁ ≤ i.val → i.val < j₂ → i ∉ lettersAt w q) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi)
    (hlo : (j₁ : ℝ) - 1 / 2 < w.length * (θ / (2 * Real.pi)))
    (hhi : (w.length : ℝ) * (θ / (2 * Real.pi)) < j₂ + 1 / 2) : ¬ IsCrossPt w k θ := by
  intro hc
  rw [isCrossPt_iff] at hc
  obtain ⟨i, hi, hi'⟩ := hc
  rw [lapStrand_of_mem_Ico w k h0 h1] at hi'
  rw [lapDepth_of_mem_Ico w h0 h1] at hi
  have hi1 : j₁ ≤ i.val := by
    have : (j₁ : ℝ) < i.val + 1 := by linarith
    have : j₁ < i.val + 1 := by exact_mod_cast this
    omega
  have hi2 : i.val < j₂ := by
    have : (i.val : ℝ) < j₂ := by linarith
    exact_mod_cast this
  have hpos : (posAt w i.val k).val = q :=
    posAt_val_eq_of_forall w k hi1 i.isLt.le hq fun i' h1' h2' =>
      (not_mem_lettersAt w q i').1 (hfree i' h1' (lt_trans h2' hi2))
  apply hfree i hi1 hi2
  rw [mem_lettersAt, ← hpos]
  exact hi'

/-! ### Positions at which no letter crosses -/

/-- A strand that starts at a position at which no letter crosses stays there. -/
theorem posAt_val_of_forall_ne (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) {j : ℕ} (hj : j ≤ w.length) :
    (posAt w j p).val = p.val :=
  posAt_val_eq_of_forall w p (Nat.zero_le j) hj rfl fun i _ _ => hp _ (List.get_mem w i)

/-- A position at which no letter crosses is fixed by the permutation of the strands. -/
theorem strandPerm_apply_of_forall_ne (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) : strandPerm w p = p := by
  apply Fin.ext
  rw [← posAt_length]
  exact posAt_val_of_forall_ne w hp le_rfl

/-- The strand of a position at which no letter crosses is nowhere over or under another
strand. -/
theorem not_isCrossPt_of_forall_ne (w : List (Fin (n - 1) × Bool)) {p : Fin n}
    (hp : ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1) (θ : ℝ) : ¬ IsCrossPt w p θ := by
  rw [isCrossPt_iff]
  rintro ⟨j, -, hj⟩
  have hfix : lapStrand w p θ = p :=
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (strandPerm_apply_of_forall_ne w hp) _
  rw [hfix, posAt_val_of_forall_ne w hp j.isLt.le] at hj
  have := hp _ (List.get_mem w j)
  tauto

/-- A strand that is nowhere over or under another strand stays at a position at which no
letter crosses. -/
theorem forall_ne_of_forall_not_isCrossPt (w : List (Fin (n - 1) × Bool)) {k : Fin n}
    (hk : ∀ θ, ¬ IsCrossPt w k θ) : ∀ a ∈ w, k.val ≠ a.1.val ∧ k.val ≠ a.1.val + 1 := by
  have hne : ∀ j : Fin w.length, ¬((posAt w j.val k).val = (w.get j).1.val ∨
      (posAt w j.val k).val = (w.get j).1.val + 1) := by
    intro j hc
    refine hk (letterAngle w j) ((isCrossPt_iff w k _).2 ⟨j, lapDepth_letterAngle w j, ?_⟩)
    rw [lapStrand_letterAngle]
    exact hc
  have key : ∀ j : ℕ, j ≤ w.length → (posAt w j k).val = k.val := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h1 := hne ⟨j, hj⟩
      rw [not_or] at h1
      rw [posAt_succ_val_of_ne w ⟨j, hj⟩ k h1.1 h1.2]
      exact ih (Nat.le_of_succ_le hj)
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
  have h1 := hne j
  rw [key j.val j.isLt.le, not_or] at h1
  exact h1

namespace IsClosedBraidFrom

variable {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The component of a closed braid that contains the strand through a dart of the closure
diagram. -/
noncomputable def dartComp (h : IsClosedBraidFrom w f L) (d : Fin w.length × ZMod 4) : Fin m :=
  h.baseOf (dartSlot w d)

/-- The parameter, on its component, at which the strand through a dart of the closure diagram
passes the crossing of the dart. -/
noncomputable def dartParam (h : IsClosedBraidFrom w f L) (d : Fin w.length × ZMod 4) : ℝ :=
  h.paramOf (dartSlot w d) (letterAngle w d.1)

/-- A closed strand stays at a positive distance from the axis. -/
theorem strandPos_fst_pos (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    0 < (strandPos w k θ).1 :=
  lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)

/-- The two strands of a letter pass through the same point of the diagram. -/
theorem diagram_dart_eq (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    D (h.dartComp (j, 0)) (h.dartParam (j, 0)) = D (h.dartComp (j, 1)) (h.dartParam (j, 1)) := by
  unfold dartComp dartParam
  rw [h.diagram_paramOf hD, h.diagram_paramOf hD, vertProj_cyl, vertProj_cyl,
    strandPos_fst_dartSlot]

/-- The two strands of a letter pass through its crossing at different parameter points. -/
theorem not_sameParam_dart (h : IsClosedBraidFrom w f L) (j : Fin w.length) :
    ¬ SameParam (h.dartComp (j, 0)) (h.dartComp (j, 1)) (h.dartParam (j, 0))
      (h.dartParam (j, 1)) :=
  h.not_sameParam_paramOf (dartSlot_zero_ne_one w j) _

/-- The strand through the dart `1` of a letter passes over exactly when the letter is a
generator. -/
theorem isOver_dart_iff (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    D.IsOver (h.dartComp (j, 1)) (h.dartParam (j, 1)) ↔ (w.get j).2 = true := by
  rw [hD.2 _ _ _ _ (h.diagram_dart_eq hD j).symm (fun hs => h.not_sameParam_dart j hs.symm)]
  unfold dartComp dartParam
  rw [h.apply_paramOf, h.apply_paramOf, cyl_apply_two, cyl_apply_two]
  exact strandPos_snd_lt_iff w j (lapDepth_letterAngle w j) (left_dartSlot w j zmod4_zero_not_odd)
    (right_dartSlot w j (Or.inl rfl))

/-- At the crossing of a letter the strand through the dart `1` runs to the right of the strand
through the dart `0`. -/
theorem planeDet_dart_neg (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    planeDet (deriv (D (h.dartComp (j, 0))) (h.dartParam (j, 0)))
      (deriv (D (h.dartComp (j, 1))) (h.dartParam (j, 1))) < 0 := by
  unfold dartComp dartParam
  rw [h.planeDet_deriv_paramOf hD (strandPos_fst_dartSlot w j)
    (hasDerivAt_fst_strandPos_left w j (lapDepth_letterAngle w j)
      (left_dartSlot w j zmod4_zero_not_odd))
    (hasDerivAt_fst_strandPos_right w j (lapDepth_letterAngle w j)
      (right_dartSlot w j (Or.inl rfl)))]
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  have hm := h.period_pos (h.baseOf (dartSlot w (j, 0)))
  have hm' := h.period_pos (h.baseOf (dartSlot w (j, 1)))
  have : -((w.length : ℝ) / 2) - (w.length : ℝ) / 2 < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos (strandPos_fst_pos w _ _) (mul_pos hm hm')) this

/-- The crossings of a plane diagram of a closed braid are the crossings of the letters of the
word, one for each letter. -/
theorem bijOn_dart (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L) :
    Set.BijOn (fun j : Fin w.length => D (h.dartComp (j, 0)) (h.dartParam (j, 0))) Set.univ
      D.crossings := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro j _
    exact D.mem_crossings (h.diagram_dart_eq hD j) (h.not_sameParam_dart j)
  · intro j _ j' _ he
    simp only [dartComp, dartParam] at he
    rw [h.diagram_paramOf hD, h.diagram_paramOf hD,
      vertProj_cyl_eq_iff (strandPos_fst_pos w _ _) (strandPos_fst_pos w _ _)] at he
    obtain ⟨-, q, hq⟩ := he
    have h1 := letterAngle_pos w j
    have h2 := letterAngle_lt w j
    have h3 := letterAngle_pos w j'
    have h4 := letterAngle_lt w j'
    have hq0 : q = 0 := by
      have h5 : (q : ℝ) < 1 := by
        by_contra hc
        have : (1 : ℝ) * (2 * Real.pi) ≤ q * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (not_lt.1 hc) hpi.le
        linarith
      have h6 : (-1 : ℝ) < q := by
        by_contra hc
        have : (q : ℝ) * (2 * Real.pi) ≤ (-1) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (not_lt.1 hc) hpi.le
        linarith
      have h7 : q < 1 := by exact_mod_cast h5
      have h8 : -1 < q := by exact_mod_cast h6
      omega
    rw [hq0] at hq
    apply letterAngle_injective w
    simp only [Int.cast_zero, zero_mul] at hq
    linarith
  · intro p hp
    obtain ⟨i, j, s, t, hi, hj, hne⟩ := hp
    have hmem : D i s ∈ D.crossings := ⟨i, j, s, t, rfl, hj.trans hi.symm, hne⟩
    rw [h.mem_crossings_iff hD, isCrossPt_iff] at hmem
    obtain ⟨c, hc, hc'⟩ := hmem
    have hθ := eq_letterAngle_add_of_lapDepth_eq w c hc
    refine ⟨c, Set.mem_univ _, ?_⟩
    simp only [dartComp, dartParam]
    rw [← hi, hD.1 i s, h.2 i s, h.diagram_paramOf hD,
      vertProj_cyl_eq_iff (strandPos_fst_pos w _ _) (strandPos_fst_pos w _ _)]
    refine ⟨?_, -⌊(Function.minimalPeriod (strandPerm w) (f i) : ℝ) * s / (2 * Real.pi)⌋, ?_⟩
    · have e : (strandPos w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s)).1 =
          (strandPos w (lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) * s))
              (letterAngle w c)).1 := by
        conv_lhs => rw [hθ]
        rw [strandPos_add_int]
        rfl
      rw [e]
      rcases hc' with hl | hr
      · have : dartSlot w (c, 0) = lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) *
          s) := by
          apply (posAt w c.val).injective
          apply Fin.ext
          rw [posAt_dartSlot, dartAbove_val_of_even w c zmod4_zero_not_odd, hl]
        rw [this]
      · have : dartSlot w (c, 1) = lapStrand w (f i) (Function.minimalPeriod (strandPerm w) (f i) *
          s) := by
          apply (posAt w c.val).injective
          apply Fin.ext
          rw [posAt_dartSlot, dartAbove_val_of_odd w c (Or.inl rfl), hr]
        rw [strandPos_fst_dartSlot, this]
    · push_cast
      linarith

/-- Along its strand, the first crossing after the crossing of a letter, on the lower side of
the letter, is the crossing of the next letter at the same position; there the strand arrives
at the dart to which the closure diagram joins the given one. -/
theorem exists_next (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L)
    (j : Fin w.length) {i : ZMod 4} (hi : i = 0 ∨ i = 3) :
    ∃ δ > 0, SameParam (h.dartComp (closureEdge w (j, i))) (h.dartComp (j, i))
        (h.dartParam (closureEdge w (j, i))) (h.dartParam (j, i) + δ) ∧
      ∀ x ∈ Set.Ioo 0 δ, D (h.dartComp (j, i)) (h.dartParam (j, i) + x) ∉ D.crossings := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hl : (0 : ℝ) < w.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt j.isLt)
  set q : ℕ := dartPosition w (j, i) with hq
  set k : Fin n := dartSlot w (j, i) with hk
  set j' : Fin w.length := nextLetterAt w q j with hj'
  have hm := h.period_pos (h.baseOf k)
  have hedge : closureEdge w (j, i) = (j', dartAt w j' q false) := if_pos hi
  have hmem : j ∈ lettersAt w q := mem_lettersAt_dartPosition w (j, i)
  have hmem' : j' ∈ lettersAt w q := nextLetterAt_mem w q hmem
  have habove : (dartAbove w (j', dartAt w j' q false)).val = q := by
    have h1 : dartAt w j' q false = 1 ∨ dartAt w j' q false = 2 := by
      unfold dartAt
      by_cases hq' : q = (w.get j').1.val
      · right
        rw [if_pos hq']
        rfl
      · left
        rw [if_neg hq']
        rfl
    rw [dartAbove_val_of_above w j' h1]
    exact dartPosition_dartAt w hmem' false
  have hbelow : (posAt w (j.val + 1) k).val = q := posAt_succ_dartSlot_of_below w j hi
  have hdiv := letterAngle_div w j
  have hdiv' := letterAngle_div w j'
  -- the parameter of the point of the strand at the angle `letterAngle w j + x * mp`
  have hpar : ∀ x : ℝ, h.dartParam (j, i) + x =
      h.paramOf k (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k))) :=
          fun x => h.paramOf_add k _ x
  have hcr : ∀ x : ℝ, D (h.dartComp (j, i)) (h.dartParam (j, i) + x) ∈ D.crossings ↔
      IsCrossPt w k (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)))
          := by
    intro x
    rw [hpar x]
    exact h.paramOf_mem_crossings_iff hD k _
  have hdiv_add : ∀ x : ℝ, (w.length : ℝ) * ((letterAngle w j + x) / (2 * Real.pi)) =
      j.val + 1 / 2 + w.length * (x / (2 * Real.pi)) := by
    intro x
    rw [add_div, mul_add, hdiv]
  rcases nextLetterAt_cases w q hmem with ⟨hlt, hfree⟩ | ⟨hle, hfree, hfree'⟩
  · -- the next letter comes later in the same turn
    have hpos' : (posAt w j'.val k).val = q :=
      posAt_val_eq_of_forall w k (Nat.succ_le_of_lt hlt) j'.isLt.le hbelow fun i' h1 h2 =>
        (not_mem_lettersAt w q i').1 (hfree i' (Nat.lt_of_succ_le h1) h2)
    have hslot : dartSlot w (j', dartAt w j' q false) = k := by
      apply (posAt w j'.val).injective
      apply Fin.ext
      rw [posAt_dartSlot, habove, hpos']
    have hang : letterAngle w j < letterAngle w j' := (letterAngle_lt_letterAngle w).2 hlt
    refine ⟨(letterAngle w j' - letterAngle w j) / Function.minimalPeriod (strandPerm w) (f
        (h.baseOf k)), div_pos (by linarith) hm,
      ?_, ?_⟩
    · have e : h.dartParam (j, i) + (letterAngle w j' - letterAngle w j) / Function.minimalPeriod
        (strandPerm w) (f (h.baseOf k)) =
          h.paramOf k (letterAngle w j') := by
        rw [hpar]
        congr 1
        field_simp
        ring
      rw [e, hedge]
      simp only [dartComp, dartParam, hslot]
      exact SameParam.refl _ _
    · intro x hx
      rw [hcr x]
      have hx1 : 0 < x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) := mul_pos hx.1 hm
      have hx2 : x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) < letterAngle w j' -
          letterAngle w j := by
        have := hx.2
        rwa [lt_div_iff₀ hm] at this
      have h0 : 0 ≤ letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) :=
          by
        linarith [letterAngle_pos w j]
      have h1 : letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) < 2 *
          Real.pi := by
        linarith [letterAngle_lt w j']
      apply not_isCrossPt_of_forall w k (j₂ := j'.val) hbelow
        (fun i' h1 h2 => hfree i' (Nat.lt_of_succ_le h1) h2) h0 h1
      · rw [hdiv_add]
        have : 0 < (w.length : ℝ) * (x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) / (2
            * Real.pi)) := by positivity
        push_cast
        linarith
      · have h2 : (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k))) /
          (2 * Real.pi) <
            letterAngle w j' / (2 * Real.pi) := by
          apply div_lt_div_of_pos_right _ hpi
          linarith
        have := mul_lt_mul_of_pos_left h2 hl
        rw [hdiv'] at this
        exact this
  · -- the next letter is met in the next turn
    have hend : (strandPerm w k).val = q := by
      rw [← posAt_length]
      exact posAt_val_eq_of_forall w k (Nat.succ_le_of_lt j.isLt) le_rfl hbelow fun i' h1 _ =>
        (not_mem_lettersAt w q i').1 (hfree i' (Nat.lt_of_succ_le h1))
    have hpos' : (posAt w j'.val (strandPerm w k)).val = q :=
      posAt_val_eq_of_forall w (strandPerm w k) (Nat.zero_le _) j'.isLt.le hend fun i' _ h2 =>
        (not_mem_lettersAt w q i').1 (hfree' i' h2)
    have hslot : dartSlot w (j', dartAt w j' q false) = strandPerm w k := by
      apply (posAt w j'.val).injective
      apply Fin.ext
      rw [posAt_dartSlot, habove, hpos']
    have hδ : 0 < letterAngle w j' + 2 * Real.pi - letterAngle w j := by
      linarith [letterAngle_pos w j', letterAngle_lt w j]
    refine ⟨(letterAngle w j' + 2 * Real.pi - letterAngle w j) / Function.minimalPeriod (strandPerm
        w) (f (h.baseOf k)), div_pos hδ hm,
      ?_, ?_⟩
    · have e : h.dartParam (j, i) +
          (letterAngle w j' + 2 * Real.pi - letterAngle w j) / Function.minimalPeriod (strandPerm w)
              (f (h.baseOf k)) =
          h.paramOf k (letterAngle w j' + 2 * Real.pi) := by
        rw [hpar]
        congr 1
        field_simp
        ring
      rw [e, hedge]
      simp only [dartComp, dartParam, hslot]
      exact (h.sameParam_paramOf (k := k) (k' := strandPerm w k) 1 (by simp) (by simp)).symm
    · intro x hx
      rw [hcr x]
      have hx1 : 0 < x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) := mul_pos hx.1 hm
      have hx2 : x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) < letterAngle w j' + 2 *
          Real.pi - letterAngle w j := by
        have := hx.2
        rwa [lt_div_iff₀ hm] at this
      have h0 : 0 ≤ letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) :=
          by
        linarith [letterAngle_pos w j]
      rcases lt_or_ge (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)))
          (2 * Real.pi) with h1 | h1
      · apply not_isCrossPt_of_forall w k (j₂ := w.length) hbelow
          (fun i' h1 _ => hfree i' (Nat.lt_of_succ_le h1)) h0 h1
        · rw [hdiv_add]
          have : 0 < (w.length : ℝ) * (x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) /
              (2 * Real.pi)) := by positivity
          push_cast
          linarith
        · have h2 : (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k))) /
            (2 * Real.pi) < 1 :=
            (div_lt_one hpi).2 h1
          have := mul_lt_mul_of_pos_left h2 hl
          linarith
      · have e : letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) =
            (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) - 2 *
                Real.pi) + (1 : ℤ) * (2 * Real.pi) := by
          push_cast
          ring
        rw [e, isCrossPt_add_int, zpow_one]
        apply not_isCrossPt_of_forall w (strandPerm w k) (j₁ := 0) (j₂ := j'.val) hend
          (fun i' _ h2 => hfree' i' h2) (by linarith) (by linarith [letterAngle_lt w j'])
        · have : 0 ≤ (w.length : ℝ) *
              ((letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) - 2 *
                  Real.pi) / (2 * Real.pi)) :=
            mul_nonneg hl.le (div_nonneg (by linarith) hpi.le)
          push_cast
          linarith
        · have h2 : (letterAngle w j + x * Function.minimalPeriod (strandPerm w) (f (h.baseOf k)) -
            2 * Real.pi) / (2 * Real.pi) <
              letterAngle w j' / (2 * Real.pi) := by
            apply div_lt_div_of_pos_right _ hpi
            linarith
          have := mul_lt_mul_of_pos_left h2 hl
          rw [hdiv'] at this
          exact this

/-- The components of a plane diagram of a closed braid that pass through no crossing are as
many as the positions at which no letter of the word crosses. -/
theorem loops_eq (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L) :
    (closureDiagram w).loops = Nat.card {c : Fin m // ∀ t, D c t ∉ D.crossings} := by
  have e1 : (closureDiagram w).loops =
      Nat.card {p : Fin n // ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1} := by
    change (Finset.univ.filter fun p : Fin n =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = _
    exact (Nat.subtype_card _ (by intro x; simp)).symm
  rw [e1]
  have hfree : ∀ c : Fin m, (∀ t, D c t ∉ D.crossings) ↔ ∀ θ, ¬ IsCrossPt w (f c) θ := by
    intro c
    constructor
    · intro hc θ
      have := hc (θ / Function.minimalPeriod (strandPerm w) (f c))
      rw [h.mem_crossings_iff hD, mul_div_cancel₀ _ (h.period_pos c).ne'] at this
      exact this
    · intro hc t
      rw [h.mem_crossings_iff hD]
      exact hc _
  have hbase : ∀ p : Fin n, strandPerm w p = p → f (h.baseOf p) = p := by
    intro p hp
    have h1 := h.pow_turnOf p
    have h2 : (strandPerm w ^ h.turnOf p) p = p :=
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp _
    exact (strandPerm w ^ h.turnOf p).injective (h1.trans h2.symm)
  apply Nat.card_congr
  refine Equiv.ofBijective (fun p => ⟨h.baseOf p.1, ?_⟩) ⟨?_, ?_⟩
  · rw [hfree, hbase p.1 (strandPerm_apply_of_forall_ne w p.2)]
    exact not_isCrossPt_of_forall_ne w p.2
  · rintro ⟨p, hp⟩ ⟨p', hp'⟩ he
    have he' : h.baseOf p = h.baseOf p' := congrArg Subtype.val he
    apply Subtype.ext
    calc p = f (h.baseOf p) := (hbase p (strandPerm_apply_of_forall_ne w hp)).symm
      _ = f (h.baseOf p') := by rw [he']
      _ = p' := hbase p' (strandPerm_apply_of_forall_ne w hp')
  · rintro ⟨c, hc⟩
    have hu := forall_ne_of_forall_not_isCrossPt w ((hfree c).1 hc)
    refine ⟨⟨f c, hu⟩, Subtype.ext ?_⟩
    exact eq_of_sameCycle_base h.1 ⟨h.turnOf (f c), h.zpow_turnOf (f c)⟩

/-- **The plane diagram of a closed braid is drawn by the closure diagram of the word.** The
darts of the closure diagram sit on a plane diagram of the closed braid of the word: the dart
`d` at the crossing of its letter, on the strand that passes through it. -/
theorem isMarking (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L) :
    (closureDiagram w).IsMarking (closureOrientation w) D h.dartComp h.dartParam := by
  refine ⟨?_, ?_, ?_, ?_, h.bijOn_dart hD, ?_, h.loops_eq hD⟩
  · rintro ⟨(j : Fin w.length), i⟩
    have e : dartSlot w (j, i + 2) = dartSlot w (j, i) := dartSlot_opp w j i
    exact ⟨congrArg h.baseOf e, congrArg (fun k => h.paramOf k (letterAngle w j)) e⟩
  · intro (c : Fin w.length)
    exact ⟨h.diagram_dart_eq hD c, h.not_sameParam_dart c⟩
  · intro (c : Fin w.length)
    refine Iff.trans ?_ (h.isOver_dart_iff hD c).symm
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = true ↔ _
    simp
  · intro (c : Fin w.length)
    have hneg := h.planeDet_dart_neg hD c
    constructor
    · intro ho
      have e0 : (closureOrientation w).out (c, 0) = true := rfl
      have e1 : (closureOrientation w).out (c, 1) = false := rfl
      rw [e0, e1] at ho
      exact absurd ho (by decide)
    · intro hpos
      exact absurd hpos (not_lt.2 hneg.le)
  · rintro ⟨(j : Fin w.length), i⟩ ho
    exact h.exists_next hD j (of_decide_eq_true ho)

end IsClosedBraidFrom

/-- **The closure diagram of a braid word is a diagram of its closed braid**: the vertical
projection of the closed braid of `w` is a plane diagram whose code is `closureDiagram w`,
directed along the braid by `closureOrientation w`. -/
theorem IsClosedBraid.isDiagramOf {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨f, hf⟩ := h
  exact ⟨hf.planeDiagram,
    ⟨hf.dartComp, hf.dartParam, hf.isMarking hf.isProjectionOf_planeDiagram⟩,
    L, Knot.Link.IsotopicB.refl L, hf.isProjectionOf_planeDiagram⟩

/-- A closure of a braid has, as a diagram, the closure diagram of a word that represents the
braid. -/
theorem IsClosure.exists_isDiagramOf {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) : ∃ w : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk w) = β ∧
        (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨w, L', hw, hL', hiso⟩ := h
  obtain ⟨D, hP, L'', h1, h2⟩ := hL'.isDiagramOf
  exact ⟨w, hw, D, hP, L'', hiso.symm.trans h1, h2⟩

/-- The image in the 3-sphere of a closure of a braid has, as a diagram, the closure diagram of
a word that represents the braid. -/
theorem IsClosure.exists_isDiagramOfSphere {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) : ∃ w : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk w) = β ∧
        (closureDiagram w).IsDiagramOfSphere (closureOrientation w) L.toSphere := by
  obtain ⟨w, hw, hd⟩ := h.exists_isDiagramOf
  exact ⟨w, hw, L, Knot.Link.IsotopicB.refl _, hd⟩

end Braid
