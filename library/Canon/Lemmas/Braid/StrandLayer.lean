import Canon.Lemmas.Braid.Geometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Layered braid words

A braid word is layered with respect to a ranking of its strands if at every crossing the strand
that passes behind has the higher rank (in the geometric braid of the word the strand behind is
the one with the larger second coordinate). The geometric braids of two layered words with the
same ranking and the same permutation can be deformed into each other: one first separates the
strands in the second coordinate according to their ranks, then moves the first coordinates, and
finally removes the separation. At each of the three steps the two configurations of points have
the same order pattern at every depth, so that the segment between them consists of
configurations of distinct points.

The cancellation of a letter against its inverse, the exchange of two far generators and the
braid relation are instances; they are in `Canon.Lemmas.Braid.StrandMoves`.

## Main definitions

* `Braid.SameOrderPattern p q`: any two points are strictly ordered the same way by their real
  parts in `p` and in `q`, or by their imaginary parts.
* `Braid.StrictLayered w ρ`: the word `w` is layered with respect to the ranking `ρ`.
* `Braid.layerBump m`: a smooth bump that is positive exactly on the open interval `(0, m)`.
* `Braid.layeredStrand w ρ m`: the strands of `w` with the strand `k` pushed back by
  `ρ k * layerBump m`.

## Main results

* `Braid.StrictLayered.re_lt`, `Braid.StrictLayered.im_le_of_re_eq`: in a layered word two
  strands of the same rank never exchange their places, and where two strands have the same
  first coordinate the one of higher rank is behind.
* `Braid.sameOrderPattern_strand_layeredStrand`, `Braid.sameOrderPattern_layeredStrand`: the
  three steps described above.
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-! ### Order patterns -/

/-- Two configurations `p`, `q` of points of the plane, indexed by the same set, have the same
order pattern if any two distinct indices are strictly ordered in the same way by the real parts
of their points in `p` and in `q`, or strictly ordered in the same way by the imaginary parts. -/
def SameOrderPattern {ι : Type*} (p q : ι → ℂ) : Prop :=
  ∀ k k', k ≠ k' →
    0 < ((p k).re - (p k').re) * ((q k).re - (q k').re) ∨
      0 < ((p k).im - (p k').im) * ((q k).im - (q k').im)

/-- Having the same order pattern is a symmetric relation. -/
theorem SameOrderPattern.symm {ι : Type*} {p q : ι → ℂ} (h : SameOrderPattern p q) :
    SameOrderPattern q p := by
  intro k k' hk
  rcases h k k' hk with h1 | h1
  · exact Or.inl (by rwa [mul_comm])
  · exact Or.inr (by rwa [mul_comm])

/-- A configuration of distinct points has the same order pattern as itself. -/
theorem sameOrderPattern_self {ι : Type*} {p : ι → ℂ} (hp : Function.Injective p) :
    SameOrderPattern p p := by
  intro k k' hk
  by_cases hre : (p k).re = (p k').re
  · right
    have him : (p k).im ≠ (p k').im := fun him => hk (hp (Complex.ext hre him))
    exact mul_self_pos.2 (sub_ne_zero.2 him)
  · left
    exact mul_self_pos.2 (sub_ne_zero.2 hre)

/-- If two configurations have the same order pattern, every point of the segment between them
is a configuration of distinct points. -/
theorem SameOrderPattern.segment_injective {ι : Type*} {p q : ι → ℂ}
    (h : SameOrderPattern p q) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Function.Injective fun k => (1 - u) * p k + u * q k := by
  intro k k' hkk
  by_contra hne
  have hre := congrArg Complex.re hkk
  have him := congrArg Complex.im hkk
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hre him
  have key : ∀ a b a' b' : ℝ, 0 < (a - a') * (b - b') →
      (1 - u) * a + u * b ≠ (1 - u) * a' + u * b' := by
    intro a b a' b' hpos heq
    have h0 : (1 - u) * (a - a') + u * (b - b') = 0 := by linarith
    have hu1' : 0 ≤ 1 - u := by linarith
    rcases lt_or_gt_of_ne (show a - a' ≠ 0 from fun h0' => by simp [h0'] at hpos) with ha | ha
    · have hb : b - b' < 0 := by nlinarith
      have h1 : (1 - u) * (a - a') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu1' ha.le
      have h2 : u * (b - b') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hb.le
      have h3 : (1 - u) * (a - a') = 0 := by linarith
      have h4 : u * (b - b') = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h5 | h5
      · rcases mul_eq_zero.1 h4 with h6 | h6
        · linarith
        · exact hb.ne h6
      · exact ha.ne h5
    · have hb : 0 < b - b' := by nlinarith
      have h1 : 0 ≤ (1 - u) * (a - a') := mul_nonneg hu1' ha.le
      have h2 : 0 ≤ u * (b - b') := mul_nonneg hu0 hb.le
      have h3 : (1 - u) * (a - a') = 0 := by linarith
      have h4 : u * (b - b') = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h5 | h5
      · rcases mul_eq_zero.1 h4 with h6 | h6
        · linarith
        · exact hb.ne' h6
      · exact ha.ne' h5
  rcases h k k' hne with h1 | h1
  · exact key _ _ _ _ h1 (by linarith)
  · exact key _ _ _ _ h1 (by linarith)

/-! ### The transposition of two neighbours -/

/-- The value of the transposition of the neighbours `i`, `i + 1` at a point. -/
theorem adjSwap_val (i : Fin (n - 1)) (k : Fin n) :
    (BraidGroup.adjSwap n i k).val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
  split_ifs with h1 h2
  · exact adjSwap_val_left i h1
  · exact adjSwap_val_right i h2
  · exact adjSwap_val_other i h1 h2

/-- The transposition of two neighbours is an involution. -/
theorem adjSwap_adjSwap (i : Fin (n - 1)) (k : Fin n) :
    BraidGroup.adjSwap n i (BraidGroup.adjSwap n i k) = k := by
  simp [BraidGroup.adjSwap]

/-! ### The bump of a crossing -/

/-- The bump of a crossing: the sine of the angle through which the two points of a letter have
turned. It vanishes outside the time of the crossing. -/
noncomputable def crossBump (s : ℝ) : ℝ :=
  Real.sin (Real.pi * Real.smoothTransition s)

theorem crossBump_nonneg (s : ℝ) : 0 ≤ crossBump s :=
  Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s))
    (by nlinarith [Real.pi_pos, Real.smoothTransition.le_one s])

theorem crossBump_le (s : ℝ) : crossBump s ≤ Real.pi * Real.smoothTransition s :=
  Real.sin_le (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s))

theorem crossBump_le' (s : ℝ) : crossBump s ≤ Real.pi * Real.smoothTransition (1 - s) := by
  have h1 : crossBump s = Real.sin (Real.pi * Real.smoothTransition (1 - s)) := by
    rw [crossBump, Real.smoothTransition_one_sub, mul_sub, mul_one, Real.sin_pi_sub]
  rw [h1]
  exact Real.sin_le (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _))

theorem sin_turnAngle (b : Bool) (s : ℝ) :
    Real.sin (turnAngle b s) = bif b then -crossBump s else crossBump s := by
  cases b
  · simp [turnAngle, crossBump]
  · simp [turnAngle, crossBump]

/-- The imaginary part of the point that starts at the left point of a letter. -/
theorem halfTurn_left_im (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) (s : ℝ) :
    (halfTurn a k s).im = bif a.2 then crossBump s / 2 else -(crossBump s / 2) := by
  rw [halfTurn_left a hk]
  have h : (Complex.exp (turnAngle a.2 s * Complex.I)).im = Real.sin (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_im _
  simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, h, sin_turnAngle]
  cases a.2 <;> simp <;> ring

/-- The imaginary part of the point that starts at the right point of a letter. -/
theorem halfTurn_right_im (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1)
    (s : ℝ) : (halfTurn a k s).im = bif a.2 then -(crossBump s / 2) else crossBump s / 2 := by
  rw [halfTurn_right a hk]
  have h : (Complex.exp (turnAngle a.2 s * Complex.I)).im = Real.sin (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_im _
  simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, h, sin_turnAngle]
  cases a.2 <;> simp <;> ring

/-- A point that does not take part in a letter has imaginary part zero. -/
theorem halfTurn_other_im (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val ≠ a.1.val)
    (hk' : k.val ≠ a.1.val + 1) (s : ℝ) : (halfTurn a k s).im = 0 := by
  rw [halfTurn_other a hk hk', Complex.natCast_im]

/-- A point that does not take part in a letter keeps its real part. -/
theorem halfTurn_other_re (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val ≠ a.1.val)
    (hk' : k.val ≠ a.1.val + 1) (s : ℝ) : (halfTurn a k s).re = k.val := by
  rw [halfTurn_other a hk hk', Complex.natCast_re]

/-- During a letter the imaginary part of a point is bounded by half the bump of the
crossing. -/
theorem abs_halfTurn_im_le (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    |(halfTurn a k s).im| ≤ crossBump s / 2 := by
  have h0 := crossBump_nonneg s
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_left_im a hk]
    cases a.2
    · rw [cond_false, abs_neg, abs_of_nonneg (by linarith)]
    · rw [cond_true, abs_of_nonneg (by linarith)]
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_right_im a hk']
      cases a.2
      · rw [cond_false, abs_of_nonneg (by linarith)]
      · rw [cond_true, abs_neg, abs_of_nonneg (by linarith)]
    · rw [halfTurn_other_im a hk hk', abs_zero]
      linarith

/-! ### Bounds for the second coordinate of a strand -/

/-- The second coordinate of a strand is small just below the top of the braid. -/
theorem abs_strand_im_le_smoothTransition (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    |(strand w k s).im| ≤ Real.pi / 2 * Real.smoothTransition s := by
  cases w with
  | nil =>
    rw [strand_nil, Complex.natCast_im, abs_zero]
    exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg s)
  | cons a w =>
    rcases le_or_gt s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs]
      have h1 := abs_halfTurn_im_le a k s
      have h2 := crossBump_le s
      linarith
    · rw [Real.smoothTransition.one_of_one_le hs.le, mul_one]
      have h1 := strand_abs_im_le (a :: w) k s
      have h2 := Real.two_le_pi
      linarith

/-- The second coordinate of a strand is small just above the bottom of the braid, and above any
level below the bottom. -/
theorem abs_strand_im_le_smoothTransition_sub (w : List (Fin (n - 1) × Bool)) (k : Fin n)
    (s : ℝ) (m : ℕ) (hm : w.length ≤ m) :
    |(strand w k s).im| ≤ Real.pi / 2 * Real.smoothTransition (m - s) := by
  induction w generalizing k s m with
  | nil =>
    rw [strand_nil, Complex.natCast_im, abs_zero]
    exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  | cons a w ih =>
    rw [List.length_cons] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : w.length ≤ m' := by omega
    rcases le_or_gt s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs]
      have h1 := abs_halfTurn_im_le a k s
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · subst h0
        have h2 := crossBump_le' s
        have h3 : ((0 + 1 : ℕ) : ℝ) - s = 1 - s := by norm_num
        rw [h3]
        linarith
      · have h2 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) - s := by
          have : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast h0
          push_cast
          linarith
        rw [Real.smoothTransition.one_of_one_le h2, mul_one]
        have h3 := crossBump_nonneg s
        have h4 : crossBump s ≤ 1 := Real.sin_le_one _
        have h5 := Real.two_le_pi
        linarith
    · rw [strand_cons_of_one_le a w k hs.le]
      have h1 := ih (BraidGroup.adjSwap n a.1 k) (s - 1) m' hm'
      have h2 : ((m' + 1 : ℕ) : ℝ) - s = (m' : ℝ) - (s - 1) := by push_cast; ring
      rw [h2]
      exact h1

/-! ### The separating bump -/

/-- A smooth bump on the line that is positive exactly on the open interval `(0, m)` and that
dominates the second coordinates of the strands of every word of at most `m` letters. -/
noncomputable def layerBump (m : ℕ) (s : ℝ) : ℝ :=
  8 * (Real.smoothTransition s * Real.smoothTransition (m - s))

theorem layerBump_nonneg (m : ℕ) (s : ℝ) : 0 ≤ layerBump m s :=
  mul_nonneg (by norm_num)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

theorem layerBump_of_nonpos (m : ℕ) {s : ℝ} (hs : s ≤ 0) : layerBump m s = 0 := by
  rw [layerBump, Real.smoothTransition.zero_of_nonpos hs, zero_mul, mul_zero]

theorem layerBump_of_le (m : ℕ) {s : ℝ} (hs : (m : ℝ) ≤ s) : layerBump m s = 0 := by
  rw [layerBump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs), mul_zero, mul_zero]

theorem layerBump_pos (m : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < m) : 0 < layerBump m s :=
  mul_pos (by norm_num)
    (mul_pos (Real.smoothTransition.pos_of_pos hs)
      (Real.smoothTransition.pos_of_pos (sub_pos.2 hs')))

theorem contDiff_layerBump (m : ℕ) : ContDiff ℝ ∞ (layerBump m) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The second coordinate of a strand of a word of at most `m` letters, `m ≥ 2`, is bounded by
`π / 16` times the separating bump, hence by a quarter of it. -/
theorem abs_strand_im_le_layerBump (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) (m : ℕ)
    (hm : w.length ≤ m) (hm2 : 2 ≤ m) : |(strand w k s).im| ≤ Real.pi / 16 * layerBump m s := by
  have h4 : Real.pi / 16 * layerBump m s =
      Real.pi / 2 * (Real.smoothTransition s * Real.smoothTransition (m - s)) := by
    rw [layerBump]
    ring
  rw [h4]
  rcases le_or_gt s 1 with hs | hs
  · have h1 : (1 : ℝ) ≤ (m : ℝ) - s := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, mul_one]
    exact abs_strand_im_le_smoothTransition w k s
  · rw [Real.smoothTransition.one_of_one_le hs.le, one_mul]
    exact abs_strand_im_le_smoothTransition_sub w k s m hm

/-! ### Layered words -/

/-- A braid word is layered with respect to a ranking `ρ` of the points `0, …, n - 1` (the
starting points of its strands) if, at every letter, the strand that passes behind the other has
the strictly higher rank: for a generator this is the strand coming from the left, for the
inverse of a generator the strand coming from the right. After a letter the ranking is carried
along with the strands. -/
def StrictLayered : List (Fin (n - 1) × Bool) → (Fin n → ℤ) → Prop
  | [], _ => True
  | a :: w, ρ =>
    (∀ k k' : Fin n, k.val = a.1.val → k'.val = a.1.val + 1 →
      if a.2 then ρ k' < ρ k else ρ k < ρ k') ∧
    StrictLayered w fun k => ρ (BraidGroup.adjSwap n a.1 k)

theorem strictLayered_nil (ρ : Fin n → ℤ) :
    StrictLayered ([] : List (Fin (n - 1) × Bool)) ρ :=
  trivial

/-- In a layered word two strands of the same rank never exchange their places: the one that
starts on the left stays on the left at every depth. -/
theorem StrictLayered.re_lt {w : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (h : StrictLayered w ρ) {k k' : Fin n} (hρ : ρ k = ρ k') (hk : k.val < k'.val) (s : ℝ) :
    (strand w k s).re < (strand w k' s).re := by
  induction w generalizing ρ k k' s with
  | nil =>
    rw [strand_nil, strand_nil, Complex.natCast_re, Complex.natCast_re]
    exact_mod_cast hk
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := h
    have hex : ¬(k.val = a.1.val ∧ k'.val = a.1.val + 1) := by
      rintro ⟨e1, e2⟩
      have h3 := h1 k k' e1 e2
      rw [hρ] at h3
      split_ifs at h3 <;> exact lt_irrefl _ h3
    rcases le_or_gt s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs, strand_cons_of_le a w k' hs]
      by_cases e1 : k.val = a.1.val
      · have e2 : k'.val ≠ a.1.val := by omega
        have e3 : k'.val ≠ a.1.val + 1 := fun e3 => hex ⟨e1, e3⟩
        rw [halfTurn_other_re a e2 e3]
        have h3 := (halfTurn_left_re a e1 s).2
        have h4 : (a.1.val : ℝ) + 2 ≤ (k'.val : ℝ) := by
          have : a.1.val + 2 ≤ k'.val := by omega
          exact_mod_cast this
        linarith
      · by_cases e2 : k.val = a.1.val + 1
        · have e3 : k'.val ≠ a.1.val := by omega
          have e4 : k'.val ≠ a.1.val + 1 := by omega
          rw [halfTurn_other_re a e3 e4]
          have h3 := (halfTurn_right_re a e2 s).2
          have h4 : (a.1.val : ℝ) + 2 ≤ (k'.val : ℝ) := by
            have : a.1.val + 2 ≤ k'.val := by omega
            exact_mod_cast this
          linarith
        · rw [halfTurn_other_re a e1 e2]
          by_cases e3 : k'.val = a.1.val
          · have h3 := (halfTurn_left_re a e3 s).1
            have h4 : (k.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by
              have : k.val + 1 ≤ a.1.val := by omega
              exact_mod_cast this
            linarith
          · by_cases e4 : k'.val = a.1.val + 1
            · have h3 := (halfTurn_right_re a e4 s).1
              have h4 : (k.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by
                have : k.val + 1 ≤ a.1.val := by omega
                exact_mod_cast this
              linarith
            · rw [halfTurn_other_re a e3 e4]
              exact_mod_cast hk
    · rw [strand_cons_of_one_le a w k hs.le, strand_cons_of_one_le a w k' hs.le]
      apply ih h2
      · simp only [adjSwap_adjSwap]
        exact hρ
      · rw [adjSwap_val, adjSwap_val]
        split_ifs <;> omega

/-- In a layered word, where two strands have the same first coordinate the one of higher rank
is behind the other. -/
theorem StrictLayered.im_le_of_re_eq {w : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (h : StrictLayered w ρ) {k k' : Fin n} (hρ : ρ k' < ρ k) (s : ℝ)
    (hre : (strand w k s).re = (strand w k' s).re) : (strand w k' s).im ≤ (strand w k s).im := by
  induction w generalizing ρ k k' s with
  | nil =>
    rw [strand_nil, strand_nil, Complex.natCast_im, Complex.natCast_im]
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := h
    rcases le_or_gt s 1 with hs | hs
    · rw [strand_cons_of_le a w k hs, strand_cons_of_le a w k' hs] at hre ⊢
      have h0 := crossBump_nonneg s
      have hint : ∀ {κ κ' : Fin n}, (κ.val = a.1.val ∨ κ.val = a.1.val + 1) →
          κ'.val ≠ a.1.val → κ'.val ≠ a.1.val + 1 →
          (halfTurn a κ s).re ≠ (halfTurn a κ' s).re := by
        intro κ κ' hκ e1 e2 heq
        rw [halfTurn_other_re a e1 e2] at heq
        have hb : (a.1.val : ℝ) ≤ (κ'.val : ℝ) ∧ (κ'.val : ℝ) ≤ (a.1.val : ℝ) + 1 := by
          rcases hκ with hκ | hκ
          · have := halfTurn_left_re a hκ s
            rw [heq] at this
            exact this
          · have := halfTurn_right_re a hκ s
            rw [heq] at this
            exact this
        have hb1 : a.1.val ≤ κ'.val := by exact_mod_cast hb.1
        have hb2 : κ'.val ≤ a.1.val + 1 := by exact_mod_cast hb.2
        omega
      by_cases e1 : k.val = a.1.val
      · by_cases e2 : k'.val = a.1.val
        · have : k = k' := Fin.ext (e1.trans e2.symm)
          rw [this]
        · by_cases e3 : k'.val = a.1.val + 1
          · have h3 := h1 k k' e1 e3
            rw [halfTurn_left_im a e1, halfTurn_right_im a e3]
            cases hb : a.2
            · rw [hb] at h3
              simp only [Bool.false_eq_true, if_false] at h3
              exact absurd hρ (not_lt.2 h3.le)
            · simp only [cond_true]
              linarith
          · exact absurd hre (hint (Or.inl e1) e2 e3)
      · by_cases e2 : k.val = a.1.val + 1
        · by_cases e3 : k'.val = a.1.val
          · have h3 := h1 k' k e3 e2
            rw [halfTurn_right_im a e2, halfTurn_left_im a e3]
            cases hb : a.2
            · simp only [cond_false]
              linarith
            · rw [hb] at h3
              simp only [if_true] at h3
              exact absurd hρ (not_lt.2 h3.le)
          · by_cases e4 : k'.val = a.1.val + 1
            · have : k = k' := Fin.ext (e2.trans e4.symm)
              rw [this]
            · exact absurd hre (hint (Or.inr e2) e3 e4)
        · by_cases e3 : k'.val = a.1.val
          · exact absurd hre.symm (hint (Or.inl e3) e1 e2)
          · by_cases e4 : k'.val = a.1.val + 1
            · exact absurd hre.symm (hint (Or.inr e4) e1 e2)
            · rw [halfTurn_other_im a e1 e2, halfTurn_other_im a e3 e4]
    · rw [strand_cons_of_one_le a w k hs.le, strand_cons_of_one_le a w k' hs.le] at hre ⊢
      apply ih h2 _ _ hre
      simp only [adjSwap_adjSwap]
      exact hρ

/-! ### The separated strands -/

/-- The strands of the word `w` separated according to the ranking `ρ`: the strand that starts
at `k` is pushed back (in the direction of the second coordinate) by `ρ k` times the separating
bump of length `m`. -/
noncomputable def layeredStrand (w : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ)
    (k : Fin n) (s : ℝ) : ℂ :=
  ⟨(strand w k s).re, (strand w k s).im + ρ k * layerBump m s⟩

@[simp]
theorem layeredStrand_re (w : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ) (k : Fin n)
    (s : ℝ) : (layeredStrand w ρ m k s).re = (strand w k s).re :=
  rfl

@[simp]
theorem layeredStrand_im (w : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) (m : ℕ) (k : Fin n)
    (s : ℝ) : (layeredStrand w ρ m k s).im = (strand w k s).im + ρ k * layerBump m s :=
  rfl

/-- Outside the open interval `(0, m)` the separated strands are the strands. -/
theorem layeredStrand_of_layerBump_eq_zero (w : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ)
    (m : ℕ) (k : Fin n) {s : ℝ} (hs : layerBump m s = 0) :
    layeredStrand w ρ m k s = strand w k s := by
  apply Complex.ext
  · rfl
  · simp [hs]

/-- First and third step: in a layered word the strands and the separated strands have the same
order pattern at every depth. -/
theorem sameOrderPattern_strand_layeredStrand {w : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (h : StrictLayered w ρ) (m : ℕ) (s : ℝ) :
    SameOrderPattern (fun k => strand w k s) (fun k => layeredStrand w ρ m k s) := by
  intro k k' hk
  simp only [layeredStrand_re, layeredStrand_im]
  by_cases hre : (strand w k s).re = (strand w k' s).re
  · right
    have him : (strand w k s).im ≠ (strand w k' s).im := fun him =>
      hk (strand_injective w s (Complex.ext hre him))
    have hB := layerBump_nonneg m s
    rcases lt_trichotomy (ρ k) (ρ k') with hρ | hρ | hρ
    · have h1 := h.im_le_of_re_eq hρ s hre.symm
      have h2 : (strand w k s).im - (strand w k' s).im < 0 :=
        sub_neg.2 (lt_of_le_of_ne h1 him)
      have h3 : ((ρ k : ℝ) - ρ k') * layerBump m s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (by exact_mod_cast hρ.le)) hB
      nlinarith
    · rw [hρ]
      have h2 : (strand w k s).im - (strand w k' s).im ≠ 0 := sub_ne_zero.2 him
      have h3 := mul_self_pos.2 h2
      nlinarith
    · have h1 := h.im_le_of_re_eq hρ s hre
      have h2 : 0 < (strand w k s).im - (strand w k' s).im :=
        sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm him))
      have h3 : 0 ≤ ((ρ k : ℝ) - ρ k') * layerBump m s :=
        mul_nonneg (sub_nonneg.2 (by exact_mod_cast hρ.le)) hB
      nlinarith
  · left
    exact mul_self_pos.2 (sub_ne_zero.2 hre)

/-- Where the separating bump is positive, the separated strands of a word of at most `m`
letters are strictly ordered in the second coordinate by their ranks. -/
theorem layeredStrand_im_lt (w : List (Fin (n - 1) × Bool)) (ρ : Fin n → ℤ) {m : ℕ}
    (hm : w.length ≤ m) (hm2 : 2 ≤ m) {k k' : Fin n} (hρ : ρ k' < ρ k) {s : ℝ}
    (hs : 0 < layerBump m s) :
    (layeredStrand w ρ m k' s).im < (layeredStrand w ρ m k s).im := by
  simp only [layeredStrand_im]
  have h1 := abs_le.1 (abs_strand_im_le_layerBump w k s m hm hm2)
  have h2 := abs_le.1 (abs_strand_im_le_layerBump w k' s m hm hm2)
  have h3 : (ρ k' : ℝ) + 1 ≤ ρ k := by exact_mod_cast hρ
  have h4 := Real.pi_le_four
  have h5 := Real.pi_pos
  nlinarith

/-- Second step: the separated strands of two words that are layered with respect to the same
ranking and have the same permutation have the same order pattern at every depth. -/
theorem sameOrderPattern_layeredStrand {w w' : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ}
    (h : StrictLayered w ρ) (h' : StrictLayered w' ρ) (hperm : strandPerm w = strandPerm w')
    {m : ℕ} (hm : w.length ≤ m) (hm' : w'.length ≤ m) (hm2 : 2 ≤ m) (s : ℝ) :
    SameOrderPattern (fun k => layeredStrand w ρ m k s) (fun k => layeredStrand w' ρ m k s) := by
  rcases (layerBump_nonneg m s).eq_or_lt with h0 | hpos
  · have hs : s ≤ 0 ∨ (m : ℝ) ≤ s := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact absurd h0.symm (layerBump_pos m hcon.1 hcon.2).ne'
    have heq : (fun k => layeredStrand w' ρ m k s) = fun k => layeredStrand w ρ m k s := by
      funext k
      rw [layeredStrand_of_layerBump_eq_zero w' ρ m k h0.symm,
        layeredStrand_of_layerBump_eq_zero w ρ m k h0.symm]
      rcases hs with hs | hs
      · rw [strand_of_nonpos w' k hs, strand_of_nonpos w k hs]
      · have e1 : (w.length : ℝ) ≤ s := le_trans (by exact_mod_cast hm) hs
        have e2 : (w'.length : ℝ) ≤ s := le_trans (by exact_mod_cast hm') hs
        rw [strand_of_length_le w' k e2, strand_of_length_le w k e1, hperm]
    rw [heq]
    apply sameOrderPattern_self
    intro k k' hkk
    simp only at hkk
    rw [layeredStrand_of_layerBump_eq_zero w ρ m k h0.symm,
      layeredStrand_of_layerBump_eq_zero w ρ m k' h0.symm] at hkk
    exact strand_injective w s hkk
  · intro k k' hk
    rcases lt_trichotomy (ρ k) (ρ k') with hρ | hρ | hρ
    · right
      have h1 := layeredStrand_im_lt w ρ hm hm2 hρ hpos
      have h2 := layeredStrand_im_lt w' ρ hm' hm2 hρ hpos
      nlinarith
    · left
      simp only [layeredStrand_re]
      rcases lt_or_gt_of_ne (show k.val ≠ k'.val from fun e => hk (Fin.ext e)) with hlt | hlt
      · have h1 := h.re_lt hρ hlt s
        have h2 := h'.re_lt hρ hlt s
        nlinarith
      · have h1 := h.re_lt hρ.symm hlt s
        have h2 := h'.re_lt hρ.symm hlt s
        nlinarith
    · right
      have h1 := layeredStrand_im_lt w ρ hm hm2 hρ hpos
      have h2 := layeredStrand_im_lt w' ρ hm' hm2 hρ hpos
      nlinarith

end Braid
