import Canon.Lemmas.Braid.Geometric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Symmetries of the geometric braid of a word

The values of the strands half way through a letter, the handedness of the two crossings, and
the two mirror images of the geometric braid of a word: replacing every letter by its inverse
reflects the braid in the plane of the picture, and passing to the inverse word reflects it in a
horizontal plane.
-/

namespace Braid

open scoped ContDiff

variable {n : ℕ}

/-- The strand of a one-letter word is the half turn of that letter. -/
theorem strand_singleton (a : Fin (n - 1) × Bool) (k : Fin n) (t : ℝ) :
    strand [a] k t = halfTurn a k t := by
  rcases le_or_gt t 1 with ht | ht
  · exact strand_cons_of_le a [] k ht
  · rw [strand_cons_of_one_le a [] k ht.le, strand_nil, halfTurn_of_one_le a k ht.le]

/-! ### Mirror images and the sign of a crossing -/

/-- The turning angle of the inverse of a letter is the opposite angle. -/
theorem turnAngle_not (b : Bool) (s : ℝ) : turnAngle (!b) s = -turnAngle b s := by
  cases b <;> simp [turnAngle]

/-- The turning angle of a generator lies between `-π` and `0`. -/
theorem turnAngle_true_mem (s : ℝ) : -Real.pi ≤ turnAngle true s ∧ turnAngle true s ≤ 0 := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have hpi := Real.pi_pos
  simp only [turnAngle, cond_true]
  constructor <;> nlinarith

/-- The half turn of the inverse of a letter is the mirror image, in the plane of the picture, of
the half turn of the letter. -/
theorem halfTurn_not (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    halfTurn (a.1, !a.2) k s = (starRingEnd ℂ) (halfTurn a k s) := by
  have hexp : Complex.exp (turnAngle (!a.2) s * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (turnAngle a.2 s * Complex.I)) := by
    rw [← Complex.exp_conj, turnAngle_not]
    simp
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_left (a.1, !a.2) hk, halfTurn_left a hk, hexp]
    simp [Complex.conj_ofNat]
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_right (a.1, !a.2) hk', halfTurn_right a hk', hexp]
      simp [Complex.conj_ofNat]
    · rw [halfTurn_other (a.1, !a.2) hk hk', halfTurn_other a hk hk']
      simp

/-- The strands of the word in which every letter is replaced by its inverse are the mirror images,
in the plane of the picture, of the strands of the word. -/
theorem strand_map_not (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    strand (w.map fun a => (a.1, !a.2)) k t = (starRingEnd ℂ) (strand w k t) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, strand_cons, strand_cons]
    split_ifs
    · exact halfTurn_not a k t
    · exact ih _ _

/-- During a generator the point that starts on the left passes on the far side. -/
theorem halfTurn_true_left_im_nonneg (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val)
    (s : ℝ) : 0 ≤ (halfTurn (i, true) k s).im := by
  have h := turnAngle_true_mem s
  have hsin : Real.sin (turnAngle true s) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le h.2 h.1
  rw [halfTurn_left (i, true) hk]
  simp [Complex.exp_ofReal_mul_I_im]
  linarith

/-- During a generator the point that starts on the right passes on the viewer's side. -/
theorem halfTurn_true_right_im_nonpos (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val + 1)
    (s : ℝ) : (halfTurn (i, true) k s).im ≤ 0 := by
  have h := turnAngle_true_mem s
  have hsin : Real.sin (turnAngle true s) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le h.2 h.1
  rw [halfTurn_right (i, true) hk]
  simp [Complex.exp_ofReal_mul_I_im]
  linarith

/-- The cosine of the turning angle is positive in the first half of the half turn and negative
in the second half. -/
theorem cos_turnAngle_mul_nonneg (b : Bool) (s : ℝ) :
    0 ≤ Real.cos (turnAngle b s) * (1 / 2 - s) := by
  have hpi := Real.pi_pos
  have hcos : Real.cos (turnAngle b s) = Real.cos (Real.pi * Real.smoothTransition s) := by
    cases b
    · simp [turnAngle]
    · simp only [turnAngle, cond_true, neg_mul, Real.cos_neg]
  rw [hcos]
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  rcases le_total s (1 / 2) with hs | hs
  · have hst : Real.smoothTransition s ≤ 1 / 2 := by
      rcases hs.eq_or_lt with rfl | hs'
      · exact Real.smoothTransition_half.le
      · exact (Real.smoothTransition_lt_half hs').le
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩) (by linarith)
  · have hst : 1 / 2 ≤ Real.smoothTransition s := by
      rcases hs.eq_or_lt with rfl | hs'
      · exact Real.smoothTransition_half.ge
      · exact (Real.half_lt_smoothTransition hs').le
    exact mul_nonneg_of_nonpos_of_nonpos
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)) (by linarith)

/-- The handedness of a generator: in the first half of the half turn a moving point is to the
left of the axis and behind it, or to the right of the axis and in front of it; in the second half
it is the other way round. -/
theorem halfTurn_true_handed (i : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    ((halfTurn (i, true) k s).re - ((i.val : ℝ) + 1 / 2)) * (halfTurn (i, true) k s).im *
      (1 / 2 - s) ≤ 0 := by
  have h := turnAngle_true_mem s
  have hsin : Real.sin (turnAngle true s) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le h.2 h.1
  have hcos := cos_turnAngle_mul_nonneg true s
  by_cases hk : k.val = i.val
  · rw [halfTurn_left (i, true) hk]
    simp [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    nlinarith [mul_nonneg hcos (neg_nonneg.2 hsin)]
  · by_cases hk' : k.val = i.val + 1
    · rw [halfTurn_right (i, true) hk']
      simp [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      nlinarith [mul_nonneg hcos (neg_nonneg.2 hsin)]
    · rw [halfTurn_other (i, true) hk hk']
      simp


/-! ### Values half way through a letter -/

/-- A quarter turn clockwise. -/
theorem exp_turnAngle_true_half :
    Complex.exp (turnAngle true (1 / 2) * Complex.I) = -Complex.I := by
  rw [turnAngle_true_half]
  have h : ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- A quarter turn counterclockwise. -/
theorem exp_turnAngle_false_half :
    Complex.exp (turnAngle false (1 / 2) * Complex.I) = Complex.I := by
  rw [turnAngle_false_half]
  have h : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Half way through a generator the point that started on the left is behind the axis of the
half turn. -/
theorem halfTurn_true_left_half (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val) :
    halfTurn (i, true) k (1 / 2) = (i.val : ℂ) + 1 / 2 + 1 / 2 * Complex.I := by
  rw [halfTurn_left (i, true) hk, exp_turnAngle_true_half]
  ring

/-- Half way through a generator the point that started on the right is in front of the axis of
the half turn. -/
theorem halfTurn_true_right_half (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val + 1) :
    halfTurn (i, true) k (1 / 2) = (i.val : ℂ) + 1 / 2 - 1 / 2 * Complex.I := by
  rw [halfTurn_right (i, true) hk, exp_turnAngle_true_half]
  ring

/-- Half way through the inverse of a generator the point that started on the left is in front of
the axis of the half turn. -/
theorem halfTurn_false_left_half (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val) :
    halfTurn (i, false) k (1 / 2) = (i.val : ℂ) + 1 / 2 - 1 / 2 * Complex.I := by
  rw [halfTurn_left (i, false) hk, exp_turnAngle_false_half]

/-- Half way through the inverse of a generator the point that started on the right is behind the
axis of the half turn. -/
theorem halfTurn_false_right_half (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val + 1) :
    halfTurn (i, false) k (1 / 2) = (i.val : ℂ) + 1 / 2 + 1 / 2 * Complex.I := by
  rw [halfTurn_right (i, false) hk, exp_turnAngle_false_half]

/-- During a letter the two moving points are opposite to each other with respect to the axis of
the half turn. -/
theorem halfTurn_left_add_right (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k.val = a.1.val)
    (hk' : k'.val = a.1.val + 1) (s : ℝ) :
    halfTurn a k s + halfTurn a k' s = 2 * (a.1.val : ℂ) + 1 := by
  rw [halfTurn_left a hk, halfTurn_right a hk']
  ring

/-- During a letter the point that starts on the left stays at distance `1 / 2` from the axis of
the half turn. -/
theorem norm_halfTurn_left_sub (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val)
    (s : ℝ) : ‖halfTurn a k s - ((a.1.val : ℂ) + 1 / 2)‖ = 1 / 2 := by
  rw [halfTurn_left a hk]
  have h : (a.1.val : ℂ) + 1 / 2 - 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) -
      ((a.1.val : ℂ) + 1 / 2) = -(1 / 2) * Complex.exp (turnAngle a.2 s * Complex.I) := by ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- During a letter the point that starts on the right stays at distance `1 / 2` from the axis of
the half turn. -/
theorem norm_halfTurn_right_sub (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1)
    (s : ℝ) : ‖halfTurn a k s - ((a.1.val : ℂ) + 1 / 2)‖ = 1 / 2 := by
  rw [halfTurn_right a hk]
  have h : (a.1.val : ℂ) + 1 / 2 + 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) -
      ((a.1.val : ℂ) + 1 / 2) = 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I) := by ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-! ### Handedness -/

/-- The handedness of the inverse of a generator is opposite to that of the generator. -/
theorem halfTurn_false_handed (i : Fin (n - 1)) (k : Fin n) (s : ℝ) :
    0 ≤ ((halfTurn (i, false) k s).re - ((i.val : ℝ) + 1 / 2)) * (halfTurn (i, false) k s).im *
      (1 / 2 - s) := by
  have h := halfTurn_not (i, true) k s
  simp only [Bool.not_true] at h
  rw [h]
  have h' := halfTurn_true_handed i k s
  simp only [Complex.conj_re, Complex.conj_im]
  linarith

/-- A quarter of the way through a generator the point that started on the left has not reached
the axis and is strictly behind it. -/
theorem halfTurn_true_quarter_handed (i : Fin (n - 1)) {k : Fin n} (hk : k.val = i.val) :
    ((halfTurn (i, true) k (1 / 4)).re - ((i.val : ℝ) + 1 / 2)) *
      (halfTurn (i, true) k (1 / 4)).im * (1 / 2 - 1 / 4) < 0 := by
  have hpi := Real.pi_pos
  have h0 : 0 < Real.smoothTransition (1 / 4) := Real.smoothTransition.pos_of_pos (by norm_num)
  have h1 : Real.smoothTransition (1 / 4) < 1 / 2 := Real.smoothTransition_lt_half (by norm_num)
  have hθ : turnAngle true (1 / 4) = -(Real.pi * Real.smoothTransition (1 / 4)) := by
    simp [turnAngle]
  have hsin : 0 < Real.sin (Real.pi * Real.smoothTransition (1 / 4)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hcos : 0 < Real.cos (Real.pi * Real.smoothTransition (1 / 4)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hexp : Complex.exp (turnAngle true (1 / 4) * Complex.I) =
      (Real.cos (Real.pi * Real.smoothTransition (1 / 4)) : ℂ) -
        (Real.sin (Real.pi * Real.smoothTransition (1 / 4)) : ℂ) * Complex.I := by
    rw [hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  generalize Real.cos (Real.pi * Real.smoothTransition (1 / 4)) = c at hcos hexp
  generalize Real.sin (Real.pi * Real.smoothTransition (1 / 4)) = d at hsin hexp
  rw [halfTurn_left (i, true) hk, hexp]
  simp
  nlinarith [mul_pos hsin hcos]

/-! ### The braid of a single letter, mirror images -/

/-- The geometric braid of a generator is a right-handed half twist: a point of it that lies above
the middle height is to the left of the axis and behind it, or to the right of the axis and in
front of it, and the other way round below the middle height. -/
theorem geometricBraid_singleton_true_handed (i : Fin (n - 1)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ geometricBraid [(i, true)]) :
    (p 0 - ((i.val : ℝ) + 1 / 2)) * p 1 * (p 2 - 1 / 2) ≤ 0 := by
  obtain ⟨k, s, h0, h1, rfl⟩ := hp
  have h := halfTurn_true_handed i k s
  simp only [List.length_singleton, Nat.cast_one, one_mul, strand_singleton]
  have e : (1 : ℝ) - s - 1 / 2 = 1 / 2 - s := by ring
  change ((halfTurn (i, true) k s).re - ((i.val : ℝ) + 1 / 2)) * (halfTurn (i, true) k s).im *
    (1 - s - 1 / 2) ≤ 0
  rw [e]
  exact h

/-- The geometric braid of the inverse of a generator is a left-handed half twist: a point of it
that lies above the middle height is to the left of the axis and in front of it, or to the right
of the axis and behind it, and the other way round below the middle height. -/
theorem geometricBraid_singleton_false_handed (i : Fin (n - 1)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ geometricBraid [(i, false)]) :
    0 ≤ (p 0 - ((i.val : ℝ) + 1 / 2)) * p 1 * (p 2 - 1 / 2) := by
  obtain ⟨k, s, h0, h1, rfl⟩ := hp
  have h := halfTurn_false_handed i k s
  simp only [List.length_singleton, Nat.cast_one, one_mul, strand_singleton]
  have e : (1 : ℝ) - s - 1 / 2 = 1 / 2 - s := by ring
  change 0 ≤ ((halfTurn (i, false) k s).re - ((i.val : ℝ) + 1 / 2)) *
    (halfTurn (i, false) k s).im * (1 - s - 1 / 2)
  rw [e]
  exact h

/-- The geometric braids of a generator and of its inverse are different subsets of space. -/
theorem geometricBraid_singleton_true_ne_false (i : Fin (n - 1)) :
    geometricBraid [(i, true)] ≠ geometricBraid [(i, false)] := by
  intro h
  have hi : i.val < n := by have := i.isLt; omega
  have hp := strand_mem_geometricBraid [(i, true)] (⟨i.val, hi⟩ : Fin n) (s := 1 / 4)
    (by norm_num) (by norm_num)
  rw [h] at hp
  have h1 := geometricBraid_singleton_false_handed i hp
  have h2 := halfTurn_true_quarter_handed i (k := (⟨i.val, hi⟩ : Fin n)) rfl
  simp only [List.length_singleton, Nat.cast_one, one_mul, strand_singleton] at h1
  have e : (1 : ℝ) - 1 / 4 - 1 / 2 = 1 / 2 - 1 / 4 := by norm_num
  change 0 ≤ ((halfTurn (i, true) (⟨i.val, hi⟩ : Fin n) (1 / 4)).re - ((i.val : ℝ) + 1 / 2)) *
    (halfTurn (i, true) (⟨i.val, hi⟩ : Fin n) (1 / 4)).im * (1 - 1 / 4 - 1 / 2) at h1
  rw [e] at h1
  linarith

/-- The geometric braid of the word in which every letter is replaced by its inverse is the mirror
image of the geometric braid of the word in the plane of the picture. -/
theorem mem_geometricBraid_map_not {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ geometricBraid (w.map fun a => (a.1, !a.2)) ↔ !₂[p 0, -p 1, p 2] ∈ geometricBraid w := by
  simp only [mem_geometricBraid, List.length_map, strand_map_not, Complex.conj_re,
    Complex.conj_im]
  constructor
  · rintro ⟨k, s, h0, h1, rfl⟩
    exact ⟨k, s, h0, h1, by simp⟩
  · rintro ⟨k, s, h0, h1, h⟩
    refine ⟨k, s, h0, h1, ?_⟩
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    simp at e0 e1 e2
    ext j
    fin_cases j
    · simpa using e0
    · simp
      linarith
    · simpa using e2

/-- Distinct strands, or distinct heights, give distinct points of the geometric braid: the braid
is the disjoint union of `n` arcs, each parametrised by its height. -/
theorem geometricBraid_param_injective (w : List (Fin (n - 1) × Bool)) :
    Function.Injective fun q : Fin n × ℝ =>
      (!₂[(strand w q.1 (w.length * q.2)).re, (strand w q.1 (w.length * q.2)).im, 1 - q.2] :
        EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨k, s⟩ ⟨k', s'⟩ h
  have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
  have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  simp at e0 e1 e2
  subst e2
  have hk : k = k' := strand_injective w (w.length * s) (Complex.ext e0 e1)
  rw [hk]

/-- Each strand of the geometric braid is a smooth curve when parametrised by its height. -/
theorem contDiff_geometricBraid_param (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ fun s : ℝ =>
      (!₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s] :
        EuclideanSpace ℝ (Fin 3)) := by
  have hs : ContDiff ℝ ∞ fun s : ℝ => strand w k (w.length * s) :=
    (contDiff_strand w k).comp (contDiff_const.mul contDiff_id)
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.comp hs
  · exact Complex.imCLM.contDiff.comp hs
  · exact (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (1 : ℝ) - s)

/-! ### The inverse word -/

/-- The half turn run backwards: at time `1 - s` the turning angle of a letter differs by half a
turn from the turning angle of the inverse letter at time `s`. -/
theorem exp_turnAngle_one_sub (b : Bool) (s : ℝ) :
    Complex.exp (turnAngle b (1 - s) * Complex.I) =
      -Complex.exp (turnAngle (!b) s * Complex.I) := by
  have h : (turnAngle b (1 - s) : ℂ) * Complex.I =
      (turnAngle (!b) s : ℂ) * Complex.I + (bif b then -(Real.pi : ℂ) else Real.pi) * Complex.I := by
    rw [turnAngle, turnAngle, Real.smoothTransition_one_sub]
    cases b <;> simp <;> ring
  rw [h, Complex.exp_add]
  cases b
  · simp [Complex.exp_pi_mul_I]
  · have : -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) := by ring
    simp [this, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The half turn of the inverse letter, started from the places that the letter has exchanged,
is the half turn of the letter run backwards. -/
theorem halfTurn_not_adjSwap (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) :
    halfTurn (a.1, !a.2) (BraidGroup.adjSwap n a.1 k) s = halfTurn a k (1 - s) := by
  by_cases hk : k.val = a.1.val
  · rw [halfTurn_right (a.1, !a.2) (adjSwap_val_left a.1 hk), halfTurn_left a hk,
      exp_turnAngle_one_sub]
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · rw [halfTurn_left (a.1, !a.2) (adjSwap_val_right a.1 hk'), halfTurn_right a hk',
        exp_turnAngle_one_sub]
      ring
    · have h1 := adjSwap_val_other a.1 hk hk'
      rw [halfTurn_other (a.1, !a.2) (by rw [h1]; exact hk) (by rw [h1]; exact hk'),
        halfTurn_other a hk hk', h1]

/-- The permutation of the strands of the inverse word is the inverse permutation. -/
theorem strandPerm_invRev (w : List (Fin (n - 1) × Bool)) :
    strandPerm (FreeGroup.invRev w) = (strandPerm w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [FreeGroup.invRev_cons, strandPerm_append, ih, strandPerm_cons]
    have h : strandPerm (FreeGroup.invRev [a]) = BraidGroup.adjSwap n a.1 := by
      simp [FreeGroup.invRev]
    have h2 : (BraidGroup.adjSwap n a.1)⁻¹ = BraidGroup.adjSwap n a.1 := by
      simp [BraidGroup.adjSwap]
    rw [h, mul_inv_rev, h2]

/-- The strands of the inverse word are the strands of the word run backwards: the geometric
braid of the inverse word is the mirror image of the geometric braid of the word in a horizontal
plane. -/
theorem strand_invRev (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    strand (FreeGroup.invRev w) (strandPerm w k) t = strand w k (w.length - t) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    have hlen : ((FreeGroup.invRev w).length : ℝ) = w.length := by
      rw [FreeGroup.invRev_length]
    have hsing : FreeGroup.invRev [a] = [(a.1, !a.2)] := by simp [FreeGroup.invRev]
    rw [FreeGroup.invRev_cons, strandPerm_cons, Equiv.Perm.mul_apply, List.length_cons]
    push_cast
    rcases le_total t w.length with ht | ht
    · rw [strand_append_of_le _ _ _ (by rw [hlen]; exact ht), ih,
        strand_cons_of_one_le a w k (by linarith)]
      congr 1
      ring
    · rw [strand_append_of_ge _ _ _ (by rw [hlen]; exact ht), strandPerm_invRev,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, hsing, strand_singleton, hlen,
        halfTurn_not_adjSwap,
        strand_cons_of_le a w k (by linarith)]
      congr 1
      ring

/-- The geometric braid of the inverse word is the mirror image of the geometric braid of the
word in the horizontal plane at the middle height. -/
theorem mem_geometricBraid_invRev {w : List (Fin (n - 1) × Bool)}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ geometricBraid (FreeGroup.invRev w) ↔ !₂[p 0, p 1, 1 - p 2] ∈ geometricBraid w := by
  have key : ∀ (v : List (Fin (n - 1) × Bool)) (q : EuclideanSpace ℝ (Fin 3)),
      q ∈ geometricBraid v → !₂[q 0, q 1, 1 - q 2] ∈ geometricBraid (FreeGroup.invRev v) := by
    rintro v q ⟨k, s, h0, h1, rfl⟩
    refine ⟨strandPerm v k, 1 - s, by linarith, by linarith, ?_⟩
    have e : ((FreeGroup.invRev v).length : ℝ) * (1 - s) = v.length - v.length * s := by
      rw [FreeGroup.invRev_length]
      ring
    rw [e, strand_invRev, sub_sub_cancel]
    simp
  constructor
  · intro hp
    have h := key _ _ hp
    rwa [FreeGroup.invRev_invRev] at h
  · intro hp
    have h := key _ _ hp
    have e : (!₂[(!₂[p 0, p 1, 1 - p 2] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[p 0, p 1, 1 - p 2] : EuclideanSpace ℝ (Fin 3)) 1,
        1 - (!₂[p 0, p 1, 1 - p 2] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = p := by
      ext j
      fin_cases j <;> simp
    rwa [e] at h

end Braid
