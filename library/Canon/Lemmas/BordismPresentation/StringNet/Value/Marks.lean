import Canon.Lemmas.BordismPresentation.StringNet.Value.Ccw
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angles from a mark

Seen from a point, the angle counted counterclockwise from the opposite of a mark, as the order
condition of a cut uses it, orders the other points as the cyclic order after the mark does.
-/

namespace BordismPresentation.StringNets

open scoped ComplexConjugate

/-- Scaling by `conj u` does not change the cyclic order of three vectors. -/
theorem ccwVec_div_iff {u a b c : ℂ} (hu : u ≠ 0) :
    CcwVec (a / u) (b / u) (c / u) ↔ CcwVec a b c := by
  have key : ∀ x y : ℂ, cross (x / u) (y / u) = cross x y / Complex.normSq u := by
    intro x y
    rw [cross_eq_im, cross_eq_im, map_div₀, div_mul_div_comm, mul_comm (conj u) u,
      Complex.mul_conj, Complex.div_ofReal_im]
  simp [CcwVec, key, div_pos_iff_of_pos_right (Complex.normSq_pos.2 hu)]

theorem cross_eq_norm_mul_sin (a b : ℂ) :
    cross a b = ‖a‖ * ‖b‖ * Real.sin (b.arg - a.arg) := by
  have ha := Complex.norm_mul_cos_arg a
  have hb := Complex.norm_mul_cos_arg b
  have ha' := Complex.norm_mul_sin_arg a
  have hb' := Complex.norm_mul_sin_arg b
  rw [Real.sin_sub, cross, ← ha, ← hb, ← ha', ← hb']
  ring

/-- For two vectors on one side of the real axis the argument increases with a positive turn. -/
theorem arg_lt_arg_iff_cross {a b : ℂ} (h : (0 < a.im ∧ 0 < b.im) ∨ (a.im < 0 ∧ b.im < 0)) :
    a.arg < b.arg ↔ 0 < cross a b := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have hd : -Real.pi < b.arg - a.arg ∧ b.arg - a.arg < Real.pi := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Complex.arg_nonneg_iff.2 h1.le
      have := Complex.arg_nonneg_iff.2 h2.le
      have : a.arg ≠ Real.pi := fun e => h1.ne' (Complex.arg_eq_pi_iff.1 e).2
      have : b.arg ≠ Real.pi := fun e => h2.ne' (Complex.arg_eq_pi_iff.1 e).2
      have := (Complex.arg_le_pi a).lt_of_ne ‹_›
      have := (Complex.arg_le_pi b).lt_of_ne ‹_›
      constructor <;> linarith
    · have := Complex.arg_neg_iff.2 h1
      have := Complex.arg_neg_iff.2 h2
      have := Complex.neg_pi_lt_arg a
      have := Complex.neg_pi_lt_arg b
      constructor <;> linarith
  rw [cross_eq_norm_mul_sin]
  have hn : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hb)
  rw [mul_pos_iff_of_pos_left hn]
  constructor
  · intro hl
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) hd.2
  · intro hs
    by_contra hl
    have : Real.sin (b.arg - a.arg) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) hd.1.le
    linarith

theorem key_lt_iff_ccwVec_one {a b : ℂ} (ha : ¬ SameRay ℝ (1 : ℂ) a)
    (hb : ¬ SameRay ℝ (1 : ℂ) b) : (-a).arg < (-b).arg ↔ CcwVec 1 a b := by
  have real : ∀ {x : ℂ}, ¬ SameRay ℝ (1 : ℂ) x → x.im = 0 → x.re < 0 := by
    intro x hx hi
    by_contra h
    refine hx ?_
    have : x = x.re • (1 : ℂ) := Complex.ext (by simp) (by simp [hi])
    rw [this]
    exact SameRay.sameRay_nonneg_smul_right _ (not_lt.1 h)
  have c1 : cross 1 a = a.im := by simp [cross]
  have c2 : cross b 1 = -b.im := by simp [cross]
  simp only [CcwVec, c1, c2]
  have zero : ∀ {x : ℂ}, x.im = 0 → x.re < 0 → (-x).arg = 0 := fun hi hr =>
    Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [hi]⟩
  have up : ∀ {x : ℂ}, 0 < x.im → (-x).arg = x.arg - Real.pi := fun h =>
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos h
  have down : ∀ {x : ℂ}, x.im < 0 → (-x).arg = x.arg + Real.pi := fun h =>
    Complex.arg_neg_eq_arg_add_pi_of_im_neg h
  have neg : ∀ {x : ℂ}, 0 < x.im → (-x).arg < 0 := fun h =>
    Complex.arg_neg_iff.2 (by simp; linarith)
  have pos : ∀ {x : ℂ}, x.im < 0 → 0 < (-x).arg := by
    intro x h
    rw [down h]
    linarith [Complex.neg_pi_lt_arg x]
  rcases lt_trichotomy 0 a.im with a1 | a1 | a1 <;> rcases lt_trichotomy 0 b.im with b1 | b1 | b1
  · rw [up a1, up b1, sub_lt_sub_iff_right, arg_lt_arg_iff_cross (.inl ⟨a1, b1⟩)]
    constructor
    · exact fun h => .inl ⟨a1, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> linarith
  · have := real hb b1.symm
    have h : 0 < cross a b := by simp only [cross, ← b1]; nlinarith
    exact ⟨fun _ => .inl ⟨a1, h⟩, fun _ => by rw [zero b1.symm this]; exact neg a1⟩
  · exact ⟨fun _ => .inr (.inr ⟨by linarith, a1⟩), fun _ => (neg a1).trans (pos b1)⟩
  · have := real ha a1.symm
    have := neg b1
    have : cross a b < 0 := by simp only [cross, ← a1]; nlinarith
    rw [zero a1.symm ‹_›]
    constructor
    · intro h; linarith
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩) <;> linarith
  · have := real ha a1.symm
    have := real hb b1.symm
    rw [zero a1.symm ‹_›, zero b1.symm ‹_›]
    constructor
    · intro h; linarith
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · have := real ha a1.symm
    have h : 0 < cross a b := by simp only [cross, ← a1]; nlinarith
    exact ⟨fun _ => .inr (.inl ⟨h, by linarith⟩),
      fun _ => by rw [zero a1.symm this]; exact pos b1⟩
  · have := (neg b1).trans (pos a1)
    constructor
    · intro h; linarith
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · have := real hb b1.symm
    have := pos a1
    rw [zero b1.symm ‹_›]
    constructor
    · intro h; linarith
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · rw [down a1, down b1, add_lt_add_iff_right, arg_lt_arg_iff_cross (.inr ⟨a1, b1⟩)]
    constructor
    · exact fun h => .inr (.inl ⟨h, by linarith⟩)
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩) <;> linarith

/-- The order by the angle from the opposite of a mark is the cyclic order after the mark. -/
theorem key_lt_iff {m s a b : ℂ} (ha : ¬ SameRay ℝ (s - m) (a - m))
    (hb : ¬ SameRay ℝ (s - m) (b - m)) :
    (-((a - m) / (s - m))).arg < (-((b - m) / (s - m))).arg ↔ Ccw m s a b := by
  have hu : s - m ≠ 0 := fun h => ha (h ▸ SameRay.zero_left _)
  have h1 : (s - m) / (s - m) = 1 := div_self hu
  have hr : ∀ x : ℂ, ¬ SameRay ℝ (s - m) x → ¬ SameRay ℝ (1 : ℂ) (x / (s - m)) := by
    intro x hx h
    obtain ⟨r, hr, hrx⟩ := h.exists_nonneg_left (one_ne_zero)
    refine hx ?_
    have : x = r • (s - m) := by
      have := congrArg (· * (s - m)) hrx
      simpa [div_mul_cancel₀ _ hu] using this.symm
    rw [this]
    exact SameRay.sameRay_nonneg_smul_right _ hr
  rw [key_lt_iff_ccwVec_one (hr _ ha) (hr _ hb), Ccw, ← ccwVec_div_iff hu (a := s - m), h1]

end BordismPresentation.StringNets
