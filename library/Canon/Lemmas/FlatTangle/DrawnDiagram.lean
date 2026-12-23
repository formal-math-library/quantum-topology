/-
Every crossingless diagram is drawn by a flat tangle.
-/
import Canon.Lemmas.FlatTangle.Matching
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.TemperleyLieb.Ops

/-!
# Flat tangles that draw crossingless diagrams

A crossingless diagram is drawn by arches over the pairs of points on one line, which are the higher
the farther their feet are apart, and by strands between the two lines.  The arches stay near their
line, and there the strands are vertical.

## Main definitions

* `FlatTangle.strand P Q h`: the arch or strand from `P` to `Q`.

## Main results

* `FlatTangle.exists_embedding_of_diagram`: every crossingless diagram is drawn by a flat tangle.
-/

open Set
open scoped ContDiff

namespace FlatTangle

open TangleB.Curve

/-- The arch of height `h / 2` from `P` to `Q`, if these points lie on one boundary line, and
otherwise the strand from `P` to `Q`. -/
noncomputable def strand (P Q : ℝ × ℝ) (h s : ℝ) : ℝ × ℝ :=
  (P.1 + (Q.1 - P.1) * smoothStep s, P.2 + (Q.2 - P.2) * s + (1 - P.2 - Q.2) * h * smoothHump s)

variable {P Q : ℝ × ℝ} {h s t : ℝ}

/-- It is smooth. -/
theorem contDiff_strand : ContDiff ℝ ∞ (strand P Q h) :=
  (contDiff_const.add (contDiff_const.mul smoothStep_contDiff)).prodMk
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul smoothHump_contDiff))

/-- It starts at `P`. -/
@[simp] theorem strand_zero : strand P Q h 0 = P := by
  simp [strand, smoothStep_of_le, smoothHump]

/-- It ends at `Q`. -/
@[simp] theorem strand_one : strand P Q h 1 = Q := by
  have h₁ : smoothStep 1 = 1 := smoothStep_of_ge (by norm_num)
  have h₂ : smoothHump 1 = 0 := by rw [smoothHump_of_ge (by norm_num), sub_self]
  simp [strand, h₁, h₂]

/-- The hump is low only near its feet. -/
theorem smoothStep_eq_of_smoothHump_lt (h : smoothHump s < 1 / 3) :
    smoothStep s = 0 ∨ smoothStep s = 1 := by
  rw [smoothStep_eq_zero_iff, smoothStep_eq_one_iff]
  by_contra! h'
  have h₁ := smoothStep_nonneg s
  have h₂ := smoothStep_le_one s
  rw [smoothHump_eq] at h
  nlinarith

/-- The hump is at most one half. -/
theorem smoothHump_le_half : smoothHump s ≤ 1 / 2 := by
  rcases eq_or_ne s (1 / 2) with rfl | h
  · exact smoothHump_half.le
  · exact (smoothHump_lt_half h).le

/-- The velocity does not vanish. -/
theorem deriv_strand_ne_zero (hPQ : P ≠ Q) (hP : P.2 = 0 ∨ P.2 = 1) (hQ : Q.2 = 0 ∨ Q.2 = 1)
    (hh : 0 < h) : deriv (fun s => (strand P Q h s).1) s ≠ 0 ∨
      deriv (fun s => (strand P Q h s).2) s ≠ 0 := by
  have h₁ : deriv (fun s => (strand P Q h s).1) s = (Q.1 - P.1) * deriv smoothStep s :=
    (((smoothStep_differentiableAt s).hasDerivAt.const_mul (Q.1 - P.1)).const_add P.1).deriv
  have h₂ : deriv (fun s => (strand P Q h s).2) s =
      Q.2 - P.2 + (1 - P.2 - Q.2) * h * deriv smoothHump s := by
    have h₃ := (((hasDerivAt_id s).const_mul (Q.2 - P.2)).const_add P.2).add
      ((smoothHump_hasDerivAt s).differentiableAt.hasDerivAt.const_mul ((1 - P.2 - Q.2) * h))
    rw [mul_one] at h₃
    exact h₃.deriv
  rw [h₁, h₂]
  by_cases h₃ : P.2 = Q.2
  · have h₄ : Q.1 - P.1 ≠ 0 := sub_ne_zero.2 fun h₄ => hPQ (Prod.ext h₄.symm h₃)
    refine (deriv_smoothStep_or_smoothHump_ne_zero s).imp (fun h => mul_ne_zero h₄ h) fun h => ?_
    rcases hQ with h₅ | h₅ <;> simp [h₃, h₅, h, hh.ne']
  · right
    rcases hP with h₄ | h₄ <;> rcases hQ with h₅ | h₅ <;> simp_all

/-- An arch lies between its feet. -/
theorem arch_mem {a c : ℝ} (h : a ≤ c) : a + (c - a) * smoothStep s ∈ Icc a c := by
  have h₁ := smoothStep_nonneg s
  have h₂ := smoothStep_le_one s
  constructor <;> nlinarith

/-- **Arches over pairs that do not cross do not meet**, when an arch that encloses another one is
much higher. -/
theorem arch_ne_arch {a b c d h h' : ℝ} (hac : a ≤ c) (hbd : b ≤ d) (hh : 0 < h) (hh' : 0 < h')
    (H : c < b ∨ d < a ∨ (a < b ∧ d < c ∧ 4 * h' ≤ h) ∨ (b < a ∧ c < d ∧ 4 * h ≤ h'))
    (h₁ : a + (c - a) * smoothStep s = b + (d - b) * smoothStep t)
    (h₂ : h * smoothHump s = h' * smoothHump t) : False := by
  have key {a b c d h h' s t : ℝ} (hbd : b ≤ d) (hh : 0 < h) (hh' : 0 < h') (hab : a < b)
      (hdc : d < c) (h₃ : 4 * h' ≤ h) (h₁ : a + (c - a) * smoothStep s = b + (d - b) * smoothStep t)
      (h₂ : h * smoothHump s = h' * smoothHump t) : False := by
    have h₄ : smoothHump s < 1 / 3 := by
      by_contra! h₄
      nlinarith [smoothHump_le_half (s := t)]
    have h₅ := arch_mem (s := t) hbd
    rw [← h₁] at h₅
    rcases smoothStep_eq_of_smoothHump_lt h₄ with h₆ | h₆ <;> rw [h₆] at h₅
    · linarith [h₅.1]
    · linarith [h₅.2]
  rcases H with h₃ | h₃ | ⟨h₃, h₄, h₅⟩ | ⟨h₃, h₄, h₅⟩
  · linarith [(arch_mem (s := s) hac).2, (arch_mem (s := t) hbd).1]
  · linarith [(arch_mem (s := s) hac).1, (arch_mem (s := t) hbd).2]
  · exact key hbd hh hh' h₃ h₄ h₅ h₁ h₂
  · exact key hac hh' hh h₃ h₄ h₅ h₁.symm h₂.symm

/-- A strand from bottom to top is vertical near the bottom line. -/
theorem smoothStep_eq_zero_of_arch {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (h₁ : t = h * smoothHump s) : smoothStep t = 0 := by
  refine smoothStep_of_le ?_
  nlinarith [smoothHump_le_half (s := s)]

/-- A strand from bottom to top is vertical near the top line. -/
theorem smoothStep_eq_one_of_arch {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (h₁ : t = 1 - h * smoothHump s) : smoothStep t = 1 := by
  refine smoothStep_of_ge ?_
  nlinarith [smoothHump_le_half (s := s)]

/-! ### The picture of a diagram -/

variable {m n : ℕ} (D : TemperleyLiebB.Diagram (2 * n) (2 * m))

/-- The number of a marked point on its line. -/
def column : Fin (2 * n) ⊕ Fin (2 * m) → ℕ :=
  Sum.elim (fun i => i) fun j => j

/-- The distance of the two ends of an arc along the lines. -/
def span (w : Fin (2 * n) ⊕ Fin (2 * m)) : ℕ :=
  ((column w : ℤ) - column (D.1 w)).natAbs

/-- The height of an arch: it is the higher the farther its feet are apart. -/
noncomputable def archHeight (w : Fin (2 * n) ⊕ Fin (2 * m)) : ℝ :=
  (1 / 2) ^ (2 * n + 2 * m - span D w)

/-- The feet of an arch are not far apart. -/
theorem span_lt (w : Fin (2 * n) ⊕ Fin (2 * m)) : span D w < 2 * n + 2 * m := by
  rcases h : D.1 w with c | c <;> rcases w with a | a <;> simp [span, column, h] <;> omega

/-- Arches have positive height. -/
theorem archHeight_pos (w : Fin (2 * n) ⊕ Fin (2 * m)) : 0 < archHeight D w := by
  unfold archHeight
  positivity

/-- Arches are low. -/
theorem archHeight_le_half (w : Fin (2 * n) ⊕ Fin (2 * m)) : archHeight D w ≤ 1 / 2 := by
  have h := span_lt D w
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_eq (pow_one _)

/-- An arch that encloses another one is much higher. -/
theorem four_mul_archHeight_le {w v : Fin (2 * n) ⊕ Fin (2 * m)} (h : span D v + 2 ≤ span D w) :
    4 * archHeight D v ≤ archHeight D w := by
  have h₁ := span_lt D w
  have h₂ : archHeight D v ≤ (1 / 2) ^ (2 * n + 2 * m - span D w + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_add] at h₂
  unfold archHeight at h₂ ⊢
  linarith

/-- The arc with the end `w`. -/
noncomputable def chord (w : Fin (2 * n) ⊕ Fin (2 * m)) : ℝ → ℝ × ℝ :=
  strand (boundaryPoint w) (boundaryPoint (D.1 w)) (archHeight D w)

/-- The pairs of a crossingless diagram do not cross: both ends of one lie between the ends of the
other, or none does. -/
theorem between_iff {w v : Fin (2 * n) ⊕ Fin (2 * m)} (hwv : w ≠ v) (hwv' : D.1 w ≠ v) :
    ((TemperleyLiebB.boundaryPos w < TemperleyLiebB.boundaryPos v ↔
      TemperleyLiebB.boundaryPos (D.1 w) < TemperleyLiebB.boundaryPos v) ↔
    (TemperleyLiebB.boundaryPos w < TemperleyLiebB.boundaryPos (D.1 v) ↔
      TemperleyLiebB.boundaryPos (D.1 w) < TemperleyLiebB.boundaryPos (D.1 v))) := by
  have hinv := D.2.1
  have hcross (x y) : ¬ (TemperleyLiebB.boundaryPos x < TemperleyLiebB.boundaryPos y ∧
      TemperleyLiebB.boundaryPos y < TemperleyLiebB.boundaryPos (D.1 x) ∧
        TemperleyLiebB.boundaryPos (D.1 x) < TemperleyLiebB.boundaryPos (D.1 y)) :=
    fun ⟨h₁, h₂, h₃⟩ => D.2.2.2 x y h₁ h₂ h₃
  have h₁ := hcross w v
  have h₂ := hcross v w
  have h₃ := hcross (D.1 w) v
  have h₄ := hcross v (D.1 w)
  have h₅ := hcross w (D.1 v)
  have h₆ := hcross (D.1 v) w
  have h₇ := hcross (D.1 w) (D.1 v)
  have h₈ := hcross (D.1 v) (D.1 w)
  simp only [hinv] at h₃ h₄ h₅ h₆ h₇ h₈
  have hne := TemperleyLiebB.boundaryPos_injective.ne hwv
  have hne₁ := TemperleyLiebB.boundaryPos_injective.ne hwv'
  have hne₂ := TemperleyLiebB.boundaryPos_injective.ne
    (show w ≠ D.1 v from fun h => hwv' (by rw [h, hinv]))
  have hne₃ := TemperleyLiebB.boundaryPos_injective.ne
    (show D.1 w ≠ D.1 v from fun h => hwv (by rw [← hinv w, h, hinv]))
  omega

/-- Two arches at one line, over pairs that do not cross, do not meet. -/
theorem arches_ne {a b c d : ℕ} {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (hac : a < c) (hbd : b < d)
    (h₁ : c < b ∨ d < a ∨ (a < b ∧ d < c) ∨ (b < a ∧ c < d))
    (hH : (b - d : ℤ).natAbs + 2 ≤ (a - c : ℤ).natAbs → 4 * h' ≤ h)
    (hH' : (a - c : ℤ).natAbs + 2 ≤ (b - d : ℤ).natAbs → 4 * h ≤ h')
    (h₂ : (a : ℝ) + 1 + (c - a) * smoothStep s = b + 1 + (d - b) * smoothStep t)
    (h₃ : h * smoothHump s = h' * smoothHump t) : False := by
  refine arch_ne_arch (Nat.cast_le.2 hac.le) (Nat.cast_le.2 hbd.le) hh hh' ?_ (by linarith) h₃
  rcases h₁ with h₁ | h₁ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (Nat.cast_lt.2 h₁)
  · exact Or.inr (Or.inl (Nat.cast_lt.2 h₁))
  · exact Or.inr (Or.inr (Or.inl ⟨Nat.cast_lt.2 h₁, Nat.cast_lt.2 h₂, hH (by omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Nat.cast_lt.2 h₁, Nat.cast_lt.2 h₂, hH' (by omega)⟩))

/-- An arch does not reach beyond its feet. -/
theorem arch_ne {a b c : ℕ} (hac : a < c) (h₁ : b < a ∨ c < b)
    (h₂ : (a : ℝ) + 1 + (c - a) * smoothStep s = b + 1) : False := by
  have h₃ := arch_mem (s := s) (Nat.cast_le (α := ℝ).2 hac.le)
  rw [show (a : ℝ) + (c - a) * smoothStep s = b by linarith] at h₃
  rcases h₁ with h₁ | h₁
  · exact (Nat.cast_le.1 h₃.1).not_gt h₁
  · exact (Nat.cast_le.1 h₃.2).not_gt h₁

/-- The three kinds of arcs: arches at the lower line, strands between the lines, and arches at the
upper line. -/
theorem chord_cases {w : Fin (2 * n) ⊕ Fin (2 * m)} (hw : Sum.Lex (· < ·) (· < ·) w (D.1 w)) :
    (∃ a c : Fin (2 * n), w = .inl a ∧ D.1 w = .inl c ∧ a < c ∧ ∀ s, chord D w s =
      ((a : ℕ) + 1 + ((c : ℕ) - (a : ℕ)) * smoothStep s, archHeight D w * smoothHump s)) ∨
    (∃ (a : Fin (2 * n)) (c : Fin (2 * m)), w = .inl a ∧ D.1 w = .inr c ∧ ∀ s, chord D w s =
      ((a : ℕ) + 1 + ((c : ℕ) - (a : ℕ)) * smoothStep s, s)) ∨
    ∃ a c : Fin (2 * m), w = .inr a ∧ D.1 w = .inr c ∧ a < c ∧ ∀ s, chord D w s =
      ((a : ℕ) + 1 + ((c : ℕ) - (a : ℕ)) * smoothStep s, 1 - archHeight D w * smoothHump s) := by
  rcases h : D.1 w with c | c <;> rcases w with a | a <;> rw [h] at hw
  · exact Or.inl ⟨a, c, rfl, rfl, Sum.lex_inl_inl.1 hw, fun s => by
      simp [chord, strand, boundaryPoint, h]⟩
  · exact absurd hw Sum.lex_inr_inl
  · exact Or.inr (Or.inl ⟨a, c, rfl, rfl, fun s => by simp [chord, strand, boundaryPoint, h]⟩)
  · exact Or.inr (Or.inr ⟨a, c, rfl, rfl, Sum.lex_inr_inr.1 hw, fun s => by
      simp [chord, strand, boundaryPoint, h, sub_eq_add_neg]⟩)

/-- **Different arcs do not meet.** -/
theorem chord_ne {w v : Fin (2 * n) ⊕ Fin (2 * m)} (hw : Sum.Lex (· < ·) (· < ·) w (D.1 w))
    (hv : Sum.Lex (· < ·) (· < ·) v (D.1 v)) (hwv : w ≠ v) (s t : ℝ) :
    chord D w s ≠ chord D v t := by
  intro h
  have hinv := D.2.1
  have hwv' : D.1 w ≠ v := fun h => by
    rw [h] at hw
    rw [← h, hinv, h] at hv
    exact asymm hw hv
  have hb := between_iff D hwv hwv'
  have hwv'' : w ≠ D.1 v := fun h => hwv' (by rw [h, hinv])
  have hwv''' : D.1 w ≠ D.1 v := fun h => hwv (by rw [← hinv w, h, hinv])
  have hp := archHeight_pos D w
  have hp' := archHeight_pos D v
  have hl := archHeight_le_half D w
  have hl' := archHeight_le_half D v
  have hH := four_mul_archHeight_le D (w := w) (v := v)
  have hH' := four_mul_archHeight_le D (w := v) (v := w)
  rcases chord_cases D hw with ⟨a, c, rfl, hc, hac, h₁⟩ | ⟨a, c, rfl, hc, h₁⟩ |
      ⟨a, c, rfl, hc, hac, h₁⟩ <;>
    rcases chord_cases D hv with ⟨b, d, rfl, hd, hbd, h₂⟩ | ⟨b, d, rfl, hd, h₂⟩ |
      ⟨b, d, rfl, hd, hbd, h₂⟩ <;>
    rw [h₁, h₂, Prod.mk.injEq] at h <;> obtain ⟨h, h'⟩ := h <;>
    simp only [hc, hd, TemperleyLiebB.boundaryPos, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.ext_iff, span, column, Sum.elim_inl, Sum.elim_inr] at hb hwv hwv' hwv'' hwv''' hH hH'
  · exact arches_ne hp hp' hac hbd (by omega) hH hH' h h'
  · rw [smoothStep_eq_zero_of_arch hp hl h'.symm, mul_zero, add_zero] at h
    exact arch_ne hac (by omega) h
  · nlinarith [smoothHump_le_half (s := s), smoothHump_le_half (s := t)]
  · rw [smoothStep_eq_zero_of_arch hp' hl' h', mul_zero, add_zero] at h
    exact arch_ne hbd (by omega) h.symm
  · subst h'
    have h₃ := smoothStep_nonneg s
    have h₄ := smoothStep_le_one s
    obtain ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ : (a : ℕ) + 1 ≤ b ∧ (c : ℕ) + 1 ≤ d ∨
        (b : ℕ) + 1 ≤ a ∧ (d : ℕ) + 1 ≤ c := by omega
    all_goals
      have h₇ := (Nat.cast_le (α := ℝ)).2 h₅
      have h₈ := (Nat.cast_le (α := ℝ)).2 h₆
      push_cast at h₇ h₈
      nlinarith [mul_nonneg (sub_nonneg.2 h₇) (sub_nonneg.2 h₄), mul_nonneg (sub_nonneg.2 h₈) h₃]
  · rw [smoothStep_eq_one_of_arch hp' hl' h', mul_one] at h
    exact arch_ne hbd (b := c) (by omega) (by linarith)
  · nlinarith [smoothHump_le_half (s := s), smoothHump_le_half (s := t)]
  · rw [smoothStep_eq_one_of_arch hp hl h'.symm, mul_one] at h
    exact arch_ne hac (b := d) (by omega) (by linarith)
  · exact arches_ne hp hp' hac hbd (by omega) hH hH' h (by linarith)

/-- An arc does not meet itself. -/
theorem chord_injective {w : Fin (2 * n) ⊕ Fin (2 * m)} (hw : Sum.Lex (· < ·) (· < ·) w (D.1 w)) :
    Function.Injective (chord D w) := by
  intro s t h
  have hp := (archHeight_pos D w).ne'
  rcases chord_cases D hw with ⟨a, c, -, -, hac, h₁⟩ | ⟨a, c, -, -, h₁⟩ | ⟨a, c, -, -, hac, h₁⟩ <;>
    rw [h₁, h₁, Prod.mk.injEq] at h
  · have hac : (c : ℝ) - (a : ℕ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (Fin.lt_def.1 hac).ne')
    exact smoothStep_smoothHump_injective (mul_left_cancel₀ hac (add_left_cancel h.1))
      (mul_left_cancel₀ hp h.2)
  · exact h.2
  · have hac : (c : ℝ) - (a : ℕ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (Fin.lt_def.1 hac).ne')
    exact smoothStep_smoothHump_injective (mul_left_cancel₀ hac (add_left_cancel h.1))
      (mul_left_cancel₀ hp (sub_right_injective h.2))

/-- The arcs run between the lines. -/
theorem chord_snd_mem {w : Fin (2 * n) ⊕ Fin (2 * m)} (hw : Sum.Lex (· < ·) (· < ·) w (D.1 w))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (chord D w s).2 ∈ Ioo (0 : ℝ) 1 := by
  have h₁ := smoothHump_pos hs.1 hs.2
  have h₂ := smoothHump_lt_one hs.1 hs.2
  have h₃ := archHeight_pos D w
  have h₄ := archHeight_le_half D w
  have h₅ : archHeight D w * smoothHump s ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos h₃ h₁, by nlinarith⟩
  rcases chord_cases D hw with ⟨a, c, -, -, hac, h⟩ | ⟨a, c, -, -, h⟩ | ⟨a, c, -, -, hac, h⟩ <;>
    rw [h]
  · exact h₅
  · exact hs
  · exact ⟨sub_pos.2 h₅.2, sub_lt_self 1 h₅.1⟩

/-- One of the two ends of an arc comes first. -/
theorem lex_or (w : Fin (2 * n) ⊕ Fin (2 * m)) : Sum.Lex (· < ·) (· < ·) w (D.1 w) ∨
    Sum.Lex (· < ·) (· < ·) (D.1 w) (D.1 (D.1 w)) := by
  rw [D.2.1]
  have h := D.2.2.1 w
  generalize D.1 w = v at h ⊢
  rcases v with c | c <;> rcases w with a | a
  · exact (lt_or_gt_of_ne fun h' => h (by rw [h'])).imp Sum.Lex.inl Sum.Lex.inl
  · exact Or.inr (Sum.Lex.sep c a)
  · exact Or.inl (Sum.Lex.sep a c)
  · exact (lt_or_gt_of_ne fun h' => h (by rw [h'])).imp Sum.Lex.inr Sum.Lex.inr

/-- **Every crossingless diagram is drawn by a flat tangle** without circles. -/
theorem exists_embedding_of_diagram : ∃ p : FlatTangleEmbedding m n, p.nL = 0 ∧
    ∀ w, boundaryPoint (D.1 w) ∈ connectedComponentIn p.image (boundaryPoint w) := by
  classical
  let I := {w : Fin (2 * n) ⊕ Fin (2 * m) // Sum.Lex (· < ·) (· < ·) w (D.1 w)}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hends (w) : ∃ i, chord D (e.symm i).1 0 = boundaryPoint w ∧
      chord D (e.symm i).1 1 = boundaryPoint (D.1 w) ∨
        chord D (e.symm i).1 0 = boundaryPoint (D.1 w) ∧
          chord D (e.symm i).1 1 = boundaryPoint w := by
    rcases lex_or D w with h | h
    · exact ⟨e ⟨w, h⟩, Or.inl (by simp [chord])⟩
    · exact ⟨e ⟨D.1 w, h⟩, Or.inr (by simp [chord, D.2.1 w])⟩
  let p : FlatTangleEmbedding m n :=
    { nA := Fintype.card I
      nL := 0
      arc := fun i => chord D (e.symm i).1
      loop := fun j => j.elim0
      smooth_arc := fun i => contDiff_strand
      smooth_loop := fun j => j.elim0
      periodic := fun j => j.elim0
      immersion_arc := fun i s _ => deriv_strand_ne_zero
        (boundaryPoint_injective.ne (D.2.2.1 _).symm)
        (snd_eq_of_mem_markedPoints (boundaryPoint_mem _))
        (snd_eq_of_mem_markedPoints (boundaryPoint_mem _)) (archHeight_pos D _)
      immersion_loop := fun j => j.elim0
      arc_inj := fun i i' s _ s' _ h => by
        by_cases hi : i = i'
        · subst hi
          exact ⟨rfl, chord_injective D (e.symm i).2 h⟩
        · exact absurd h (chord_ne D (e.symm i).2 (e.symm i').2
            (fun h => hi (e.symm.injective (Subtype.ext h))) s s')
      loop_inj := fun j => j.elim0
      arc_ne_loop := fun _ j => j.elim0
      arc_mem := fun i s hs => chord_snd_mem D (e.symm i).2 hs
      loop_mem := fun j => j.elim0
      ends := fun x => by
        constructor
        · intro hx
          obtain ⟨w, rfl⟩ := exists_boundaryPoint_eq hx
          obtain ⟨i, h | h⟩ := hends w
          exacts [⟨i, Or.inl h.1⟩, ⟨i, Or.inr h.2⟩]
        · rintro ⟨i, rfl | rfl⟩
          · rw [chord, strand_zero]
            exact boundaryPoint_mem _
          · rw [chord, strand_one]
            exact boundaryPoint_mem _
      vertical := fun i => by
        refine ⟨1 / 3, by norm_num, fun s hs => ?_⟩
        have h₁ : smoothStep (1 - s) = 1 := smoothStep_of_ge (by linarith [hs.2])
        have h₂ : smoothStep 1 = 1 := smoothStep_of_ge (by norm_num)
        simp [chord, strand, smoothStep_of_le hs.2, h₁, h₂, smoothStep_of_le] }
  refine ⟨p, rfl, fun w => ?_⟩
  rw [← p.exists_mem_arc_iff (boundaryPoint_mem w)]
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨i, h | h⟩ := hends w
  exacts [⟨i, ⟨0, h₀, h.1⟩, ⟨1, h₁, h.2⟩⟩, ⟨i, ⟨1, h₁, h.2⟩, ⟨0, h₀, h.1⟩⟩]

end FlatTangle
