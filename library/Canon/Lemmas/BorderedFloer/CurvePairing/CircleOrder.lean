/-
The cyclic order of the ideal points of the Klein model beyond the four sides of the square.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Lorentz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The order of ideal points

An ideal point is a future null vector.  Off the four vertices of the square it lies beyond exactly
one side.  The sign of a triple product tells the cyclic order of three ideal points; for points
beyond three different sides it is the cyclic order of the sides.

## Main statements

* `BorderedFloer.CurvePairing.orient_pos_iff`: the cyclic order from the sides.
* `BorderedFloer.CurvePairing.InCap.letterBoost`: a letter moves ideal points beyond its side.
* `BorderedFloer.CurvePairing.exists_inCap_of_eigenvector`: eigenvectors are not vertices.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition

/-- The letter that crosses a side: the sides are right, bottom, left and top. -/
def sideLetter : Fin 4 → Fin 2 × Bool :=
  ![(0, true), (1, false), (0, false), (1, true)]

/-- The opposite side has the inverse letter. -/
theorem sideLetter_add_two (s : Fin 4) :
    sideLetter (s + 2) = ((sideLetter s).1, !(sideLetter s).2) := by
  revert s; decide

/-- The ideal point lies strictly beyond the side `s`. -/
structure InCap (s : Fin 4) (x : Space) : Prop where
  /-- It is in the future. -/
  time_pos : 0 < x.1
  /-- It is null. -/
  null : form x x = 0
  /-- It is beyond the side. -/
  beyond : 0 < sideForm (sideLetter s) x

/-- An ideal point is strictly beyond one side at most. -/
theorem InCap.sideForm_neg {s s' : Fin 4} {x : Space} (h : InCap s x) (hne : s' ≠ s) :
    sideForm (sideLetter s') x < 0 := by
  refine not_le.1 fun hc => h.beyond.ne' ?_
  refine (vertex_of_sideForm_nonneg ⟨h.time_pos, h.null.ge⟩ ?_ h.beyond.le hc).1
  have key : ∀ a b : Fin 4, b ≠ a → sideLetter a ≠ sideLetter b := by decide
  exact key _ _ hne

/-- The side beyond which an ideal point lies is unique. -/
theorem InCap.eq {s s' : Fin 4} {x : Space} (h : InCap s x) (h' : InCap s' x) : s = s' :=
  not_not.1 fun hne => (h.sideForm_neg (Ne.symm hne)).not_gt h'.beyond

/-- A positive multiple lies beyond the same side. -/
theorem InCap.smul {s : Fin 4} {x : Space} (h : InCap s x) {a : ℝ} (ha : 0 < a) :
    InCap s (a • x) := by
  refine ⟨mul_pos ha h.time_pos, by rw [form_smul_left, form_smul_right, h.null]; ring, ?_⟩
  have e : ∀ t, sideForm t (a • x) = a * sideForm t x := fun t => by
    rcases letter_cases t with rfl | rfl | rfl | rfl <;> simp [sideForm] <;> ring
  rw [e]
  exact mul_pos ha h.beyond

/-- The triple product of three vectors; positive for ideal points in the order of the sides. -/
def orient (x y z : Space) : ℝ :=
  form (cr y x) z

/-- The triple product only depends on the cyclic order. -/
theorem orient_rotate (x y z : Space) : orient x y z = orient y z x := by
  simp [orient, form, cr]; ring

/-- Exchanging two vectors changes the sign. -/
theorem orient_swap (x y z : Space) : orient x z y = -orient x y z := by
  simp [orient, form, cr]; ring

/-- The group preserves the triple product. -/
theorem orient_boost (g : FreeGroup (Fin 2)) (x y z : Space) :
    orient (boost g x) (boost g y) (boost g z) = orient x y z := by
  rw [orient, cr_boost, form_boost, orient]

/-- A quarter turn carrying each side to the next. -/
def quarter (x : Space) : Space :=
  (x.1, x.2.2, -x.2.1)

/-- A quarter turn preserves the triple product. -/
theorem orient_quarter (x y z : Space) :
    orient (quarter x) (quarter y) (quarter z) = orient x y z := by
  simp [orient, quarter, form, cr]; ring

/-- A quarter turn moves each side to the next. -/
theorem InCap.quarter {s : Fin 4} {x : Space} (h : InCap s x) :
    InCap (s + 1) (CurvePairing.quarter x) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, by rw [← h1]; simp [CurvePairing.quarter, form]; ring, ?_⟩
  fin_cases s <;> simpa [sideForm, sideLetter, CurvePairing.quarter] using h2

/-- Ideal points beyond the right, bottom and left sides are in this order. -/
theorem orient_pos_right_bottom_left {x y z : Space} (hx : InCap 0 x) (hy : InCap 1 y)
    (hz : InCap 2 z) : 0 < orient x y z := by
  obtain ⟨x0, xn, xs⟩ := hx
  obtain ⟨y0, yn, ys⟩ := hy
  obtain ⟨z0, zn, zs⟩ := hz
  simp [sideForm, sideLetter, form] at xn yn zn xs ys zs
  obtain ⟨t, a, b⟩ := x
  obtain ⟨t', a', b'⟩ := y
  obtain ⟨t'', a'', b''⟩ := z
  simp at *
  have hb : 0 < b + t := by nlinarith [abs_nonneg b]
  have hb'' : 0 < b'' + t'' := by nlinarith [abs_nonneg b'']
  have ha' : |a'| < t' := by
    rw [abs_lt]; constructor <;> nlinarith
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha'
  have h1 : 0 < a' * t'' - a'' * t' := by nlinarith
  have h2 : 0 < a * t' - a' * t := by nlinarith
  have h3 : 0 < a * t'' - a'' * t := by nlinarith
  simp [orient, form, cr]
  nlinarith [mul_pos h1 hb, mul_pos h2 hb'', mul_pos h3 (show 0 < -(b' + t') by linarith)]

/-- Ideal points beyond three different sides are in the cyclic order of these sides. -/
theorem orient_pos_iff {i j k : Fin 4} {x y z : Space} (hx : InCap i x) (hy : InCap j y)
    (hz : InCap k z) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 < orient x y z ↔ j - i < k - i := by
  -- increasing triples are turns of the first three sides
  have main : ∀ {x y z : Space} (i : Fin 4), InCap i x → InCap (i + 1) y → InCap (i + 2) z →
      0 < orient x y z := by
    intro x y z i hx hy hz
    induction hn : (4 - i.val) % 4 generalizing i x y z with
    | zero =>
      obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp; omega)
      exact orient_pos_right_bottom_left hx hy hz
    | succ m ih =>
      rw [← orient_quarter]
      have key : ∀ i : Fin 4, ∀ m < 4, (4 - i.val) % 4 = m + 1 →
          (4 - (i + 1).val) % 4 = m := by decide
      exact ih (i + 1) hx.quarter hy.quarter (by rw [add_right_comm]; exact hz.quarter)
        (key i m (by omega) hn)
  have pos : ∀ {x y z : Space} (i j k : Fin 4), InCap i x → InCap j y → InCap k z →
      i ≠ j → j ≠ k → i ≠ k → j - i < k - i → 0 < orient x y z := by
    intro x y z i j k hx hy hz hij hjk hik h
    have hcases : (j = i + 1 ∧ k = i + 2) ∨ (k = j + 1 ∧ i = j + 2) ∨ (i = k + 1 ∧ j = k + 2) := by
      clear main hx hy hz
      revert i j k; decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact main i hx hy hz
    · rw [orient_rotate]; exact main j hy hz hx
    · rw [orient_rotate, orient_rotate]; exact main k hz hx hy
  refine ⟨fun h => not_le.1 fun hc => ?_, pos i j k hx hy hz hij hjk hik⟩
  have hne : k - i < j - i := lt_of_le_of_ne hc fun e => hjk (sub_left_injective e).symm
  have := pos i k j hx hz hy hik (Ne.symm hjk) hij hne
  rw [orient_swap] at this
  linarith

/-- Off the opposite side, a letter moves an ideal point beyond its side and further away. -/
theorem InCap.letterBoost {s s' : Fin 4} {x : Space} (h : InCap s' x) (hne : s + 2 ≠ s') :
    InCap s (CurvePosition.letterBoost (sideLetter s) x) ∧
      x.1 < (CurvePosition.letterBoost (sideLetter s) x).1 := by
  have hneg := h.sideForm_neg hne
  rw [sideLetter_add_two] at hneg
  have hform : ∀ t y, form (CurvePosition.letterBoost t y) (CurvePosition.letterBoost t y) =
      form y y := fun t y => by
    rcases letter_cases t with rfl | rfl | rfl | rfl <;>
      simp [CurvePosition.letterBoost, form, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
        gen_one_inv_apply] <;> ring
  have htime : x.1 < (CurvePosition.letterBoost (sideLetter s) x).1 := by
    have h0 := h.time_pos
    generalize sideLetter s = t at hneg ⊢
    rcases letter_cases t with rfl | rfl | rfl | rfl <;>
      simp [sideForm] at hneg <;>
      simp [CurvePosition.letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
        gen_one_inv_apply] <;> linarith
  exact ⟨⟨h.time_pos.trans htime, by rw [hform, h.null],
    by rw [sideForm_letterBoost]; linarith⟩, htime⟩

/-- An eigenvector with another eigenvalue than one is no vertex, so it is beyond a side. -/
theorem exists_inCap_of_eigenvector {g : FreeGroup (Fin 2)} {x : Space} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≠ 1) (hx : 0 < x.1) (hnull : form x x = 0) (hg : boost g x = r • x) :
    ∃ s, InCap s x := by
  by_contra hc
  simp only [not_exists] at hc
  have hle : ∀ s, sideForm (sideLetter s) x ≤ 0 := fun s => not_lt.1 fun h => hc s ⟨hx, hnull, h⟩
  have hR := hle 0
  have hB := hle 1
  have hL := hle 2
  have hT := hle 3
  simp [sideForm, sideLetter] at hR hB hL hT
  simp only [form] at hnull
  have hu : x.2.1 ^ 2 = x.1 ^ 2 := by nlinarith
  have hv : x.2.2 ^ 2 = x.1 ^ 2 := by nlinarith
  obtain ⟨N, hN, hxN⟩ : ∃ N : Space, IsIntegral N ∧ N = x.1⁻¹ • x := by
    refine ⟨_, ?_, rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hu with h | h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv with h' | h'
    · exact ⟨1, 1, 1, by simp [Prod.ext_iff, h, h', hx.ne']⟩
    · exact ⟨1, 1, -1, by simp [Prod.ext_iff, h, h', hx.ne']⟩
    · exact ⟨1, -1, 1, by simp [Prod.ext_iff, h, h', hx.ne']⟩
    · exact ⟨1, -1, -1, by simp [Prod.ext_iff, h, h', hx.ne']⟩
  have hN1 : N.1 = 1 := by rw [hxN]; simp [hx.ne']
  have hgN : boost g N = r • N := by rw [hxN, map_smul, hg, smul_comm]
  have hgN' : boost g⁻¹ N = r⁻¹ • N := by
    have h := congrArg (boost g⁻¹) hgN
    rw [boost_inv_boost, map_smul] at h
    rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, ← h]
  obtain ⟨a, b, c, ha⟩ := isIntegral_boost g hN
  obtain ⟨a', b', c', ha'⟩ := isIntegral_boost g⁻¹ hN
  rw [hgN] at ha
  rw [hgN'] at ha'
  have e : r = a := by simpa [hN1] using congrArg Prod.fst ha
  have e' : r⁻¹ = a' := by simpa [hN1] using congrArg Prod.fst ha'
  have hone : a * a' = 1 := by
    exact_mod_cast (show ((a : ℝ) * a' = 1) by rw [← e, ← e', mul_inv_cancel₀ hr.ne'])
  have ha0 : 0 < a := by exact_mod_cast e ▸ hr
  exact hr1 (by rw [e, (Int.eq_one_of_mul_eq_one_right ha0.le hone)]; norm_num)

end BorderedFloer.CurvePairing
