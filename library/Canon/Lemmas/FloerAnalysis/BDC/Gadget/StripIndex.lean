/-
The excess of domains at the pair of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Counts
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Index

/-!
# The excess at a strip

The pair of a strip consists of the crossings `k` and `0`, the ends of its first rung.  A twisted
domain which has no jump next to them on one of the two arcs of the circle has excess twice its
twist, up to the sign that tells the arc; a domain of index one from the second arc to the first
has excess two or minus two.  These are the hypotheses under which
`FloerAnalysis.Gadget.twistedIndex_eq_of_torsion_target` and
`FloerAnalysis.Gadget.twistedIndex_square` compare degrees.

## Main results

* `FloerAnalysis.Gadget.IsStrip.excess_eq_two_mul`: no jump next to the pair on the first arc.
* `FloerAnalysis.Gadget.IsStrip.excess_eq_neg_two_mul`: none on the second arc.
* `FloerAnalysis.Gadget.IsStrip.excess_sq`: the terms from the second arc to the first.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode alternation cornerSum endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {ι : Type*} [Fintype ι] {a b : ι → Fin m} {l : ι} {f : Fin m × ZMod 4 → ℤ}
  {x y : Finset (Fin m)} {w : ι → ℤ} {p q : ℕ}

omit [Fintype ι] in
/-- Along a lower circle the jump changes by the alternation. -/
theorem IsStrip.jump_sub_jump_eq_alternation (h : IsStrip hc o P L k N)
    (hf : ∀ d, f (faceNext edge d) = f d) (i : ℕ) :
    jump hc o f i - jump hc o f (i + 1) = alternation f (pt hc o i) := by
  rw [jump, jump, ← apply_corner_zero hf, ← apply_corner_three hf]
  have hj : endColour (pos hc o i) = false := (colour_pos hc o i).trans h.colour
  simp only [endColour, decide_eq_false_iff_not] at hj
  simp only [alternation, corner]
  generalize (pos hc o i).2 = j at hj
  have h4 : ∀ j : ZMod 4, ¬ (j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  rcases h4 j hj with rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
      show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl] <;> ring

omit [Fintype ι] in
/-- The difference of the corner sums at the pair. -/
theorem IsStrip.cornerSum_sub (h : IsStrip hc o P L k N) (hf : ∀ d, f (faceNext edge d) = f d)
    (hP : ∀ d ∈ P, f d = 0) :
    cornerSum f (pt hc o k) - cornerSum f (pt hc o 0) =
      -(jump hc o f 0 + jump hc o f 1 + jump hc o f k + jump hc o f (k + 1)) := by
  have el := h.cornerSum_left hf (Nat.zero_le N)
  have er := cornerSum_pt (hc := hc) (o := o) hf 0
  rw [h.squareVal_zero hP] at el er
  simp only [Nat.add_zero, zero_add] at el er
  rw [el, er]
  ring

/-- The two equations of a twisted domain at the pair of a strip whose circle meets no other
pair. -/
theorem IsStrip.twisted_jumps (h : IsStrip hc o P L k N) (hw : IsTwisted edge P a b f x y w)
    (hl : a l = pt hc o k ∧ b l = pt hc o 0)
    (hother : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l')
    (hx : IsAt hc o L x p) (hy : IsAt hc o L y q) :
    jump hc o f 0 - jump hc o f 1 = (if q = 0 then 1 else 0) - (if p = 0 then 1 else 0) - w l ∧
      jump hc o f k - jump hc o f (k + 1) =
        (if q = k then 1 else 0) - (if p = k then 1 else 0) + w l := by
  classical
  have := h.lt_left
  have := h.lt_right
  have key : ∀ i < L, jump hc o f i - jump hc o f (i + 1) =
      (if q = i then 1 else 0) - (if p = i then 1 else 0) +
        w l * ((if i = k then 1 else 0) - (if i = 0 then 1 else 0)) := by
    intro i hi
    rw [h.jump_sub_jump_eq_alternation hw.1, hw.2.2, sum_eq_single l]
    · simp only [hx.2 i hi, hy.2 i hi, hl.1, hl.2, h.pt_eq_iff hi (show k < L by omega),
        h.pt_eq_iff hi h.pos_pos, eq_comm (a := i) (b := q), eq_comm (a := i) (b := p)]
    · intro l' _ hl'
      rw [if_neg (hother l' hl' i hi).1, if_neg (hother l' hl' i hi).2, sub_self, mul_zero]
    · simp
  have e0 := key 0 h.pos_pos
  have ek := key k (by omega)
  rw [if_neg (show ¬ (0 : ℕ) = k by omega), if_pos rfl] at e0
  rw [if_pos rfl, if_neg (show ¬ k = 0 by omega)] at ek
  constructor <;> linarith

omit [Fintype ι] in
/-- The number of ends of the pair among the points of a generator. -/
theorem IsStrip.endCount_eq (h : IsStrip hc o P L k N) (hl : a l = pt hc o k ∧ b l = pt hc o 0)
    (hx : IsAt hc o L x p) :
    endCount a b x l = (if p = k then 1 else 0) + (if p = 0 then 1 else 0) := by
  have := h.lt_right
  simp only [endCount, hl.1, hl.2, hx.2 k (by omega), hx.2 0 h.pos_pos,
    eq_comm (a := k) (b := p), eq_comm (a := (0 : ℕ)) (b := p)]

/-- **Without jump on the first arc next to the pair the excess is twice the twist.** -/
theorem IsStrip.excess_eq_two_mul (h : IsStrip hc o P L k N) (hw : IsTwisted edge P a b f x y w)
    (hl : a l = pt hc o k ∧ b l = pt hc o 0)
    (hother : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l')
    (hx : IsAt hc o L x p) (hy : IsAt hc o L y q) (hp : p ≠ k) (hq : q ≠ k)
    (h1 : jump hc o f 1 = 0) (hk : jump hc o f k = 0) : excess a b f x y l = 2 * w l := by
  obtain ⟨e0, ek⟩ := h.twisted_jumps hw hl hother hx hy
  rw [excess, hl.1, hl.2, h.cornerSum_sub hw.1 hw.2.1, h.endCount_eq hl hx, h.endCount_eq hl hy,
    h1, hk]
  rw [h1] at e0
  rw [hk, if_neg hp, if_neg hq] at ek
  rw [if_neg hp, if_neg hq]
  linarith

/-- **Without jump on the second arc next to the pair it is minus twice the twist.** -/
theorem IsStrip.excess_eq_neg_two_mul (h : IsStrip hc o P L k N)
    (hw : IsTwisted edge P a b f x y w) (hl : a l = pt hc o k ∧ b l = pt hc o 0)
    (hother : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l')
    (hx : IsAt hc o L x p) (hy : IsAt hc o L y q) (hp : p ≠ 0) (hq : q ≠ 0)
    (h0 : jump hc o f 0 = 0) (hk : jump hc o f (k + 1) = 0) :
    excess a b f x y l = -2 * w l := by
  obtain ⟨e0, ek⟩ := h.twisted_jumps hw hl hother hx hy
  rw [excess, hl.1, hl.2, h.cornerSum_sub hw.1 hw.2.1, h.endCount_eq hl hx, h.endCount_eq hl hy,
    h0, hk]
  rw [h0, if_neg hp, if_neg hq] at e0
  rw [hk] at ek
  rw [if_neg hp, if_neg hq]
  linarith

omit [Fintype ι] in
/-- **A term from the second arc to the first has excess two or minus two.** -/
theorem IsStrip.excess_sq (h : IsStrip hc o P L k N) (hB : IsBinary hc P)
    (hgx : IsGenerator circ x) (hgy : IsGenerator circ y) (hf : f ∈ indexOne hc P x y)
    (hl : a l = pt hc o k ∧ b l = pt hc o 0)
    (hx : IsAt hc o L x p) (hy : IsAt hc o L y q) (hp : p = 0 ∨ k < p) (hq : 1 ≤ q ∧ q ≤ k) :
    excess a b f x y l ^ 2 = 4 := by
  have := h.lt_left
  have := h.lt_right
  obtain ⟨hout, hin, hR, h0, hJk, -, -, ek, ek1, -, -, e0⟩ :=
    (h.isProfile hB hgx hgy hf hx hy).ends
  rw [excess, hl.1, hl.2, h.cornerSum_sub hf.1.1 hf.1.2.1, h.endCount_eq hl hx,
    h.endCount_eq hl hy]
  rw [if_neg (show ¬ (1 ≤ p ∧ p ≤ k) by omega), if_pos hq] at ek1
  rw [if_neg (show ¬ (1 ≤ p ∧ p < k) by omega)] at ek
  rw [if_pos hq.1] at e0
  rw [if_neg (show p ≠ k by omega), if_neg (show q ≠ 0 by omega)]
  obtain ⟨s, e1, hs⟩ : ∃ s : ℤ, (s = 2 ∨ s = -2) ∧
      -(jump hc o f 0 + jump hc o f 1 + jump hc o f k + jump hc o f (k + 1)) +
        ((if q = k then 1 else 0) + 0) - (0 + (if p = 0 then 1 else 0)) = s := by
    refine ⟨_, ?_, rfl⟩
    by_cases hp0 : p = 0 <;> by_cases hqk : q = k <;>
      simp only [hp0, hqk, if_true, if_false, lt_irrefl, and_false] at ek e0 ⊢ <;>
      split_ifs at ek e0 <;> omega
  rw [hs]
  rcases e1 with rfl | rfl <;> norm_num

end FloerAnalysis.Gadget
