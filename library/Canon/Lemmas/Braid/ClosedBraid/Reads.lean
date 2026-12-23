import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.Braid.StrandLayer

/-!
# The closed braid of a word reads the word

The strands of the closed braid of a word `w` (`Braid.ClosedBraid.strandPos`) form a loop of
configurations of points of the half-plane, whose monodromy is the permutation of the strands of
`w`, and over a full turn this loop reads the word `w` itself, starting with every strand in the
slot of its own number.

## Main results

* `Braid.ClosedBraid.isConfLoop_strandPos`: the strands of a closed braid form a loop of
  configurations.
* `Braid.readsOn_of_strand`: a loop that follows the strands of the geometric braid of a word
  over an interval of angles reads that word.
* `Braid.ClosedBraid.readsOn_strandPos`: the closed braid of a word reads the word.
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-! ### The half turn of a letter, in coordinates -/

/-- The bump of a crossing is positive strictly inside the crossing. -/
theorem crossBump_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < crossBump s :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos h0))
    (by nlinarith [Real.pi_pos, Real.smoothTransition.lt_one_of_lt_one h1])

/-- The cosine of the turning angle of a letter does not depend on its sign. -/
theorem cos_turnAngle (b : Bool) (s : ℝ) :
    Real.cos (turnAngle b s) = Real.cos (Real.pi * Real.smoothTransition s) := by
  cases b
  · simp [turnAngle]
  · simp [turnAngle]

/-- The first coordinate of the point that starts at the left point of a letter. -/
theorem halfTurn_left_re_eq (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) (s : ℝ) :
    (halfTurn a k s).re =
      a.1.val + 1 / 2 - Real.cos (Real.pi * Real.smoothTransition s) / 2 := by
  rw [halfTurn_left a hk]
  have h : (Complex.exp (turnAngle a.2 s * Complex.I)).re = Real.cos (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_re _
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, h, cos_turnAngle]
  ring

/-- The first coordinate of the point that starts at the right point of a letter. -/
theorem halfTurn_right_re_eq (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1)
    (s : ℝ) : (halfTurn a k s).re =
      a.1.val + 1 / 2 + Real.cos (Real.pi * Real.smoothTransition s) / 2 := by
  rw [halfTurn_right a hk]
  have h : (Complex.exp (turnAngle a.2 s * Complex.I)).re = Real.cos (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_re _
  simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, h, cos_turnAngle]
  ring

/-- During a letter two points keep the order of their first coordinates, unless they are the two
points that the letter exchanges. -/
theorem halfTurn_re_lt_of_lt (a : Fin (n - 1) × Bool) {k k' : Fin n} (hkk' : k < k')
    (h : ¬(k.val = a.1.val ∧ k'.val = a.1.val + 1)) (s : ℝ) :
    (halfTurn a k s).re < (halfTurn a k' s).re := by
  have hlt : k.val < k'.val := hkk'
  have hcast : (k.val : ℝ) + 1 ≤ (k'.val : ℝ) := by exact_mod_cast hlt
  by_cases hk : k.val = a.1.val
  · have hk' : k'.val ≠ a.1.val + 1 := fun h' => h ⟨hk, h'⟩
    have hk'' : k'.val ≠ a.1.val := by omega
    have h1 := (halfTurn_left_re a hk s).2
    rw [halfTurn_other_re a hk'' hk']
    have h2 : (a.1.val : ℝ) + 2 ≤ (k'.val : ℝ) := by
      have : a.1.val + 2 ≤ k'.val := by omega
      exact_mod_cast this
    linarith
  · by_cases hk1 : k.val = a.1.val + 1
    · have hk' : k'.val ≠ a.1.val + 1 := by omega
      have hk'' : k'.val ≠ a.1.val := by omega
      have h1 := (halfTurn_right_re a hk1 s).2
      rw [halfTurn_other_re a hk'' hk']
      have h2 : (a.1.val : ℝ) + 2 ≤ (k'.val : ℝ) := by
        have : a.1.val + 2 ≤ k'.val := by omega
        exact_mod_cast this
      linarith
    · rw [halfTurn_other_re a hk hk1]
      by_cases hk' : k'.val = a.1.val
      · have h1 := (halfTurn_left_re a hk' s).1
        have h2 : (k.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by
          have : k.val + 1 ≤ a.1.val := by omega
          exact_mod_cast this
        linarith
      · by_cases hk1' : k'.val = a.1.val + 1
        · have h1 := (halfTurn_right_re a hk1' s).1
          have h2 : (k.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by
            have : k.val + 1 ≤ a.1.val := by omega
            exact_mod_cast this
          linarith
        · rw [halfTurn_other_re a hk' hk1']
          linarith

/-- In the first half of the turn of a letter the point that started on the left is still on the
left. -/
theorem halfTurn_re_lt_of_smoothTransition_lt (a : Fin (n - 1) × Bool) {k k' : Fin n}
    (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) {s : ℝ}
    (hs : Real.smoothTransition s < 1 / 2) : (halfTurn a k s).re < (halfTurn a k' s).re := by
  rw [halfTurn_left_re_eq a hk, halfTurn_right_re_eq a hk']
  have h0 := Real.smoothTransition.nonneg s
  have hcos : 0 < Real.cos (Real.pi * Real.smoothTransition s) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  linarith

/-- In the second half of the turn of a letter the point that started on the left is on the
right. -/
theorem halfTurn_re_lt_of_lt_smoothTransition (a : Fin (n - 1) × Bool) {k k' : Fin n}
    (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) {s : ℝ}
    (hs : 1 / 2 < Real.smoothTransition s) : (halfTurn a k' s).re < (halfTurn a k s).re := by
  rw [halfTurn_left_re_eq a hk, halfTurn_right_re_eq a hk']
  have h1 := Real.smoothTransition.le_one s
  have hcos : Real.cos (Real.pi * Real.smoothTransition s) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-- Strictly inside the turn of a letter the two points that it exchanges have distinct second
coordinates: for a generator the point that started on the left has the larger one, for the
inverse of a generator the smaller one. -/
theorem halfTurn_im_lt (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k.val = a.1.val)
    (hk' : k'.val = a.1.val + 1) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    if a.2 then (halfTurn a k' s).im < (halfTurn a k s).im
    else (halfTurn a k s).im < (halfTurn a k' s).im := by
  have hb := crossBump_pos h0 h1
  rw [halfTurn_left_im a hk, halfTurn_right_im a hk']
  cases a.2
  · simp only [Bool.false_eq_true, if_false, cond_false]
    linarith
  · simp only [if_true, cond_true]
    linarith

/-- The transposition of two neighbouring slots is the transposition of two neighbouring points
that the letters of a braid word induce. -/
theorem slotSwap_eq_adjSwap (i : Fin (n - 1)) : slotSwap i = BraidGroup.adjSwap n i :=
  rfl

/-! ### Following the strands of a word -/

/-- **A loop that follows the strands of a word reads the word.** Suppose that over the angles
from `α` to `β` the strand `a` of a loop is at the radius `c - x` and at the height `-y`, where
`x + y i` is the point of the strand number `e a` of the geometric braid of the word `w` at the
depth `(θ - α) / δ`, so that each letter takes the angle `δ > 0`. If the interval is long enough
for the whole word, the loop reads `w` over it, starting from the slots `e`. -/
theorem readsOn_of_strand {A : Type*} {r z : A → ℝ → ℝ} (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : A ≃ Fin n) {α β : ℝ}, α < β →
      α + δ * w.length ≤ β →
      (∀ θ ∈ Set.Icc α β, ∀ a, r a θ = c - (strand w (e a) ((θ - α) / δ)).re) →
      (∀ θ ∈ Set.Icc α β, ∀ a, z a θ = -(strand w (e a) ((θ - α) / δ)).im) →
      ReadsOn r z w e α β
  | [], e, α, β, hαβ, _, hr, _ => by
    refine ⟨hαβ, fun θ hθ a b hab => ?_⟩
    rw [hr θ hθ, hr θ hθ]
    simp only [strand_nil, Complex.natCast_re]
    have : ((e a : ℕ) : ℝ) < ((e b : ℕ) : ℝ) := by exact_mod_cast hab
    linarith
  | l :: w, e, α, β, hαβ, hβ, hr, hz => by
    obtain ⟨t₀, ht0, ht0', hS⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 / 2 ∧ Real.smoothTransition x < 1 / 2 :=
      ⟨1 / 4, by norm_num, by norm_num, Real.smoothTransition_lt_half (by norm_num)⟩
    have hS' : 1 / 2 < Real.smoothTransition (1 - t₀) :=
      Real.half_lt_smoothTransition (by linarith)
    have hlen : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
    have hδβ : α + δ ≤ β := by
      have h1 : α + δ * ((l :: w).length : ℝ) = α + δ + δ * w.length := by
        rw [List.length_cons]
        push_cast
        ring
      have h2 : 0 ≤ δ * (w.length : ℝ) := mul_nonneg hδ.le hlen
      linarith
    have hαt : α < α + δ * t₀ := by
      have := mul_pos hδ ht0
      linarith
    have hts : α + δ * t₀ < α + δ * (1 - t₀) := by
      have : δ * t₀ < δ * (1 - t₀) := mul_lt_mul_of_pos_left (by linarith) hδ
      linarith
    have hsδ : α + δ * (1 - t₀) < α + δ := by
      have := mul_pos hδ ht0
      nlinarith
    -- the depth in the first letter
    have hdepth : ∀ θ, (θ - α) / δ ≤ 1 ↔ θ ≤ α + δ := by
      intro θ
      rw [div_le_one hδ]
      constructor <;> intro h <;> linarith
    have hrH : ∀ θ ∈ Set.Icc α (α + δ), ∀ a,
        r a θ = c - (halfTurn l (e a) ((θ - α) / δ)).re := by
      intro θ hθ a
      rw [hr θ ⟨hθ.1, hθ.2.trans hδβ⟩, strand_cons_of_le l w _ ((hdepth θ).2 hθ.2)]
    have hzH : ∀ θ ∈ Set.Icc α (α + δ), ∀ a,
        z a θ = -(halfTurn l (e a) ((θ - α) / δ)).im := by
      intro θ hθ a
      rw [hz θ ⟨hθ.1, hθ.2.trans hδβ⟩, strand_cons_of_le l w _ ((hdepth θ).2 hθ.2)]
    have hmono := Real.smoothTransition.monotone
    -- the first idle interval
    have hidle1 : IdleOn r e α (α + δ * t₀) := by
      intro θ hθ a b hab
      have hθ' : θ ∈ Set.Icc α (α + δ) := ⟨hθ.1, by linarith [hθ.2]⟩
      rw [hrH θ hθ', hrH θ hθ']
      have hx : (θ - α) / δ ≤ t₀ := by
        rw [div_le_iff₀ hδ]
        linarith [hθ.2]
      have hlt : (halfTurn l (e a) ((θ - α) / δ)).re < (halfTurn l (e b) ((θ - α) / δ)).re := by
        by_cases hc : (e a).val = l.1.val ∧ (e b).val = l.1.val + 1
        · exact halfTurn_re_lt_of_smoothTransition_lt l hc.1 hc.2 ((hmono hx).trans_lt hS)
        · exact halfTurn_re_lt_of_lt l hab hc _
      linarith
    -- the crossing interval
    have hcross : CrossOn r z e l (α + δ * t₀) (α + δ * (1 - t₀)) := by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc α (α + δ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hx0 : 0 < (θ - α) / δ := by
        apply div_pos _ hδ
        linarith [hθ.1]
      have hx1 : (θ - α) / δ < 1 := by
        rw [div_lt_one hδ]
        linarith [hθ.2]
      refine ⟨fun a b hab hc => ?_, fun a b ha hb => ?_⟩
      · rw [hrH θ hθ', hrH θ hθ']
        have := halfTurn_re_lt_of_lt l hab hc ((θ - α) / δ)
        linarith
      · rw [hzH θ hθ', hzH θ hθ']
        have h := halfTurn_im_lt l ha hb hx0 hx1
        cases hl : l.2
        · simp only [hl, Bool.false_eq_true, if_false] at h ⊢
          linarith
        · simp only [hl, if_true] at h ⊢
          linarith
    -- the second idle interval
    have hidle2 : IdleOn r (e.trans (slotSwap l.1)) (α + δ * (1 - t₀)) (α + δ) := by
      intro θ hθ a b hab
      have hθ' : θ ∈ Set.Icc α (α + δ) := ⟨by linarith [hθ.1], hθ.2⟩
      rw [hrH θ hθ', hrH θ hθ']
      have hx : 1 - t₀ ≤ (θ - α) / δ := by
        rw [le_div_iff₀ hδ]
        linarith [hθ.1]
      have hab' : (BraidGroup.adjSwap n l.1 (e a)).val < (BraidGroup.adjSwap n l.1 (e b)).val :=
        hab
      rw [adjSwap_val, adjSwap_val] at hab'
      have hne : (e a).val ≠ (e b).val := by
        intro h
        rw [h] at hab'
        exact lt_irrefl _ hab'
      have hlt : (halfTurn l (e a) ((θ - α) / δ)).re < (halfTurn l (e b) ((θ - α) / δ)).re := by
        by_cases hc : (e b).val = l.1.val ∧ (e a).val = l.1.val + 1
        · exact halfTurn_re_lt_of_lt_smoothTransition l hc.1 hc.2 (hS'.trans_le (hmono hx))
        · have hab'' : e a < e b := by
            rw [Fin.lt_def]
            split_ifs at hab' <;> omega
          refine halfTurn_re_lt_of_lt l hab'' ?_ _
          rintro ⟨h1, h2⟩
          rw [if_pos h1, if_neg (by omega), if_pos h2] at hab'
          omega
      linarith
    refine ⟨α + δ * t₀, α + δ * (1 - t₀), hαt, hts, hsδ.trans_le hδβ, hidle1, hcross, ?_⟩
    rcases eq_or_lt_of_le hδβ with heq | hlt
    · -- the word ends here
      have hw : w = [] := by
        have h1 : α + δ * ((l :: w).length : ℝ) = α + δ + δ * w.length := by
          rw [List.length_cons]
          push_cast
          ring
        have h2 : δ * (w.length : ℝ) ≤ 0 := by linarith
        have h3 : (w.length : ℝ) ≤ 0 := by
          by_contra hcon
          rw [not_le] at hcon
          have := mul_pos hδ hcon
          linarith
        have h4 : w.length = 0 := by
          have : w.length ≤ 0 := by exact_mod_cast h3
          omega
        exact List.length_eq_zero_iff.1 h4
      subst hw
      rw [← heq]
      exact ⟨hsδ, hidle2⟩
    · -- the rest of the word
      have hrec : ReadsOn r z w (e.trans (slotSwap l.1)) (α + δ) β := by
        refine readsOn_of_strand c hδ w (e.trans (slotSwap l.1)) hlt ?_ ?_ ?_
        · have h1 : α + δ * ((l :: w).length : ℝ) = α + δ + δ * w.length := by
            rw [List.length_cons]
            push_cast
            ring
          linarith
        · intro θ hθ a
          have hθ' : θ ∈ Set.Icc α β := ⟨by linarith [hθ.1], hθ.2⟩
          have h1 : 1 ≤ (θ - α) / δ := by
            rw [le_div_iff₀ hδ]
            linarith [hθ.1]
          have h2 : (θ - α) / δ - 1 = (θ - (α + δ)) / δ := by
            field_simp
            ring
          rw [hr θ hθ', strand_cons_of_one_le l w _ h1, h2]
          rfl
        · intro θ hθ a
          have hθ' : θ ∈ Set.Icc α β := ⟨by linarith [hθ.1], hθ.2⟩
          have h1 : 1 ≤ (θ - α) / δ := by
            rw [le_div_iff₀ hδ]
            linarith [hθ.1]
          have h2 : (θ - α) / δ - 1 = (θ - (α + δ)) / δ := by
            field_simp
            ring
          rw [hz θ hθ', strand_cons_of_one_le l w _ h1, h2]
          rfl
      exact hrec.extend_left hsδ.le hidle2

namespace ClosedBraid

/-- **The strands of a closed braid form a loop of configurations**, whose monodromy is the
permutation of the strands of the word. -/
theorem isConfLoop_strandPos (w : List (Fin (n - 1) × Bool)) :
    IsConfLoop (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) where
  contDiff_r k := contDiff_fst.comp (contDiff_strandPos w k)
  contDiff_z k := contDiff_snd.comp (contDiff_strandPos w k)
  pos k θ := lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)
  inj θ a b hr hz := strandPos_injective w θ (Prod.ext hr hz)
  shift_r k θ := by rw [strandPos_add_two_pi]
  shift_z k θ := by rw [strandPos_add_two_pi]

/-- On the closed first turn the strands of a closed braid are those of the geometric braid of
the word, the end of the turn included. -/
theorem strandPos_of_mem_Icc (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    strandPos w k θ = pagePos n (strand w k (w.length * (θ / (2 * Real.pi)))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have h := strandPos_add_two_pi w k 0
    rw [zero_add] at h
    rw [h, strandPos_zero, div_self hpi.ne', mul_one, strand_length, pagePos_natCast]
  · exact strandPos_of_mem_Ico w k h0 hlt

/-- **The closed braid of a word reads the word**: over a full turn the loop of configurations
of the strands of the closed braid of `w` reads `w`, starting with the strand `k` in the slot
`k`. -/
theorem readsOn_strandPos (w : List (Fin (n - 1) × Bool)) :
    ReadsOn (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) w
      (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases Nat.eq_zero_or_pos w.length with hw | hw
  · have hnil : w = [] := List.length_eq_zero_iff.1 hw
    subst hnil
    refine readsOn_of_strand (n : ℝ) one_pos [] (Equiv.refl (Fin n)) hpi ?_ ?_ ?_
    · simp [hpi.le]
    · intro θ hθ a
      rw [strandPos_of_mem_Icc _ a hθ.1 hθ.2]
      simp [pagePos]
    · intro θ hθ a
      rw [strandPos_of_mem_Icc _ a hθ.1 hθ.2]
      simp [pagePos]
  · have hlen : (0 : ℝ) < (w.length : ℝ) := by exact_mod_cast hw
    have hδ : (0 : ℝ) < 2 * Real.pi / w.length := div_pos hpi hlen
    have harg : ∀ θ : ℝ, (θ - 0) / (2 * Real.pi / w.length) = w.length * (θ / (2 * Real.pi)) := by
      intro θ
      rw [sub_zero]
      field_simp
    refine readsOn_of_strand (n : ℝ) hδ w (Equiv.refl (Fin n)) hpi ?_ ?_ ?_
    · rw [zero_add, div_mul_cancel₀ _ hlen.ne']
    · intro θ hθ a
      rw [strandPos_of_mem_Icc _ a hθ.1 hθ.2, harg]
      rfl
    · intro θ hθ a
      rw [strandPos_of_mem_Icc _ a hθ.1 hθ.2, harg]
      rfl

end ClosedBraid

end Braid
