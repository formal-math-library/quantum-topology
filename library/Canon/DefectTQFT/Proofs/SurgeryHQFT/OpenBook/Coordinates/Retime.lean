/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Space
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Excursion

/-!
# The book followed at other depths

A letter followed by its inverse turns only about the middle and the two slots of the letter, so
the angle contracts the excursions to the identity.  Hence, for depths that start at the top of
the word with excursions and end at its bottom, following the word at a steady speed and
following the word with excursions at these depths differ by an isotopy of space.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.angleTurn`: the map of a letter at an angle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.excursionPath`: the contraction of excursions.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.exists_retime`: the isotopy.
-/

open Set Filter Function Manifold
open Complex (normSq I)
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Stages (excursion excursion_cons rot_rot_of_half)

variable {n : ℕ}

/-! ### A letter and its inverse -/

/-- The map of a letter at the angle `φ`. -/
def angleTurn (a : Fin (n - 1) × Bool) (φ : ℝ) (p : ℂ) : ℂ :=
  rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) φ
    (rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ)
      (rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ) p))

/-- The inverse of the map of a letter at the angle `φ`. -/
def angleTurnInv (a : Fin (n - 1) × Bool) (φ : ℝ) (p : ℂ) : ℂ :=
  rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ
    (rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) φ
      (rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) (-φ) p))

theorem rot_add (c p : ℂ) (a b φ ψ : ℝ) :
    rot c a b φ (rot c a b ψ p) = rot c a b (φ + ψ) p := by
  have h : rot c a b ψ p - c =
      Complex.exp ((ψ * cut a b (normSq (p - c)) : ℝ) * I) * (p - c) := by
    rw [rot, add_sub_cancel_left]
  have hn : normSq (rot c a b ψ p - c) = normSq (p - c) := by
    rw [h, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul]
  rw [rot, hn, h, ← mul_assoc, ← Complex.exp_add, rot]
  push_cast
  ring_nf

theorem rot_rot_neg (c p : ℂ) (a b φ : ℝ) : rot c a b φ (rot c a b (-φ) p) = p := by
  rw [rot_add, add_neg_cancel, rot_zero]

/-- Small turns about far centres commute. -/
theorem rot_comm {i j : ℂ} (h : 1 / 4 < ‖i - j‖) (α β : ℝ) (p : ℂ) :
    rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α (rot j ((1 / 10) ^ 2) ((1 / 8) ^ 2) β p) =
      rot j ((1 / 10) ^ 2) ((1 / 8) ^ 2) β (rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α p) := by
  have hsmall : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have key : ∀ {i j : ℂ}, 1 / 4 < ‖i - j‖ → ∀ α β : ℝ, ∀ p : ℂ,
      normSq (p - i) < (1 / 8 : ℝ) ^ 2 →
      rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α (rot j ((1 / 10) ^ 2) ((1 / 8) ^ 2) β p) =
        rot j ((1 / 10) ^ 2) ((1 / 8) ^ 2) β (rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α p) := by
    intro i j h α β p hp
    have far : ∀ q : ℂ, normSq (q - i) < (1 / 8 : ℝ) ^ 2 → (1 / 8 : ℝ) ^ 2 ≤ normSq (q - j) :=
      fun q hq => by
        rw [Complex.normSq_eq_norm_sq] at hq ⊢
        have h₂ : ‖q - i‖ < 1 / 8 :=
          (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hq
        have h₁ := norm_sub_le_norm_sub_add_norm_sub i q j
        rw [norm_sub_rev i q] at h₁
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [rot_of_ge β hsmall (far p hp), rot_of_ge β hsmall (far _ ?_)]
    rw [rot, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    exact hp
  rcases lt_or_ge (normSq (p - i)) ((1 / 8 : ℝ) ^ 2) with hi | hi
  · exact key h α β p hi
  rcases lt_or_ge (normSq (p - j)) ((1 / 8 : ℝ) ^ 2) with hj | hj
  · exact (key (by rwa [norm_sub_rev]) β α p hj).symm
  · rw [rot_of_ge β hsmall hj, rot_of_ge α hsmall hi, rot_of_ge β hsmall hj]

theorem angleTurnInv_angleTurn (a : Fin (n - 1) × Bool) (φ : ℝ) (p : ℂ) :
    angleTurnInv a φ (angleTurn a φ p) = p := by
  simp only [angleTurnInv, angleTurn, rot_neg_rot, rot_rot_neg]

theorem angleTurn_angleTurnInv (a : Fin (n - 1) × Bool) (φ : ℝ) (p : ℂ) :
    angleTurn a φ (angleTurnInv a φ p) = p := by
  simp only [angleTurnInv, angleTurn, rot_neg_rot, rot_rot_neg]

theorem angleTurn_zero (a : Fin (n - 1) × Bool) (p : ℂ) : angleTurn a 0 p = p := by
  simp [angleTurn, rot_zero]

/-- **After a half turn the angles add.** -/
theorem angleTurn_add (a : Fin (n - 1) × Bool) {ψ : ℝ} (hψ : Complex.exp (ψ * I) = -1) (φ : ℝ)
    (p : ℂ) : angleTurn a φ (angleTurn a ψ p) = angleTurn a (φ + ψ) p := by
  have hc : (a.1.val : ℂ) + ((a.1.val + 1 : ℕ) : ℂ) = 2 * centre a := by
    rw [centre]
    push_cast
    ring
  have hi : ‖(a.1.val : ℂ) - centre a‖ = 1 / 2 := by
    rw [centre, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    norm_num
  have hj : ‖((a.1.val + 1 : ℕ) : ℂ) - centre a‖ = 1 / 2 := by
    rw [centre]
    push_cast
    rw [show (a.1.val : ℂ) + 1 - (a.1.val + 1 / 2) = 1 / 2 by ring]
    norm_num
  have hij : 1 / 4 < ‖(a.1.val : ℂ) - ((a.1.val + 1 : ℕ) : ℂ)‖ := by
    have := one_le_norm_natCast_sub (Nat.succ_ne_self a.1.val).symm
    linarith
  simp only [angleTurn]
  rw [← rot_rot_of_half hc hi hψ (-φ), ← rot_rot_of_half ((add_comm _ _).trans hc) hj hψ (-φ),
    rot_add (centre a), rot_add (a.1.val : ℂ), rot_comm hij, rot_comm hij, rot_add,
    ← neg_add]

theorem angleTurn_of_notMem_box (a : Fin (n - 1) × Bool) (φ : ℝ) {p : ℂ} (hp : p ∉ box n) :
    angleTurn a φ p = p := by
  have ha : (a.1.val : ℝ) + 2 ≤ n := by
    have := a.1.isLt
    exact_mod_cast (show a.1.val + 2 ≤ n by omega)
  have h₀ : (0 : ℝ) ≤ a.1.val := by positivity
  simp only [angleTurn]
  rw [rot_of_ge (c := ((a.1.val + 1 : ℕ) : ℂ)) _ (by norm_num)
      (normSq_ge_of_notMem_box hp (by norm_num) (by simp; linarith) (by simp; linarith)
        (by simp) (by norm_num)),
    rot_of_ge (c := (a.1.val : ℂ)) _ (by norm_num)
      (normSq_ge_of_notMem_box hp (by norm_num) (by simp; linarith) (by simp; linarith)
        (by simp) (by norm_num)),
    rot_of_ge _ (by norm_num) (normSq_ge_of_notMem_box hp (by norm_num)
      (by simp [centre]; linarith) (by simp [centre]; linarith) (by simp [centre]) (by norm_num))]

theorem turn_append : ∀ (u v : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ),
    turn (u ++ v) s p = turn v (s - u.length) (turn u s p)
  | [], v, s, p => by simp [turn]
  | a :: u, v, s, p => by
    rw [List.cons_append, turn, turn, turn_append u v, List.length_cons, Nat.cast_succ,
      show s - 1 - (u.length : ℝ) = s - ((u.length : ℝ) + 1) by ring]

/-- The angle of a letter followed by its inverse. -/
def pairAngle (a : Fin (n - 1) × Bool) (s : ℝ) : ℝ :=
  Braid.turnAngle a.2 s - Braid.turnAngle a.2 (s - 1)

theorem contDiff_pairAngle (a : Fin (n - 1) × Bool) : ContDiff ℝ ∞ (pairAngle a) :=
  (Braid.contDiff_turnAngle a.2).sub
    ((Braid.contDiff_turnAngle a.2).comp (contDiff_id.sub contDiff_const))

theorem pairAngle_of_nonpos (a : Fin (n - 1) × Bool) {s : ℝ} (hs : s ≤ 0) :
    pairAngle a s = 0 := by
  rw [pairAngle, Braid.turnAngle_of_nonpos _ hs, Braid.turnAngle_of_nonpos _ (by linarith),
    sub_self]

theorem pairAngle_of_two_le (a : Fin (n - 1) × Bool) {s : ℝ} (hs : 2 ≤ s) :
    pairAngle a s = 0 := by
  rw [pairAngle, turnAngle_of_one_le _ (by linarith : (1 : ℝ) ≤ s),
    turnAngle_of_one_le _ (by linarith : (1 : ℝ) ≤ s - 1), sub_self]

/-- **A letter and its inverse make one turn by the difference of their angles.** -/
theorem turn_pair (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) :
    turn [a, (a.1, !a.2)] s p = angleTurn a (pairAngle a s) p := by
  have hneg : Braid.turnAngle (!a.2) (s - 1) = -Braid.turnAngle a.2 (s - 1) := by
    cases a.2 <;> simp [Braid.turnAngle]
  show angleTurn a (Braid.turnAngle (!a.2) (s - 1))
    (angleTurn a (Braid.turnAngle a.2 s) p) = _
  rw [hneg]
  rcases le_or_gt s 1 with hs | hs
  · rw [Braid.turnAngle_of_nonpos _ (by linarith : s - 1 ≤ 0), neg_zero, angleTurn_zero,
      pairAngle, Braid.turnAngle_of_nonpos _ (by linarith : s - 1 ≤ 0), sub_zero]
  · rw [angleTurn_add a (Braid.exp_turnAngle_of_one_le a.2 hs.le), pairAngle, neg_add_eq_sub]

/-! ### The contraction of excursions -/

/-- The maps of excursions with all angles scaled by `r`. -/
def excursionPath : List (Fin (n - 1) × Bool) → ℝ → ℝ → ℂ → ℂ
  | [], _, _, p => p
  | a :: l, r, s, p => excursionPath l r (s - 2) (angleTurn a (r * pairAngle a s) p)

/-- The inverses of `excursionPath`. -/
def excursionPathInv : List (Fin (n - 1) × Bool) → ℝ → ℝ → ℂ → ℂ
  | [], _, _, p => p
  | a :: l, r, s, p => angleTurnInv a (r * pairAngle a s) (excursionPathInv l r (s - 2) p)

theorem excursionPathInv_excursionPath : ∀ (l : List (Fin (n - 1) × Bool)) (r s : ℝ) (p : ℂ),
    excursionPathInv l r s (excursionPath l r s p) = p
  | [], _, _, _ => rfl
  | a :: l, r, s, p => by
    rw [excursionPath, excursionPathInv, excursionPathInv_excursionPath l,
      angleTurnInv_angleTurn]

theorem excursionPath_excursionPathInv : ∀ (l : List (Fin (n - 1) × Bool)) (r s : ℝ) (p : ℂ),
    excursionPath l r s (excursionPathInv l r s p) = p
  | [], _, _, _ => rfl
  | a :: l, r, s, p => by
    rw [excursionPathInv, excursionPath, angleTurn_angleTurnInv,
      excursionPath_excursionPathInv l]

theorem excursionPath_zero : ∀ (l : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ),
    excursionPath l 0 s p = p
  | [], _, _ => rfl
  | a :: l, s, p => by rw [excursionPath, zero_mul, angleTurn_zero, excursionPath_zero l]

theorem excursionPath_of_nonpos : ∀ (l : List (Fin (n - 1) × Bool)) (r : ℝ) {s : ℝ}, s ≤ 0 →
    ∀ p : ℂ, excursionPath l r s p = p
  | [], _, _, _, _ => rfl
  | a :: l, r, s, hs, p => by
    rw [excursionPath, pairAngle_of_nonpos a hs, mul_zero, angleTurn_zero,
      excursionPath_of_nonpos l r (by linarith)]

theorem excursionPath_of_length_le : ∀ (l : List (Fin (n - 1) × Bool)) (r : ℝ) {s : ℝ},
    ((excursion l).length : ℝ) ≤ s → ∀ p : ℂ, excursionPath l r s p = p
  | [], _, _, _, _ => rfl
  | a :: l, r, s, hs, p => by
    rw [excursion_cons, List.length_cons, List.length_cons] at hs
    push_cast at hs
    have : (0 : ℝ) ≤ (excursion l).length := by positivity
    rw [excursionPath, pairAngle_of_two_le a (by linarith), mul_zero, angleTurn_zero,
      excursionPath_of_length_le l r (by linarith)]

theorem excursionPath_one : ∀ (l : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ),
    excursionPath l 1 s p = turn (excursion l) s p
  | [], _, _ => rfl
  | a :: l, s, p => by
    rw [excursionPath, one_mul, excursionPath_one l, ← turn_pair, excursion_cons,
      show a :: (a.1, !a.2) :: excursion l = [a, (a.1, !a.2)] ++ excursion l from rfl,
      turn_append]
    norm_num

theorem excursionPath_of_notMem_box : ∀ (l : List (Fin (n - 1) × Bool)) (r s : ℝ) {p : ℂ},
    p ∉ box n → excursionPath l r s p = p
  | [], _, _, _, _ => rfl
  | a :: l, r, s, p, hp => by
    rw [excursionPath, angleTurn_of_notMem_box a _ hp, excursionPath_of_notMem_box l r _ hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_excursionPath : ∀ (l : List (Fin (n - 1) × Bool)) {r s : E → ℝ} {f : E → ℂ},
    ContDiff ℝ ∞ r → ContDiff ℝ ∞ s → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun x => excursionPath l (r x) (s x) (f x)
  | [], _, _, _, _, _, hf => hf
  | a :: l, _, _, _, hr, hs, hf => by
    have h := hr.mul ((contDiff_pairAngle a).comp hs)
    exact contDiff_excursionPath l hr (hs.sub contDiff_const)
      (contDiff_rot _ _ _ h (contDiff_rot _ _ _ h.neg (contDiff_rot _ _ _ h.neg hf)))

theorem contDiff_excursionPathInv : ∀ (l : List (Fin (n - 1) × Bool)) {r s : E → ℝ} {f : E → ℂ},
    ContDiff ℝ ∞ r → ContDiff ℝ ∞ s → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun x => excursionPathInv l (r x) (s x) (f x)
  | [], _, _, _, _, _, hf => hf
  | a :: l, _, _, _, hr, hs, hf => by
    have h := hr.mul ((contDiff_pairAngle a).comp hs)
    exact contDiff_rot _ _ _ h (contDiff_rot _ _ _ h
      (contDiff_rot _ _ _ h.neg (contDiff_excursionPathInv l hr (hs.sub contDiff_const) hf)))

/-! ### The loop -/

variable (l w : List (Fin (n - 1) × Bool)) (σ : ℝ → ℝ)

/-- The depth below the excursions. -/
def belowDepth (u : ℝ) : ℝ :=
  σ u - (excursion l).length

/-- The depth mixed with the steady one. -/
def mixedDepth (r u : ℝ) : ℝ :=
  r * (w.length * u) + (1 - r) * belowDepth l σ u

/-- The change from the steady speed to the depths `σ` at the proportion `r`. -/
def retimed (r u : ℝ) (z : ℂ) : ℂ :=
  turn w (belowDepth l σ u) (excursionPath l r (σ u) (turnInv w (mixedDepth l w σ r u) z))

/-- The inverse of `retimed`. -/
def retimedInv (r u : ℝ) (z : ℂ) : ℂ :=
  turn w (mixedDepth l w σ r u) (excursionPathInv l r (σ u) (turnInv w (belowDepth l σ u) z))

variable {l w σ}

theorem retimed_retimedInv (r u : ℝ) (z : ℂ) : retimed l w σ r u (retimedInv l w σ r u z) = z := by
  rw [retimed, retimedInv, turnInv_turn, excursionPath_excursionPathInv, turn_turnInv]

theorem retimedInv_retimed (r u : ℝ) (z : ℂ) : retimedInv l w σ r u (retimed l w σ r u z) = z := by
  rw [retimed, retimedInv, turnInv_turn, excursionPathInv_excursionPath, turn_turnInv]

theorem retimed_zero (u : ℝ) (z : ℂ) : retimed l w σ 0 u z = z := by
  rw [retimed, excursionPath_zero, mixedDepth, zero_mul, zero_add, sub_zero, one_mul,
    turn_turnInv]

theorem retimed_of_notMem_box (r u : ℝ) {z : ℂ} (hz : z ∉ box n) :
    retimed l w σ r u z = z := by
  have h : ∀ s, turnInv w s z = z := fun s => by
    conv_lhs => rw [← turn_of_notMem_box w s hz, turnInv_turn]
  rw [retimed, h, excursionPath_of_notMem_box l _ _ hz, turn_of_notMem_box w _ hz]

theorem retimed_of_nonpos (hσ₀ : ∀ t ≤ 0, σ t ≤ 0) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : u ≤ 0) (z : ℂ) : retimed l w σ r u z = z := by
  have hb : belowDepth l σ u ≤ 0 := by
    have : (0 : ℝ) ≤ (excursion l).length := by positivity
    rw [belowDepth]
    linarith [hσ₀ u hu]
  have hm : mixedDepth l w σ r u ≤ 0 := by
    have h₁ : (w.length : ℝ) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    rw [mixedDepth]
    nlinarith [hr.1, hr.2]
  rw [retimed, excursionPath_of_nonpos l _ (hσ₀ u hu), turn_of_nonpos w hb,
    turnInv_of_nonpos w hm]

theorem retimed_of_one_le (hσ₁ : ∀ t, 1 ≤ t → ((excursion l ++ w).length : ℝ) ≤ σ t) {r u : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : 1 ≤ u) (z : ℂ) : retimed l w σ r u z = z := by
  have h := hσ₁ u hu
  rw [List.length_append, Nat.cast_add] at h
  have hw : (0 : ℝ) ≤ w.length := by positivity
  have hb : (w.length : ℝ) ≤ belowDepth l σ u := by
    rw [belowDepth]
    linarith
  have hm : (w.length : ℝ) ≤ mixedDepth l w σ r u := by
    have h₁ : (w.length : ℝ) ≤ w.length * u := le_mul_of_one_le_right hw hu
    rw [mixedDepth]
    nlinarith [hr.1, hr.2]
  have hinv : turnInv w (mixedDepth l w σ r u) z = turnInv w w.length z := by
    refine turn_injective w (mixedDepth l w σ r u) ?_
    rw [turn_turnInv, turn_of_length_le w hm, turn_turnInv]
  rw [retimed, excursionPath_of_length_le l _ (by linarith), turn_of_length_le w hb, hinv,
    turn_turnInv]

theorem retimed_one (u : ℝ) (z : ℂ) :
    retimed l w σ 1 u (turn w (w.length * u) z) = turn (excursion l ++ w) (σ u) z := by
  rw [retimed, mixedDepth, one_mul, sub_self, zero_mul, add_zero, turnInv_turn,
    excursionPath_one, belowDepth, ← turn_append]

variable (l w)

theorem contDiff_retimed (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => retimed l w σ x.1 x.2.1 x.2.2 := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => σ x.2.1 :=
    hσ.comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_turn w (h.sub contDiff_const) (contDiff_excursionPath l contDiff_fst h
    (contDiff_turnInv w ((contDiff_fst.mul (contDiff_const.mul
      (contDiff_fst.comp contDiff_snd))).add ((contDiff_const.sub contDiff_fst).mul
        (h.sub contDiff_const))) (contDiff_snd.comp contDiff_snd)))

theorem contDiff_retimedInv (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => retimedInv l w σ x.1 x.2.1 x.2.2 := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => σ x.2.1 :=
    hσ.comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_turn w ((contDiff_fst.mul (contDiff_const.mul
    (contDiff_fst.comp contDiff_snd))).add ((contDiff_const.sub contDiff_fst).mul
      (h.sub contDiff_const))) (contDiff_excursionPathInv l contDiff_fst h
        (contDiff_turnInv w (h.sub contDiff_const) (contDiff_snd.comp contDiff_snd)))

/-- A path of maps that is the identity before `0` and after `1`, read on the fractional part of
the time, is smooth. -/
theorem contDiff_fract {G : ℝ → ℝ → ℂ → ℂ}
    (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => G x.1 x.2.1 x.2.2) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (h₀ : ∀ r u z, u ≤ 0 → G (a r) u z = z)
    (h₁ : ∀ r u z, 1 ≤ u → G (a r) u z = z) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => G (a x.1) (Int.fract x.2.1) x.2.2 := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set m : ℤ := ⌊x₀.2.1 + 1 / 2⌋ with hm
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ =>
      G (a x.1) (x.2.1 - m) (G (a x.1) (x.2.1 - m + 1) x.2.2) := by
    have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.1 - (m : ℝ) :=
      (contDiff_fst.comp contDiff_snd).sub contDiff_const
    exact hG.comp ((ha.comp contDiff_fst).prodMk (hu.prodMk
      (hG.comp ((ha.comp contDiff_fst).prodMk
        ((hu.add contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))))))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  have hlo := Int.floor_le (x₀.2.1 + 1 / 2)
  have hhi := Int.lt_floor_add_one (x₀.2.1 + 1 / 2)
  rw [← hm] at hlo hhi
  have hev : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 x₀, x.2.1 ∈ Ioo ((m : ℝ) - 1) (m + 1) :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show (m : ℝ) - 1 < x₀.2.1 by linarith)
        (show x₀.2.1 < (m : ℝ) + 1 by linarith))
  filter_upwards [hev] with x hx
  rcases le_or_gt (m : ℝ) x.2.1 with hge | hlt
  · have e : Int.fract x.2.1 = x.2.1 - m :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith [hx.2], ⟨m, by ring⟩⟩
    rw [e, h₁ x.1 (x.2.1 - m + 1) _ (by linarith)]
  · have e : Int.fract x.2.1 = x.2.1 - m + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith, ⟨m - 1, by push_cast; ring⟩⟩
    rw [e, h₀ x.1 (x.2.1 - m) _ (by linarith)]

/-- **Following the word at a steady speed and following it with excursions at the depths `σ`
differ by an isotopy of space with compact support.** -/
theorem exists_retime (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ t ≤ 0, σ t ≤ 0)
    (hσ₁ : ∀ t, 1 ≤ t → ((excursion l ++ w).length : ℝ) ≤ σ t) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Θ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z.re < n →
        Θ 1 (spot n (turn w (w.length * t) z) t) = spot n (turn (excursion l ++ w) (σ t) z) t := by
  set a := Real.smoothTransition
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff
  have hmem : ∀ r, a r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hinv₀ : ∀ r u z, u ≤ 0 → retimedInv l w σ (a r) u z = z := fun r u z hu => by
    conv_lhs => rw [← retimed_of_nonpos (l := l) (w := w) hσ₀ (hmem r) hu z, retimedInv_retimed]
  have hinv₁ : ∀ r u z, 1 ≤ u → retimedInv l w σ (a r) u z = z := fun r u z hu => by
    conv_lhs => rw [← retimed_of_one_le (l := l) (w := w) hσ₁ (hmem r) hu z, retimedInv_retimed]
  obtain ⟨Θ, hΘ, hΘs⟩ := exists_turnFamily (n := n)
    (H := fun r t z => retimed l w σ (a r) (Int.fract t) z)
    (H' := fun r t z => retimedInv l w σ (a r) (Int.fract t) z)
    (contDiff_fract (contDiff_retimed l w hσ) ha
      (fun r u z hu => retimed_of_nonpos hσ₀ (hmem r) hu z)
      fun r u z hu => retimed_of_one_le hσ₁ (hmem r) hu z)
    (contDiff_fract (contDiff_retimedInv l w hσ) ha hinv₀ hinv₁)
    (fun r t z k => by rw [Int.fract_add_intCast]) (fun r t z k => by rw [Int.fract_add_intCast])
    (fun r t z => retimed_retimedInv _ _ z) (fun r t z => retimedInv_retimed _ _ z)
    (fun t z => by rw [show a 0 = 0 from Real.smoothTransition.zero, retimed_zero])
    (fun r t z hz => retimed_of_notMem_box _ _ hz)
  refine ⟨Θ, hΘ, fun t ht z hz => ?_⟩
  rw [hΘs 1 t _ ((re_turn_lt_iff _).2 hz)]
  simp only [a, Real.smoothTransition.one]
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩, retimed_one]
  · rw [← retimed_one, Int.fract_one,
      retimed_of_nonpos hσ₀ (right_mem_Icc.2 zero_le_one) le_rfl,
      retimed_of_one_le hσ₁ (right_mem_Icc.2 zero_le_one) le_rfl]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
