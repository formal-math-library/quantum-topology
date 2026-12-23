/-
An isotopy of the plane that follows a braid and translates small discs about its points.
-/
import Canon.Braid.Geometric
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Clasper.RadialTurn

/-!
# Following a braid by smooth maps of the plane

For a word `w` in the generators the maps `turn w s` of the picture plane follow the strands of
the geometric braid down to the depth `s`.  Near a strand they are translations, so a direction
at a slot is carried to the same direction: this is the blackboard framing.  They are smooth in
the depth and the point together, are diffeomorphisms that preserve orientation, and are the
identity outside a box about the slots.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.turn w s`: the maps, with inverse `turnInv w s`.
* `DefectTQFT.SurgeryHQFT.OpenBook.seam w s`: the maps near the depth where the closed braid
  starts a new turn.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.turn_near`: near a slot `turn` is the translation to the
  strand.
* `DefectTQFT.SurgeryHQFT.OpenBook.det_fderiv_turn_pos`: the maps preserve orientation.
-/

open scoped ContDiff
open Complex (normSq I)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- A smooth cut-off of the squared distance: `1` up to `a`, `0` from `b` on. -/
def cut (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((b - x) / (b - a))

theorem cut_of_le {a b x : ℝ} (hab : a < b) (h : x ≤ a) : cut a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem cut_of_ge {a b x : ℝ} (hab : a < b) (h : b ≤ x) : cut a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem contDiff_normSq : ContDiff ℝ ∞ (fun z : ℂ => normSq z) := by
  simp only [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- The turn by the angle `φ` about `c`, damped to the identity between the squared distances
`a` and `b` from `c`. -/
def rot (c : ℂ) (a b φ : ℝ) (p : ℂ) : ℂ :=
  c + Complex.exp ((φ * cut a b (normSq (p - c)) : ℝ) * I) * (p - c)

theorem contDiff_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) (a b : ℝ)
    {φ : E → ℝ} {f : E → ℂ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => rot c a b (φ x) (f x) := by
  have h₁ : ContDiff ℝ ∞ fun x => cut a b (normSq (f x - c)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_normSq.comp (hf.sub contDiff_const))).div_const _)
  exact contDiff_const.add ((Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (hφ.mul h₁)).mul contDiff_const)).mul
      (hf.sub contDiff_const))

theorem rot_of_le {c p : ℂ} {a b : ℝ} (φ : ℝ) (hab : a < b) (h : normSq (p - c) ≤ a) :
    rot c a b φ p = c + Complex.exp (φ * I) * (p - c) := by
  rw [rot, cut_of_le hab h, mul_one]

theorem rot_of_ge {c p : ℂ} {a b : ℝ} (φ : ℝ) (hab : a < b) (h : b ≤ normSq (p - c)) :
    rot c a b φ p = p := by
  simp [rot, cut_of_ge hab h]

theorem rot_zero (c p : ℂ) (a b : ℝ) : rot c a b 0 p = p := by
  simp [rot]

theorem rot_neg_rot (c p : ℂ) (a b φ : ℝ) : rot c a b (-φ) (rot c a b φ p) = p := by
  have h : rot c a b φ p - c =
      Complex.exp ((φ * cut a b (normSq (p - c)) : ℝ) * I) * (p - c) := by
    rw [rot, add_sub_cancel_left]
  have hn : normSq (rot c a b φ p - c) = normSq (p - c) := by
    rw [h, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul]
  rw [rot, hn, h, ← mul_assoc, ← Complex.exp_add]
  simp

variable {n : ℕ}

/-- The midpoint of the two slots of a letter. -/
def centre (a : Fin (n - 1) × Bool) : ℂ :=
  (a.1.val : ℂ) + 1 / 2

/-- The map of one letter at the time `s`: the turn about the midpoint of its two slots, after
turns back about each of them. -/
def letterTurn (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) : ℂ :=
  rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) (Braid.turnAngle a.2 s)
    (rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-Braid.turnAngle a.2 s)
      (rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-Braid.turnAngle a.2 s) p))

/-- The inverse of the map of one letter. -/
def letterTurnInv (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) : ℂ :=
  rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (Braid.turnAngle a.2 s)
    (rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (Braid.turnAngle a.2 s)
      (rot (centre a) ((5 / 8) ^ 2) ((7 / 8) ^ 2) (-Braid.turnAngle a.2 s) p))

/-- **The maps of the picture plane that follow the braid of `w`** down to the depth `s`. -/
def turn : List (Fin (n - 1) × Bool) → ℝ → ℂ → ℂ
  | [], _, p => p
  | a :: w, s, p => turn w (s - 1) (letterTurn a s p)

/-- The inverse of `turn w s`. -/
def turnInv : List (Fin (n - 1) × Bool) → ℝ → ℂ → ℂ
  | [], _, p => p
  | a :: w, s, p => letterTurnInv a s (turnInv w (s - 1) p)

/-- The map near the depth where the closed braid of `w` starts a turn: `turn w s` after it, and
before it the map of one turn before, preceded by the inverse of the map of the whole word. -/
def seam (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) : ℂ :=
  turn w s (turn w (s + w.length) (turnInv w w.length p))

theorem letterTurnInv_letterTurn (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) :
    letterTurnInv a s (letterTurn a s p) = p := by
  have h : ∀ (c q : ℂ) (u v φ : ℝ), rot c u v φ (rot c u v (-φ) q) = q := fun c q u v φ => by
    simpa using rot_neg_rot c q u v (-φ)
  simp only [letterTurnInv, letterTurn, rot_neg_rot, h]

theorem letterTurn_letterTurnInv (a : Fin (n - 1) × Bool) (s : ℝ) (p : ℂ) :
    letterTurn a s (letterTurnInv a s p) = p := by
  have h : ∀ (c q : ℂ) (u v φ : ℝ), rot c u v φ (rot c u v (-φ) q) = q := fun c q u v φ => by
    simpa using rot_neg_rot c q u v (-φ)
  simp only [letterTurnInv, letterTurn, rot_neg_rot, h]

theorem turnInv_turn : ∀ (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ),
    turnInv w s (turn w s p) = p
  | [], _, _ => rfl
  | a :: w, s, p => by rw [turn, turnInv, turnInv_turn w, letterTurnInv_letterTurn]

theorem turn_turnInv : ∀ (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ),
    turn w s (turnInv w s p) = p
  | [], _, _ => rfl
  | a :: w, s, p => by rw [turnInv, turn, letterTurn_letterTurnInv, turn_turnInv w]

theorem turn_injective (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    Function.Injective (turn w s) :=
  Function.LeftInverse.injective (turnInv_turn w s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_letterTurn (a : Fin (n - 1) × Bool) {s : E → ℝ} {f : E → ℂ}
    (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => letterTurn a (s x) (f x) :=
  have h := (Braid.contDiff_turnAngle a.2).comp hs
  contDiff_rot _ _ _ h (contDiff_rot _ _ _ h.neg (contDiff_rot _ _ _ h.neg hf))

theorem contDiff_turn : ∀ (w : List (Fin (n - 1) × Bool)) {s : E → ℝ} {f : E → ℂ},
    ContDiff ℝ ∞ s → ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => turn w (s x) (f x)
  | [], _, _, _, hf => hf
  | a :: w, _, _, hs, hf =>
    contDiff_turn w (hs.sub contDiff_const) (contDiff_letterTurn a hs hf)

theorem contDiff_turnInv : ∀ (w : List (Fin (n - 1) × Bool)) {s : E → ℝ} {f : E → ℂ},
    ContDiff ℝ ∞ s → ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => turnInv w (s x) (f x)
  | [], _, _, _, hf => hf
  | a :: w, _, _, hs, hf => by
    have h := (Braid.contDiff_turnAngle a.2).comp hs
    exact contDiff_rot _ _ _ h (contDiff_rot _ _ _ h
      (contDiff_rot _ _ _ h.neg (contDiff_turnInv w (hs.sub contDiff_const) hf)))

theorem continuous_turn (w : List (Fin (n - 1) × Bool)) :
    Continuous fun x : ℂ × ℝ => turn w x.2 x.1 :=
  (contDiff_turn w contDiff_snd contDiff_fst).continuous

theorem turn_of_nonpos : ∀ (w : List (Fin (n - 1) × Bool)) {s : ℝ}, s ≤ 0 → ∀ p : ℂ,
    turn w s p = p
  | [], _, _, _ => rfl
  | a :: w, s, hs, p => by
    rw [turn, turn_of_nonpos w (by linarith)]
    simp [letterTurn, Braid.turnAngle_of_nonpos _ hs, rot_zero]

theorem turn_zero (w : List (Fin (n - 1) × Bool)) (p : ℂ) : turn w 0 p = p :=
  turn_of_nonpos w le_rfl p

theorem turnInv_of_nonpos (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : s ≤ 0) (p : ℂ) :
    turnInv w s p = p := by
  conv_lhs => rw [← turn_of_nonpos w hs p]
  exact turnInv_turn w s p

theorem turnAngle_of_one_le (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Braid.turnAngle b s = Braid.turnAngle b 1 := by
  rw [Braid.turnAngle, Braid.turnAngle, Real.smoothTransition.one_of_one_le hs,
    Real.smoothTransition.one]

theorem turn_of_length_le : ∀ (w : List (Fin (n - 1) × Bool)) {s : ℝ}, (w.length : ℝ) ≤ s →
    ∀ p : ℂ, turn w s p = turn w w.length p
  | [], _, _, _ => rfl
  | a :: w, s, hs, p => by
    have hlen : ((a :: w).length : ℝ) = w.length + 1 := by simp
    have hw : (0 : ℝ) ≤ w.length := by positivity
    rw [hlen] at hs ⊢
    rw [turn, turn, turn_of_length_le w (by linarith), turn_of_length_le w (s := w.length + 1 - 1)
      (by linarith)]
    simp only [letterTurn, turnAngle_of_one_le a.2 (s := s) (by linarith),
      turnAngle_of_one_le a.2 (s := (w.length : ℝ) + 1) (by linarith)]

theorem seam_of_nonneg (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : 0 ≤ s) (p : ℂ) :
    seam w s p = turn w s p := by
  rw [seam, turn_of_length_le w (s := s + w.length) (by linarith), turn_turnInv]

theorem seam_of_nonpos (w : List (Fin (n - 1) × Bool)) {s : ℝ} (hs : s ≤ 0) (p : ℂ) :
    seam w s p = turn w (s + w.length) (turnInv w w.length p) := by
  rw [seam, turn_of_nonpos w hs]

theorem contDiff_seam (w : List (Fin (n - 1) × Bool)) {s : E → ℝ} {f : E → ℂ}
    (hs : ContDiff ℝ ∞ s) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => seam w (s x) (f x) :=
  contDiff_turn w hs (contDiff_turn w (hs.add contDiff_const)
    (contDiff_turnInv w contDiff_const hf))

/-! ### Near a slot -/

theorem normSq_natCast_sub_ge {i k : ℕ} (h : i ≠ k) (o : ℂ) (ho : ‖o‖ ≤ 1 / 10) :
    (1 / 8 : ℝ) ^ 2 ≤ normSq ((k : ℂ) + o - i) := by
  have h₁ : (1 : ℝ) ≤ ‖(k : ℂ) - i‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.lt_or_gt_of_ne h with hik | hik
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hik
      rw [abs_of_nonpos (by linarith)]
      linarith
  have h₂ := norm_sub_norm_le ((k : ℂ) - i) (-o)
  rw [norm_neg, sub_neg_eq_add, sub_add_eq_add_sub] at h₂
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem exp_mul_exp_neg (φ : ℝ) (o : ℂ) :
    Complex.exp (φ * I) * (Complex.exp ((-φ : ℝ) * I) * o) = o := by
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem letterTurn_near (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) {o : ℂ}
    (ho : ‖o‖ ≤ 1 / 10) : letterTurn a s (k.val + o) = Braid.halfTurn a k s + o := by
  set φ := Braid.turnAngle a.2 s with hφ
  have hno : normSq o ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg o) ho 2
  have hrot : normSq (Complex.exp ((-φ : ℝ) * I) * o) = normSq o := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hrot' : ‖Complex.exp ((-φ : ℝ) * I) * o‖ ≤ 1 / 10 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ho
  have hsmall : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have hbig : ((5 : ℝ) / 8) ^ 2 < (7 / 8) ^ 2 := by norm_num
  have hbound : ∀ e : ℂ, ‖e‖ = 1 / 2 → ∀ d : ℂ, ‖d‖ ≤ 1 / 10 →
      normSq (e + d) ≤ (5 / 8 : ℝ) ^ 2 := fun e he d hd => by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le e d).trans (by linarith)) 2
  rcases eq_or_ne k.val a.1.val with hk | hk
  · -- the strand on the left
    have e₁ : rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ) (k.val + o) =
        k.val + o := rot_of_ge _ hsmall (normSq_natCast_sub_ge (by omega) o ho)
    have e₂ : rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ) (k.val + o) =
        (a.1.val : ℂ) + Complex.exp ((-φ : ℝ) * I) * o := by
      rw [hk, rot_of_le _ hsmall (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
    rw [letterTurn, ← hφ, e₁, e₂, rot_of_le _ hbig, Braid.halfTurn, if_pos hk, ← hφ]
    · have hI : Complex.exp (φ * I) * ((a.1.val : ℂ) + Complex.exp ((-φ : ℝ) * I) * o - centre a) =
          -(1 / 2) * Complex.exp (φ * I) + o := by
        conv_rhs => rw [← exp_mul_exp_neg φ o]
        rw [centre]
        ring
      rw [hI, centre]
      ring
    · rw [centre, show (a.1.val : ℂ) + Complex.exp ((-φ : ℝ) * I) * o - (a.1.val + 1 / 2) =
        -(1 / 2) + Complex.exp ((-φ : ℝ) * I) * o by ring]
      exact hbound _ (by norm_num) _ hrot'
  rcases eq_or_ne k.val (a.1.val + 1) with hk' | hk'
  · -- the strand on the right
    have e₁ : rot ((a.1.val + 1 : ℕ) : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ) (k.val + o) =
        ((a.1.val + 1 : ℕ) : ℂ) + Complex.exp ((-φ : ℝ) * I) * o := by
      rw [hk', rot_of_le _ hsmall (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
    have e₂ : rot (a.1.val : ℂ) ((1 / 10) ^ 2) ((1 / 8) ^ 2) (-φ)
        (((a.1.val + 1 : ℕ) : ℂ) + Complex.exp ((-φ : ℝ) * I) * o) =
        ((a.1.val + 1 : ℕ) : ℂ) + Complex.exp ((-φ : ℝ) * I) * o :=
      rot_of_ge _ hsmall (normSq_natCast_sub_ge (by omega) _ hrot')
    rw [letterTurn, ← hφ, e₁, e₂, rot_of_le _ hbig, Braid.halfTurn, if_neg hk, if_pos hk', ← hφ]
    · have hI : Complex.exp (φ * I) *
          (((a.1.val + 1 : ℕ) : ℂ) + Complex.exp ((-φ : ℝ) * I) * o - centre a) =
          1 / 2 * Complex.exp (φ * I) + o := by
        conv_rhs => rw [← exp_mul_exp_neg φ o]
        rw [centre]
        push_cast
        ring
      rw [hI, centre]
      ring
    · rw [centre, show ((a.1.val + 1 : ℕ) : ℂ) + Complex.exp ((-φ : ℝ) * I) * o -
        (a.1.val + 1 / 2) = 1 / 2 + Complex.exp ((-φ : ℝ) * I) * o by push_cast; ring]
      exact hbound _ (by norm_num) _ hrot'
  · -- the other strands stay
    have e₁ := rot_of_ge (-φ) hsmall
      (normSq_natCast_sub_ge (i := a.1.val + 1) (k := k.val) (Ne.symm hk') o ho)
    have e₂ := rot_of_ge (-φ) hsmall
      (normSq_natCast_sub_ge (i := a.1.val) (k := k.val) (Ne.symm hk) o ho)
    rw [letterTurn, ← hφ, e₁, e₂, rot_of_ge _ hbig, Braid.halfTurn, if_neg hk, if_neg hk']
    have h₁ : (3 / 2 : ℝ) ≤ ‖(k.val : ℂ) - centre a‖ := by
      rw [centre, show (k.val : ℂ) - (a.1.val + 1 / 2) =
        (((k.val : ℝ) - (a.1.val + 1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
      rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
      · have : (k.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : (a.1.val : ℝ) + 2 ≤ k.val := by
          exact_mod_cast (show a.1.val + 2 ≤ k.val by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h₂ := norm_sub_norm_le ((k.val : ℂ) - centre a) (-o)
    rw [norm_neg, sub_neg_eq_add, sub_add_eq_add_sub] at h₂
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

/-- **Near a slot the maps are translations to the strand.** -/
theorem turn_near : ∀ (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) {o : ℂ},
    ‖o‖ ≤ 1 / 10 → turn w s (k.val + o) = Braid.strand w k s + o
  | [], k, s, o, _ => by rw [turn, Braid.strand_nil]
  | a :: w, k, s, o, ho => by
    rw [turn, letterTurn_near a k s ho]
    rcases le_or_gt s 1 with hs | hs
    · rw [turn_of_nonpos w (by linarith), Braid.strand_cons_of_le a w k hs]
    · rw [Braid.strand_cons_of_one_le a w k hs.le, Braid.halfTurn_of_one_le a k hs.le,
        turn_near w _ _ ho]

theorem turn_natCast (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    turn w s k.val = Braid.strand w k s := by
  simpa using turn_near w k s (o := 0) (by norm_num)

theorem turn_length_near (w : List (Fin (n - 1) × Bool)) (k : Fin n) {o : ℂ}
    (ho : ‖o‖ ≤ 1 / 10) :
    turn w w.length (k.val + o) = (Braid.strandPerm w k).val + o := by
  rw [turn_near w k _ ho, Braid.strand_length]

/-! ### The support -/

/-- The box outside which the maps are the identity. -/
def box (n : ℕ) : Set ℂ :=
  {p | -1 < p.re ∧ p.re < n - 1 / 2 ∧ |p.im| < 1}

theorem normSq_ge_of_notMem_box {c p : ℂ} {r : ℝ} (hp : p ∉ box n) (hr : 0 ≤ r)
    (h₁ : -1 + r ≤ c.re) (h₂ : c.re ≤ n - 1 / 2 - r) (h₃ : c.im = 0) (h₄ : r ≤ 1) :
    r ^ 2 ≤ normSq (p - c) := by
  rw [Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ hr ?_ 2
  have hre := Complex.abs_re_le_norm (p - c)
  have him := Complex.abs_im_le_norm (p - c)
  simp only [Complex.sub_re, Complex.sub_im, h₃, sub_zero] at hre him
  simp only [box, Set.mem_ofPred_eq, not_and_or, not_lt] at hp
  rcases hp with h | h | h
  · linarith [neg_le_abs (p.re - c.re)]
  · linarith [le_abs_self (p.re - c.re)]
  · linarith

theorem letterTurn_of_notMem_box (a : Fin (n - 1) × Bool) (s : ℝ) {p : ℂ} (hp : p ∉ box n) :
    letterTurn a s p = p := by
  have ha : (a.1.val : ℝ) + 2 ≤ n := by
    have := a.1.isLt
    exact_mod_cast (show a.1.val + 2 ≤ n by omega)
  have h₀ : (0 : ℝ) ≤ a.1.val := by positivity
  simp only [letterTurn]
  rw [rot_of_ge (c := ((a.1.val + 1 : ℕ) : ℂ)) _ (by norm_num)
      (normSq_ge_of_notMem_box hp (by norm_num) (by simp; linarith) (by simp; linarith)
        (by simp) (by norm_num)),
    rot_of_ge (c := (a.1.val : ℂ)) _ (by norm_num)
      (normSq_ge_of_notMem_box hp (by norm_num) (by simp; linarith) (by simp; linarith)
        (by simp) (by norm_num)),
    rot_of_ge _ (by norm_num) (normSq_ge_of_notMem_box hp (by norm_num)
      (by simp [centre]; linarith) (by simp [centre]; linarith) (by simp [centre]) (by norm_num))]

theorem turn_of_notMem_box : ∀ (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ},
    p ∉ box n → turn w s p = p
  | [], _, _, _ => rfl
  | a :: w, s, p, hp => by rw [turn, letterTurn_of_notMem_box a s hp, turn_of_notMem_box w _ hp]

theorem turn_mem_box_iff (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    turn w s p ∈ box n ↔ p ∈ box n := by
  constructor
  · intro h
    by_contra hp
    exact hp (turn_of_notMem_box w s hp ▸ h)
  · intro h
    by_contra hp
    have e := turn_injective w s (turn_of_notMem_box w s hp)
    rw [e] at hp
    exact hp h

theorem seam_of_notMem_box (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ} (hp : p ∉ box n) :
    seam w s p = p := by
  have h : turnInv w w.length p = p := by
    conv_lhs => rw [← turn_of_notMem_box w w.length hp]
    exact turnInv_turn w _ p
  rw [seam, h, turn_of_notMem_box w _ hp, turn_of_notMem_box w _ hp]

theorem turn_neg_I (w : List (Fin (n - 1) × Bool)) (s : ℝ) : turn w s (-I) = -I :=
  turn_of_notMem_box w s fun h => by simpa [box] using h.2.2

/-! ### Orientation -/

theorem det_pos_of_inverse {F : ℝ → ℂ → ℂ} {G : ℝ → ℂ → ℂ}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℂ => F x.1 x.2)
    (hG : ∀ u, ContDiff ℝ ∞ (G u)) (hGF : ∀ u p, G u (F u p) = p) {u₀ : ℝ}
    (h₀ : ∀ p, 0 < (fderiv ℝ (F u₀) p).det) (u : ℝ) (p : ℂ) :
    0 < (fderiv ℝ (F u) p).det := by
  have hFu : ∀ v, ContDiff ℝ ∞ (F v) := fun v => hF.comp (contDiff_const.prodMk contDiff_id)
  have hne : ∀ v, (fderiv ℝ (F v) p).det ≠ 0 := fun v h => by
    have h₁ : (fderiv ℝ (G v) (F v p)).comp (fderiv ℝ (F v) p) =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp p ((hG v).differentiable (by simp) _) ((hFu v).differentiable (by simp) _),
        show G v ∘ F v = id from funext (hGF v), fderiv_id]
    have h₂ := congrArg ContinuousLinearMap.det h₁
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at h₂
    rw [show LinearMap.det (fderiv ℝ (F v) p : ℂ →ₗ[ℝ] ℂ) = 0 from h, mul_zero] at h₂
    exact one_ne_zero h₂.symm
  have hc : Continuous fun v => (fderiv ℝ (F v) p).det :=
    ContinuousLinearMap.continuous_det.comp
      (ContDiff.fderiv (f := F) (m := 1) (n := 0) (hF.of_le (WithTop.coe_le_coe.2 le_top))
        (contDiff_const (c := p)) (by norm_num)).continuous
  by_contra h
  obtain ⟨v, hv⟩ := intermediate_value_univ u u₀ hc ⟨not_lt.1 h, (h₀ p).le⟩
  exact hne v hv

/-- **The maps preserve orientation.** -/
theorem det_fderiv_turn_pos (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    0 < (fderiv ℝ (turn w s) p).det := by
  refine det_pos_of_inverse (G := turnInv w) (u₀ := 0) (contDiff_turn w contDiff_fst contDiff_snd)
    (fun u => contDiff_turnInv w contDiff_const contDiff_id) (turnInv_turn w) (fun q => ?_) s p
  rw [show turn w 0 = id from funext (turn_zero w), fderiv_id]
  simp [ContinuousLinearMap.det]

theorem seam_injective (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    Function.Injective (seam w s) :=
  (turn_injective w _).comp ((turn_injective w _).comp
    (Function.LeftInverse.injective (turn_turnInv w _)))

/-- The maps near the start of a turn preserve orientation. -/
theorem det_fderiv_seam_pos (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    0 < (fderiv ℝ (seam w s) p).det := by
  refine det_pos_of_inverse
    (G := fun u q => turn w w.length (turnInv w (u + w.length) (turnInv w u q))) (u₀ := 0)
    (contDiff_seam w contDiff_fst contDiff_snd)
    (fun u => contDiff_turn w contDiff_const (contDiff_turnInv w contDiff_const
      (contDiff_turnInv w contDiff_const contDiff_id))) (fun u q => ?_) (fun q => ?_) s p
  · simp only [seam, turnInv_turn, turn_turnInv]
  · rw [show seam w 0 = id from funext fun x => (seam_of_nonneg w le_rfl x).trans (turn_zero w x),
      fderiv_id]
    simp [ContinuousLinearMap.det]

end DefectTQFT.SurgeryHQFT.OpenBook
