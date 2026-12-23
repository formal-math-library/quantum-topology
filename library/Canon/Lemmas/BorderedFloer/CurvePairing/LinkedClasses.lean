/-
The classes of translations with crossing axes as the linked squares and runs of two words.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Crossing
import Mathlib.GroupTheory.DoubleCoset

/-!
# Linked classes

The translations of the axis of the second word are taken up to the two periods.  The classes whose
translated axis crosses the first one correspond to the pairs of arcs with alternating ends and to
the runs whose two ends carry a class both or neither: to a class belongs the square, or the run of
squares, through which the two lines pass together.

## Main definitions

* `BorderedFloer.CurvePairing.periodClass`: the double coset of a translation.

## Main statements

* `BorderedFloer.CurvePairing.card_linkedClasses`: the classes of crossing axes are as many as
  the crossing pairs and linked runs.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus

variable {k k' : ℕ} (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4)

/-- The translations up to the periods of the two words. -/
abbrev PeriodQuotient : Type :=
  DoubleCoset.Quotient (Subgroup.zpowers (periodWord w) : Set (FreeGroup (Fin 2)))
    (Subgroup.zpowers (periodWord w') : Set (FreeGroup (Fin 2)))

/-- The class of a translation. -/
def periodClass (g : FreeGroup (Fin 2)) : PeriodQuotient w w' :=
  DoubleCoset.mk _ _ g

variable {w w'}

/-- A class is that of all its shifts by periods. -/
theorem periodClass_label_add_period (n m a c : ℤ) :
    periodClass w w' (label w w' (n + a * (k + 1)) (m + c * (k' + 1))) =
      periodClass w w' (label w w' n m) := by
  refine ((DoubleCoset.eq _ _ _ _).2 ?_).symm
  exact ⟨_, ⟨a, rfl⟩, _, ⟨-c, rfl⟩, label_add_period n m a c⟩

/-- An integer is its letter and some periods. -/
theorem eq_stepIdx_add (k : ℕ) (n : ℤ) :
    n = ((stepIdx k n : ℕ) : ℤ) + n / (k + 1) * (k + 1) := by
  have h₁ := Int.emod_nonneg n (show ((k : ℤ) + 1) ≠ 0 by omega)
  rw [stepIdx, Int.toNat_of_nonneg h₁, mul_comm]
  exact (Int.emod_add_mul_ediv n (k + 1)).symm

/-- The class of a square only depends on the letters. -/
theorem periodClass_stepIdx (n m o o' : ℤ) :
    periodClass w w' (label w w' ((stepIdx k n : ℕ) + o) ((stepIdx k' m : ℕ) + o')) =
      periodClass w w' (label w w' (n + o) (m + o')) := by
  conv_rhs => rw [eq_stepIdx_add k n, eq_stepIdx_add k' m, add_right_comm,
    add_right_comm _ (m / (k' + 1) * (k' + 1)), periodClass_label_add_period]

/-- Labels in one class are equal after a shift by periods. -/
theorem exists_label_eq_of_periodClass {n m n' m' : ℤ}
    (h : periodClass w w' (label w w' n m) = periodClass w w' (label w w' n' m')) :
    ∃ a c : ℤ, label w w' (n + a * (k + 1)) (m + c * (k' + 1)) = label w w' n' m' := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, e⟩ := (DoubleCoset.eq _ _ _ _).1 h
  exact ⟨a, -c, by rw [label_add_period, neg_neg, e]⟩

/-- A shift by periods keeps the letter. -/
theorem stepIdx_add_mul_period (n a : ℤ) : stepIdx k (n + a * (k + 1)) = stepIdx k n :=
  Fin.ext (congrArg Int.toNat (Int.add_mul_emod_self_right n a (k + 1)))

/-- Joined letters stay joined under periods. -/
theorem joined_add_period (n m a c : ℤ) (b : Bool) :
    Joined w w' (n + a * (k + 1)) (m + c * (k' + 1)) b ↔ Joined w w' n m b := by
  simp only [joined_iff, stepIdx_add_mul_period]

/-- Two starts of runs with one label behind them are one. -/
theorem eq_of_label_eq_of_start (hw : IsReducedWord w) (hw' : IsReducedWord w') {n m n' m' : ℤ}
    {b b' : Bool} (h : Joined w w' n m b) (h' : Joined w w' n' m' b')
    (h₀ : ¬ Joined w w' (n - 1) (m - direction b) b)
    (h₀' : ¬ Joined w w' (n' - 1) (m' - direction b') b')
    (e : label w w' n (m + offset (!b)) = label w w' n' (m' + offset (!b'))) :
    n = n' ∧ m = m' ∧ b = b' := by
  wlog hle : n ≤ n' generalizing n m b n' m' b'
  · obtain ⟨h1, h2, h3⟩ := this h' h h₀' h₀ e.symm (le_of_not_ge hle)
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  obtain ⟨d, rfl⟩ := Int.le.dest hle
  obtain ⟨b₀, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' n _ _ d e.symm
  rcases d with - | d
  · simp only [Nat.cast_zero, add_zero, zero_mul] at e₂ h' ⊢
    obtain ⟨hb, hm⟩ := joined_unique hw' h h' (e₁.trans e₂.symm)
    exact ⟨trivial, hm.symm, hb.symm⟩
  · have hlast := hrun d (Nat.lt_succ_self d)
    rw [Nat.cast_succ, ← add_assoc] at h' h₀'
    obtain ⟨hb, hm⟩ := joined_pred_of_meet hw hlast h' (by
      rw [e₂]; push_cast
      cases b₀ <;> simp [offset, direction] <;> ring)
    subst hb hm
    exact absurd (by simpa using hlast) h₀'

/-- The square has no joined letters leaving it. -/
def IsLonely (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4) (n m : ℤ) : Prop :=
  (∀ m₁ b, m₁ + offset (!b) = m → ¬ Joined w w' n m₁ b) ∧
    ∀ m₁ b, m₁ + offset b = m → ¬ Joined w w' (n - 1) m₁ b

/-- A lonely square is the only one with its label. -/
theorem eq_of_label_eq_of_isLonely (hw : IsReducedWord w) (hw' : IsReducedWord w') {n m n' m' : ℤ}
    (hl : IsLonely w w' n m) (e : label w w' n m = label w w' n' m') : n = n' ∧ m = m' := by
  rcases le_total n n' with hle | hle <;> obtain ⟨d, hd⟩ := Int.le.dest hle <;> subst hd
  · obtain ⟨b₀, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' n _ _ d e.symm
    rcases d with - | d
    · exact ⟨by simp, by rw [e₁, e₂]; simp⟩
    · exact absurd (by simpa using hrun 0 (Nat.succ_pos d)) (hl.1 m₀ b₀ e₁.symm)
  · obtain ⟨b₀, m₀, e₁, e₂, hrun⟩ := exists_run_of_label_eq hw hw' n' _ _ d e
    rcases d with - | d
    · exact ⟨by simp, by rw [e₁, e₂]; simp⟩
    · refine absurd ?_ (hl.2 (m₀ + d * direction b₀) b₀ ?_)
      · simpa [← add_assoc] using hrun d (Nat.lt_succ_self d)
      · rw [e₂]
        cases b₀ <;> simp [offset, direction] <;> ring

variable {r r' : ℕ} (hw : IsReducedWord w) (hw' : IsReducedWord w')
  (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))

/-- The next point of a run. -/
theorem iterate_shift_stepIdx (n m : ℤ) (b : Bool) (T : ℕ) :
    ((wordSystem w hw Φ).shift (wordSystem w' hw' Φ'))^[T] (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n + T), stepIdx k' (m + T * direction b), b) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, shift_wordSystem, Nat.cast_succ, ← add_assoc,
      stepIdx_add_one]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    cases b
    · simp only [direction, Bool.false_eq_true, if_false]
      rw [← stepIdx_sub_one]
      congr 1; ring
    · simp only [direction, if_true]
      rw [← stepIdx_add_one]
      congr 1; ring

/-- The point before in a run. -/
theorem shift_symm_stepIdx (n m : ℤ) (b : Bool) :
    ((wordSystem w hw Φ).shift (wordSystem w' hw' Φ')).symm (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n - 1), stepIdx k' (m - direction b), b) := by
  rw [Equiv.symm_apply_eq]
  have h := iterate_shift_stepIdx hw hw' Φ Φ' (n - 1) (m - direction b) b 1
  simpa using h.symm

/-- The points further back in a run. -/
theorem iterate_shift_symm_stepIdx (n m : ℤ) (b : Bool) (T : ℕ) :
    ((wordSystem w hw Φ).shift (wordSystem w' hw' Φ')).symm^[T] (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n - T), stepIdx k' (m - T * direction b), b) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih, shift_symm_stepIdx, Nat.cast_succ, sub_sub, sub_sub,
      add_mul, one_mul]

/-- A crossing pair is a lonely square. -/
theorem isLonely_of_crossingPair {n m : ℤ}
    (h : ∀ σ, ¬ (wordSystem w hw Φ).IsEqualAt (wordSystem w' hw' Φ')
      (stepIdx k n, stepIdx k' m) σ) :
    IsLonely w w' (n + 1) (m + 1) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  have hends : ∀ z z', z ∈ [(stepIdx k n, true), (stepIdx k (n + 1), false)] →
      z' ∈ [(stepIdx k' m, true), (stepIdx k' (m + 1), false)] → B.side z ≠ B'.side z' := by
    intro z z' hz hz' e
    have hP : B.pairAt B' z z' = (stepIdx k n, stepIdx k' m) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        simp [ArcSystem.pairAt, B, B', wordSystem, letterEnd, stepIdx_add_one]
    exact h _ (hP ▸ (B.isEqualAt_pairAt B' z z').2 e)
  refine ⟨fun m₁ b e hj => ?_, fun m₁ b e hj => ?_⟩
  · have hm := (B.matched_iff_behind B' _).1 ((joined_iff_matched hw hw' Φ Φ' _ _ b).1 hj)
    cases b <;> simp [offset] at e <;> subst e
    · exact hends (stepIdx k (n + 1), false) (stepIdx k' m₁, true) (by simp) (by simp) hm
    · exact hends (stepIdx k (n + 1), false) (stepIdx k' (m + 1), false) (by simp) (by simp) hm
  · rw [add_sub_cancel_right] at hj
    have hm : B.side (stepIdx k n, true) = B'.side (stepIdx k' m₁, b) :=
      (joined_iff_matched hw hw' Φ Φ' _ _ b).1 hj
    cases b <;> simp [offset] at e <;> subst e
    · exact hends _ (stepIdx k' (m + 1), false) (by simp) (by simp) hm
    · exact hends _ (stepIdx k' m₁, true) (by simp) (by simp) hm

/-- A square with a side shared by both lines has joined letters with its label behind them. -/
theorem exists_joined_of_isEqualAt {n m : ℤ} {σ : Slot}
    (h : (wordSystem w hw Φ).IsEqualAt (wordSystem w' hw' Φ') (stepIdx k n, stepIdx k' m) σ) :
    ∃ n₀ m₀ b, Joined w w' n₀ m₀ b ∧
      label w w' n₀ (m₀ + offset (!b)) = label w w' (n + 1) (m + 1) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  have hz : ∀ {k : ℕ} (u : Fin (k + 1) → ZMod 4) (n : ℤ) (x : Bool),
      letterEnd u (stepIdx k n, x) = (stepIdx k n, true) ∨
        letterEnd u (stepIdx k n, x) = (stepIdx k (n + 1), false) := fun u n x => by
    by_cases hx : x = isRising u (stepIdx _ n) <;> simp [letterEnd, hx, stepIdx_add_one]
  have hside : B.side (letterEnd w (stepIdx k n, σ.1)) =
      B'.side (letterEnd w' (stepIdx k' m, σ.2)) := h
  rcases hz w n σ.1 with e | e <;> rcases hz w' m σ.2 with e' | e' <;> rw [e, e'] at hside
  · have hj := (joined_iff_matched hw hw' Φ Φ' n m true).2 hside
    exact ⟨n, m, true, hj, by rw [← hj]; simp [offset]⟩
  · have hj := (joined_iff_matched hw hw' Φ Φ' n (m + 1) false).2 hside
    exact ⟨n, m + 1, false, hj, by rw [← hj]; simp [offset]⟩
  · have hj := (joined_iff_matched hw hw' Φ Φ' (n + 1) m false).2
      ((B.matched_iff_behind B' _).2 hside)
    exact ⟨n + 1, m, false, hj, by simp [offset]⟩
  · have hj := (joined_iff_matched hw hw' Φ Φ' (n + 1) (m + 1) true).2
      ((B.matched_iff_behind B' _).2 hside)
    exact ⟨n + 1, m + 1, true, hj, by simp [offset]⟩

variable (A : Axis (periodWord w)) (A' : Axis (periodWord w'))

/-- Crossing only depends on the class. -/
theorem crosses_of_periodClass_eq {g g' : FreeGroup (Fin 2)}
    (h : periodClass w w' g = periodClass w w' g') (hg : Crosses A A' g) : Crosses A A' g' := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 h
  unfold Crosses at hg ⊢
  rw [boost_mul_apply, (A'.boost_zpow c).1, boost_mul_apply]
  conv_lhs => rw [← (A.boost_zpow a).1, form_boost]
  exact hg

/-- An axis fixed by a power of the first period does not cross. -/
theorem not_crosses_of_fixed {g : FreeGroup (Fin 2)} {q : ℕ} (hq : 0 < q) {c : ℤ}
    (h : periodWord w ^ (q : ℤ) * g = g * periodWord w' ^ c) : ¬ Crosses A A' g := by
  intro hg
  set x := boost g A'.e with hx
  have hfix : boost (periodWord w ^ (q : ℤ)) x = x := by
    rw [hx, ← boost_mul_apply, h, boost_mul_apply, (A'.boost_zpow c).1]
  have hinv : ∀ t : ℝ, form x (A.pt (t + q)) = form x (A.pt t) := fun t => by
    conv_lhs => rw [← hfix, ← Int.cast_natCast (R := ℝ) q, ← (A.boost_zpow q).2 t, form_boost]
  have h1 := hinv 0
  have h2 := hinv (-q)
  simp only [Axis.pt, form_add_right, form_smul_right, zero_add, neg_add_cancel, mul_neg,
    Real.cosh_neg, Real.sinh_neg, mul_zero, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul,
    add_zero] at h1 h2
  have hne : A.ℓ * q ≠ 0 := mul_ne_zero A.ℓ_ne (by exact_mod_cast hq.ne')
  have hc : Real.cosh (A.ℓ * q) ≠ 1 := by
    intro e
    have := Real.one_lt_cosh.2 hne
    linarith
  have hP : form x A.f = 0 :=
    (mul_eq_zero.1 (show form x A.f * (Real.cosh (A.ℓ * q) - 1) = 0 by linarith)).resolve_right
      (sub_ne_zero.2 hc)
  have hR : form x A.h = 0 := by
    rw [hP] at h1
    exact (mul_eq_zero.1 (show Real.sinh (A.ℓ * q) * form x A.h = 0 by linarith)).resolve_left
      (Real.sinh_ne_zero.2 hne)
  have e := A.form_eq x x
  rw [hP, hR, hx, form_boost, A'.form_ee] at e
  have hsq : form A.e (boost g A'.e) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hg
  rw [form_comm A.e] at hsq
  nlinarith

/-- Joined letters all along a closed run do not allow a crossing. -/
theorem not_crosses_of_forall_joined {n m : ℤ} {b : Bool}
    (h : ∀ T : ℕ, Joined w w' (n + T) (m + T * direction b) b) :
    ¬ Crosses A A' (label w w' n (m + offset (!b))) := by
  set T := (k + 1) * (k' + 1)
  have hrun := label_run n m b T fun t _ => h t
  rw [show (n + (T : ℤ)) = n + (k' + 1 : ℤ) * (k + 1) by simp [T]; ring,
    show m + (T : ℤ) * direction b + offset (!b) =
      m + offset (!b) + (k + 1 : ℤ) * direction b * (k' + 1) by simp [T]; ring,
    label_add_period] at hrun
  refine not_crosses_of_fixed A A' (Nat.succ_pos k') (c := (k + 1 : ℤ) * direction b) ?_
  push_cast
  conv_rhs => rw [← hrun, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- The classes of crossing axes are as many as the crossing pairs and linked runs. -/
theorem card_linkedClasses :
    Nat.card {q : PeriodQuotient w w' // ∃ g, periodClass w w' g = q ∧ Crosses A A' g} =
      Nat.card ((wordSystem w hw Φ).CrossingPair (wordSystem w' hw' Φ')) +
        Nat.card ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).LinkedStart := by
  classical
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  set R := B.runSystem B'
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim
    (fun P => ⟨periodClass w w' (label w w' ((P.1.1 : ℕ) + 1) ((P.1.2 : ℕ) + 1)), ?cp⟩)
    (fun x => ⟨periodClass w w'
      (label w w' (x.1.1 : ℕ) ((x.1.2.1 : ℕ) + offset (!x.1.2.2))), ?ls⟩)) ⟨?inj, ?surj⟩).symm
  case cp =>
    obtain ⟨⟨p, q⟩, hP, hne⟩ := P
    refine ⟨_, rfl, ?_⟩
    refine (crosses_iff_alternate A A' hw hw' Φ Φ' rfl ?_).2 ?_
    · simpa only [stepIdx_val] using hne
    · simpa only [stepIdx_val] using hP
  case ls =>
    obtain ⟨⟨i, j, b⟩, hm, hs, hlink⟩ := x
    refine ⟨_, rfl, ?_⟩
    have hc : ¬ R.IsCyclic (i, j, b) := R.not_isCyclic_of_start hs
    obtain ⟨h1, h2⟩ := R.ahead_spec hm hc
    have hit : ∀ T : ℕ, R.step^[T] (i, j, b) =
        (stepIdx k ((i : ℕ) + T), stepIdx k' ((j : ℕ) + T * direction b), b) := fun T => by
      have := iterate_shift_stepIdx hw hw' Φ Φ' (i : ℕ) (j : ℕ) b T
      rw [stepIdx_val, stepIdx_val] at this
      exact this
    refine (crosses_iff_linked A A' hw hw' Φ Φ' (T := R.ahead (i, j, b)) (fun t ht => ?_) ?_ ?_
      rfl).2 ?_
    · have := h1 t ht
      rw [hit] at this
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).2 this
    · intro e
      refine hs ?_
      show B.Matched B' ((B.shift B').symm (i, j, b))
      have := shift_symm_stepIdx hw hw' Φ Φ' (i : ℕ) (j : ℕ) b
      rw [stepIdx_val, stepIdx_val] at this
      rw [this]
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 e
    · intro e
      refine h2 ?_
      rw [hit, Nat.cast_succ, ← add_assoc, add_mul, one_mul, ← add_assoc]
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 e
    · rw [stepIdx_val, stepIdx_val, ← hit]
      exact hlink
  case inj =>
    have cp_lonely : ∀ (P : B.CrossingPair B'),
        IsLonely w w' ((P.1.1 : ℕ) + 1) ((P.1.2 : ℕ) + 1) := fun P => by
      refine isLonely_of_crossingPair hw hw' Φ Φ' ?_
      simpa only [stepIdx_val] using P.2.2
    have ls_start : ∀ (x : R.LinkedStart) (a c : ℤ),
        Joined w w' ((x.1.1 : ℕ) + a * (k + 1)) ((x.1.2.1 : ℕ) + c * (k' + 1)) x.1.2.2 ∧
          ¬ Joined w w' ((x.1.1 : ℕ) + a * (k + 1) - 1)
            ((x.1.2.1 : ℕ) + c * (k' + 1) - direction x.1.2.2) x.1.2.2 := by
      rintro ⟨⟨i, j, b⟩, hm, hs, -⟩ a c
      refine ⟨(joined_iff_matched hw hw' Φ Φ' _ _ b).2 ?_, fun e => hs ?_⟩
      · rw [stepIdx_add_mul_period, stepIdx_add_mul_period, stepIdx_val, stepIdx_val]
        exact hm
      · show B.Matched B' ((B.shift B').symm (i, j, b))
        have := shift_symm_stepIdx hw hw' Φ Φ' ((i : ℕ) + a * (k + 1)) ((j : ℕ) + c * (k' + 1)) b
        rw [stepIdx_add_mul_period, stepIdx_add_mul_period, stepIdx_val, stepIdx_val] at this
        rw [this]
        exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 e
    have cp_ls : ∀ (P : B.CrossingPair B') (x : R.LinkedStart),
        periodClass w w' (label w w' (x.1.1 : ℕ) ((x.1.2.1 : ℕ) + offset (!x.1.2.2))) ≠
          periodClass w w' (label w w' ((P.1.1 : ℕ) + 1) ((P.1.2 : ℕ) + 1)) := fun P x e => by
      obtain ⟨a, c, e'⟩ := exists_label_eq_of_periodClass e
      obtain ⟨hn, hm⟩ := eq_of_label_eq_of_isLonely hw hw' (cp_lonely P) e'.symm
      refine (cp_lonely P).1 ((x.1.2.1 : ℕ) + c * (k' + 1)) x.1.2.2 ?_ ?_
      · rw [hm]; ring
      · rw [hn]
        exact (ls_start x a c).1
    rintro (P | x) (Q | y) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
    · obtain ⟨a, c, e'⟩ := exists_label_eq_of_periodClass e.symm
      obtain ⟨hn, hm⟩ := eq_of_label_eq_of_isLonely hw hw' (cp_lonely P) e'.symm
      have h1 := congrArg (fun z => stepIdx k (z - 1)) hn
      have h2 := congrArg (fun z => stepIdx k' (z - 1)) hm
      simp only [stepIdx_sub_one, stepIdx_add_mul_period, stepIdx_add_one, stepIdx_val,
        add_sub_cancel_right] at h1 h2
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 h2))
    · exact absurd e.symm (cp_ls P y)
    · exact absurd e (cp_ls Q x)
    · obtain ⟨a, c, e'⟩ := exists_label_eq_of_periodClass e
      obtain ⟨hj, hj'⟩ := ls_start x a c
      obtain ⟨hk, hk'⟩ := ls_start y 0 0
      simp only [zero_mul, add_zero] at hk hk'
      rw [add_right_comm] at e'
      obtain ⟨hn, hm, hb⟩ := eq_of_label_eq_of_start hw hw' hj hk hj' hk' e'
      have h1 := congrArg (stepIdx k) hn
      have h2 := congrArg (stepIdx k') hm
      rw [stepIdx_add_mul_period, stepIdx_val, stepIdx_val] at h1 h2
      exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 (Prod.ext h2 hb)))
  case surj =>
    rintro ⟨q, g, rfl, hg⟩
    obtain ⟨n, m, rfl⟩ := exists_label_of_crosses A A' hw hw' hg
    obtain ⟨n, rfl⟩ : ∃ n₀, n₀ + 1 = n := ⟨n - 1, by ring⟩
    obtain ⟨m, rfl⟩ : ∃ m₀, m₀ + 1 = m := ⟨m - 1, by ring⟩
    by_cases hσ : ∃ σ, B.IsEqualAt B' (stepIdx k n, stepIdx k' m) σ
    swap
    · have hne : ∀ σ, ¬ B.IsEqualAt B' (stepIdx k n, stepIdx k' m) σ := not_exists.1 hσ
      exact ⟨.inl ⟨(stepIdx k n, stepIdx k' m),
        (crosses_iff_alternate A A' hw hw' Φ Φ' rfl hne).1 hg, hne⟩,
        Subtype.ext (periodClass_stepIdx n m 1 1)⟩
    obtain ⟨σ, hσ⟩ := hσ
    obtain ⟨n₀, m₀, b, hj, e⟩ := exists_joined_of_isEqualAt hw hw' Φ Φ' hσ
    rw [← e] at hg
    set x₀ : B.Point B' := (stepIdx k n₀, stepIdx k' m₀, b)
    have hx₀ : R.matched x₀ := (joined_iff_matched hw hw' Φ Φ' n₀ m₀ b).1 hj
    have hc : ¬ R.IsCyclic x₀ := fun hc => not_crosses_of_forall_joined A A'
      (fun T => (joined_iff_matched hw hw' Φ Φ' _ _ b).2 (by
        have := hc T
        rwa [show R.step^[T] x₀ = _ from iterate_shift_stepIdx hw hw' Φ Φ' n₀ m₀ b T] at this)) hg
    obtain ⟨h1, h2⟩ := R.back_spec hx₀ hc
    set K := R.back x₀
    have hit : ∀ T : ℕ, R.step.symm^[T] x₀ =
        (stepIdx k (n₀ - T), stepIdx k' (m₀ - T * direction b), b) :=
      iterate_shift_symm_stepIdx hw hw' Φ Φ' n₀ m₀ b
    have hrun : ∀ t ≤ K, Joined w w' (n₀ - K + t) (m₀ - K * direction b + t * direction b) b := by
      intro t ht
      have := h1 (K - t) (Nat.sub_le K t)
      rw [hit] at this
      have hj' := (joined_iff_matched hw hw' Φ Φ' _ _ b).2 this
      convert hj' using 2 <;> push_cast [Nat.cast_sub ht] <;> ring
    have hlab : label w w' (n₀ - K) (m₀ - K * direction b + offset (!b)) =
        label w w' n₀ (m₀ + offset (!b)) := by
      rw [← label_run _ _ b K fun t ht => hrun t ht.le]
      congr 1 <;> ring
    have hstart : ¬ Joined w w' (n₀ - K - 1) (m₀ - K * direction b - direction b) b := fun e' => by
      refine h2 ?_
      rw [hit]
      have e1 : n₀ - ((K + 1 : ℕ) : ℤ) = n₀ - K - 1 := by push_cast; ring
      have e2 : m₀ - ((K + 1 : ℕ) : ℤ) * direction b = m₀ - K * direction b - direction b := by
        push_cast; ring
      rw [e1, e2]
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 e'
    set s : B.Point B' := (stepIdx k (n₀ - K), stepIdx k' (m₀ - K * direction b), b) with hs_def
    have hsm : R.matched s := by
      have := h1 K le_rfl
      rwa [hit] at this
    have hss : ¬ R.matched (R.step.symm s) := fun e' => hstart (by
      rw [show R.step.symm s = _ from shift_symm_stepIdx hw hw' Φ Φ' _ _ b] at e'
      exact (joined_iff_matched hw hw' Φ Φ' _ _ b).2 e')
    obtain ⟨h3, h4⟩ := R.ahead_spec hsm (R.not_isCyclic_of_start hss)
    have hfw : ∀ T : ℕ, R.step^[T] s = (stepIdx k (n₀ - K + T),
        stepIdx k' (m₀ - K * direction b + T * direction b), b) :=
      iterate_shift_stepIdx hw hw' Φ Φ' _ _ b
    refine ⟨.inr ⟨s, hsm, hss, ?_⟩, Subtype.ext ?_⟩
    · have key := (crosses_iff_linked A A' hw hw' Φ Φ' (T := R.ahead s)
        (fun t ht => (joined_iff_matched hw hw' Φ Φ' _ _ b).2 (by
          have := h3 t ht
          rwa [hfw] at this)) hstart (fun e' => h4 (by
          rw [hfw, Nat.cast_succ, ← add_assoc, add_mul, one_mul, ← add_assoc]
          exact (joined_iff_matched hw hw' Φ Φ' _ _ b).1 e')) hlab).1 hg
      rw [← hfw] at key
      exact key
    · show periodClass w w' (label w w' ((s.1 : ℕ) : ℤ) (((s.2.1 : ℕ) : ℤ) + offset (!b))) =
        periodClass w w' (label w w' (n + 1) (m + 1))
      rw [← e, ← hlab]
      have h5 := periodClass_stepIdx (w := w) (w' := w') (n₀ - K) (m₀ - K * direction b) 0
        (offset (!b))
      rw [add_zero, add_zero] at h5
      exact h5

end BorderedFloer.CurvePairing
