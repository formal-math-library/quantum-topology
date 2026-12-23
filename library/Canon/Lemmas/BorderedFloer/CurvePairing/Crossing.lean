/-
When the axes of two words cross, read from their squares.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Meetings
import Canon.Lemmas.BorderedFloer.CurvePairing.Shortest
import Canon.Lemmas.BorderedFloer.CurvePairing.WordEnds

/-!
# Crossing axes of two words

The axes of two words, the second translated by the label of a common square, cross exactly when
the ends of the second lie on both sides of the first.  In a square where the four ends leave
through four sides this means that they alternate; along a run of joined letters it means that the
classes at the two ends of the run are both there or both absent.  Axes without a common square do
not cross.

## Main statements

* `BorderedFloer.CurvePairing.crosses_iff_alternate`: squares with four different sides.
* `BorderedFloer.CurvePairing.crosses_iff_linked`: runs.
* `BorderedFloer.CurvePairing.exists_label_of_crosses`: crossing axes have a common square.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}
  (A : Axis (periodWord w)) (A' : Axis (periodWord w'))

/-- The axis of the second word translated by `g` crosses the axis of the first. -/
def Crosses (g : FreeGroup (Fin 2)) : Prop :=
  |form A.e (boost g A'.e)| < 1

/-- The end of the axis behind, for `true`, or ahead. -/
def endVec (c : Bool) (n : ℤ) : Space :=
  if c then behind A n else ahead A n

/-- The end at an end of a letter lies beyond the side of that end. -/
theorem inCap_endVec (hw : IsReducedWord w) (n : ℤ) (c : Bool) :
    InCap (letterSide w (stepIdx k n, c)) (endVec A c (n + offset c)) := by
  cases c
  · simpa [endVec, offset, letterSide] using inCap_ahead A hw n
  · simpa [endVec, offset, letterSide] using inCap_behind A hw n

/-- The end behind lies beyond the side crossed last. -/
theorem inCap_behind' (hw : IsReducedWord w) (n : ℤ) :
    InCap (inSide (w (stepIdx k (n - 1)))) (behind A n) := by
  simpa using inCap_behind A hw (n - 1)

/-- Ideal points beyond three different sides are not on one line. -/
theorem orient_ne_zero {i j l : Fin 4} {x y z : Space} (hx : InCap i x) (hy : InCap j y)
    (hz : InCap l z) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : orient x y z ≠ 0 := by
  rcases lt_trichotomy (j - i) (l - i) with h | h | h
  · exact ((orient_pos_iff hx hy hz hij hjl hil).2 h).ne'
  · exact absurd (sub_left_injective h) hjl
  · intro h0
    have := (orient_pos_iff hx hz hy hil hjl.symm hij).2 h
    rw [orient_swap, h0, neg_zero] at this
    exact lt_irrefl _ this

/-- Crossing at a common square is read from the ends seen there. -/
theorem crosses_iff_orient {n m : ℤ} {g : FreeGroup (Fin 2)} (h : label w w' n m = g) :
    Crosses A A' g ↔ orient (behind A n) (ahead A n) (behind A' m) *
      orient (behind A n) (ahead A n) (ahead A' m) < 0 := by
  have hdir : (A'.conj g).dir = A'.dir := rfl
  have hend : ∀ θ, (A'.conj g).endVector θ = boost g (A'.endVector θ) := fun θ => by
    simp [Axis.endVector, Axis.conj, map_add, map_smul]
  refine (abs_form_lt_one_iff A (A'.conj g)).trans ?_
  rw [hdir, hend, hend]
  have key : ∀ x, orient (A.endVector (-A.dir)) (A.endVector A.dir) (boost g x) =
      orient (behind A n) (ahead A n) (boost (vertex w' m)⁻¹ x) := fun x => by
    rw [← orient_boost (vertex w n)⁻¹, ← h, label, ← boost_mul_apply, ← mul_assoc,
      inv_mul_cancel, one_mul]
    rfl
  rw [key, key]
  rfl

/-- An end of the second axis is to the same side from all squares with one label. -/
theorem orient_endVec_eq {p q p' q' : ℤ} (h : label w w' p q = label w w' p' q') (c : Bool) :
    orient (behind A p) (ahead A p) (endVec A' c q) =
      orient (behind A p') (ahead A p') (endVec A' c q') := by
  have e : ∀ (p q : ℤ) (x : Space),
      orient (behind A p) (ahead A p) (boost (vertex w' q)⁻¹ x) =
        orient (A.endVector (-A.dir)) (A.endVector A.dir) (boost (label w w' p q) x) :=
    fun p q x => by
      rw [← orient_boost (vertex w p)⁻¹ (A.endVector (-A.dir)), label, ← boost_mul_apply,
        ← mul_assoc, inv_mul_cancel, one_mul]
      rfl
  cases c
  · exact ((e p q _).trans (by rw [h])).trans (e p' q' _).symm
  · exact ((e p q _).trans (by rw [h])).trans (e p' q' _).symm

/-- The previous integer is the previous letter. -/
theorem stepIdx_sub_one (k : ℕ) (n : ℤ) : stepIdx k (n - 1) = stepIdx k n - 1 :=
  eq_sub_iff_add_eq.2 ((stepIdx_add_one (n - 1)).symm.trans (by rw [sub_add_cancel]))

/-- Every letter crosses a side. -/
theorem exists_sideLetter : ∀ a, ∃ t, sideLetter t = a := by
  decide

set_option synthInstance.maxSize 1000 in
/-- Alternation of four different sides, read from either end of each chord. -/
theorem alternate_iff : ∀ a e c d : Fin 4, a ≠ e → c ≠ d → a ≠ c → a ≠ d → e ≠ c → e ≠ d →
    ((e - a < c - a ↔ ¬ e - a < d - a) ↔ (c - a < e - a ↔ ¬ d - a < e - a)) ∧
    ((e - a < c - a ↔ ¬ e - a < d - a) ↔ (d - a < e - a ↔ ¬ c - a < e - a)) ∧
    ((e - a < c - a ↔ ¬ e - a < d - a) ↔ (c - e < a - e ↔ ¬ d - e < a - e)) ∧
    ((e - a < c - a ↔ ¬ e - a < d - a) ↔ (d - e < a - e ↔ ¬ c - e < a - e)) := by
  decide +kernel

/-- Signs of a negative product. -/
theorem mul_neg_iff_pos_iff {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    a * c < 0 ↔ (0 < a ↔ ¬ 0 < c) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hc.lt_or_gt with hc | hc
  · exact iff_of_false (by nlinarith) (by simp [ha.not_gt, hc.not_gt])
  · exact iff_of_true (by nlinarith) (by simp [ha.not_gt, hc])
  · exact iff_of_true (by nlinarith) (by simp [ha, hc.not_gt])
  · exact iff_of_false (by nlinarith) (by simp [ha, hc])

variable {r r' : ℕ} (hw : IsReducedWord w) (hw' : IsReducedWord w')
  (Φ : GL (Fin r) (ZMod 2)) (Φ' : GL (Fin r') (ZMod 2))

/-- In a square left through four different sides the axes cross when the ends alternate. -/
theorem crosses_iff_alternate {n m : ℤ} {g : FreeGroup (Fin 2)}
    (h : label w w' (n + 1) (m + 1) = g)
    (hne : ∀ σ, ¬ (wordSystem w hw Φ).IsEqualAt (wordSystem w' hw' Φ')
      (stepIdx k n, stepIdx k' m) σ) :
    Crosses A A' g ↔ HasClass ((wordSystem w hw Φ).pattern (wordSystem w' hw' Φ')
      (stepIdx k n, stepIdx k' m)) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  set a := inSide (w (stepIdx k n))
  set e := outSide (w (stepIdx k (n + 1)))
  set c := inSide (w' (stepIdx k' m))
  set d := outSide (w' (stepIdx k' (m + 1)))
  have hae : a ≠ e := inSide_ne_outSide hw n
  have hcd : c ≠ d := inSide_ne_outSide hw' m
  have hfour : a ≠ c ∧ a ≠ d ∧ e ≠ c ∧ e ≠ d := by
    have h1 := hne (!isRising w (stepIdx k n), !isRising w' (stepIdx k' m))
    have h2 := hne (!isRising w (stepIdx k n), isRising w' (stepIdx k' m))
    have h3 := hne (isRising w (stepIdx k n), !isRising w' (stepIdx k' m))
    have h4 := hne (isRising w (stepIdx k n), isRising w' (stepIdx k' m))
    simp only [ArcSystem.IsEqualAt, wordSystem, letterEnd, Equiv.coe_fn_mk,
      letterSide, Bool.not_eq_self, if_false, if_true, Bool.false_eq_true, ← stepIdx_add_one]
      at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hac, had, hec, hed⟩ := hfour
  rw [crosses_iff_orient A A' h, mul_neg_iff_pos_iff
    (orient_ne_zero (inCap_behind A hw n) (inCap_ahead A hw (n + 1)) (inCap_behind A' hw' m)
      hae hec hac)
    (orient_ne_zero (inCap_behind A hw n) (inCap_ahead A hw (n + 1)) (inCap_ahead A' hw' (m + 1))
      hae hed had),
    orient_pos_iff (inCap_behind A hw n) (inCap_ahead A hw (n + 1)) (inCap_behind A' hw' m)
      hae hec hac,
    orient_pos_iff (inCap_behind A hw n) (inCap_ahead A hw (n + 1))
      (inCap_ahead A' hw' (m + 1)) hae hed had,
    B.hasClass_iff_alternate B' hne]
  obtain ⟨k1, k2, k3, k4⟩ := alternate_iff a e c d hae hcd hac had hec hed
  cases hr : isRising w (stepIdx k n) <;> cases hr' : isRising w' (stepIdx k' m) <;>
    simp only [B, B', wordSystem, letterEnd, letterSide, hr, hr', Equiv.coe_fn_mk, if_false,
      if_true, Bool.false_eq_true, Bool.true_eq_false, ← stepIdx_add_one]
  · exact k4
  · exact k3
  · exact k2
  · exact k1

/-- At the start of a run the free end of the second axis is to the side given by the class. -/
theorem orient_start {n m : ℤ} {b : Bool} (h : Joined w w' n m b)
    (h' : ¬ Joined w w' (n - 1) (m - direction b) b) :
    orient (behind A n) (ahead A n) (endVec A' b (m + offset (!b))) ≠ 0 ∧
    (0 < orient (behind A n) (ahead A n) (endVec A' b (m + offset (!b))) ↔
      ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroStart
        (stepIdx k n, stepIdx k' m, b)) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  have hm : B.Matched B' (stepIdx k n, stepIdx k' m, b) :=
    (joined_iff_matched hw hw' Φ Φ' n m b).1 h
  have hpred : (B.shift B').symm (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n - 1), stepIdx k' (m - direction b), b) := by
    rw [Equiv.symm_apply_eq, shift_wordSystem, ← stepIdx_add_one, sub_add_cancel]
    cases b
    · have := stepIdx_add_one (k := k') m
      simp only [direction, Bool.false_eq_true, if_false, sub_neg_eq_add, this,
        add_sub_cancel_right]
    · have := stepIdx_add_one (k := k') (m - 1)
      simp only [direction, if_true, ← this, sub_add_cancel]
  have hm' : ¬ B.Matched B' ((B.shift B').symm (stepIdx k n, stepIdx k' m, b)) := by
    rw [hpred]; exact fun e => h' ((joined_iff_matched hw hw' Φ Φ' _ _ b).2 e)
  have hu : B.across (stepIdx k n, false) = (stepIdx k (n - 1), true) := by
    rw [across_wordSystem_false, stepIdx_sub_one]
  have hv : B'.across (stepIdx k' m, !b) = (stepIdx k' (m - direction b), b) := by
    cases b
    · rw [Bool.not_false, across_wordSystem_true, ← stepIdx_add_one]
      simp [direction]
    · rw [Bool.not_true, across_wordSystem_false, ← stepIdx_sub_one]
      simp [direction]
  have hiff := B.zeroStart_runSystem_iff B' hm hm'
  rw [hu, hv] at hiff
  have hbehind : InCap (letterSide w (stepIdx k (n - 1), true)) (behind A n) :=
    inCap_behind' A hw n
  have hahead : InCap (letterSide w (stepIdx k n, false)) (ahead A n) := inCap_ahead A hw n
  have hfree : InCap (letterSide w' (stepIdx k' (m - direction b), b))
      (endVec A' b (m + offset (!b))) := by
    convert inCap_endVec A' hw' (m - direction b) b using 2
    cases b <;> simp [offset, direction]
  have hus : letterSide w (stepIdx k (n - 1), true) ≠ letterSide w (stepIdx k n, false) := by
    have := inSide_ne_outSide hw (n - 1)
    rwa [sub_add_cancel] at this
  have hsv : letterSide w (stepIdx k n, false) ≠
      letterSide w' (stepIdx k' (m - direction b), b) := by
    rw [show letterSide w (stepIdx k n, false) = letterSide w' (stepIdx k' m, !b) from
      (B.matched_iff_behind B' _).1 hm]
    cases b
    · have := inSide_ne_outSide hw' m
      simpa [letterSide, direction] using this
    · have := inSide_ne_outSide hw' (m - 1)
      simpa [letterSide, direction] using this.symm
  have huv : letterSide w (stepIdx k (n - 1), true) ≠
      letterSide w' (stepIdx k' (m - direction b), b) := fun e => hm' (by rw [hpred]; exact e)
  refine ⟨orient_ne_zero hbehind hahead hfree hus hsv huv, ?_⟩
  rw [hiff, orient_pos_iff hbehind hahead hfree hus hsv huv]
  have key : ∀ u s v : Fin 4, u ≠ s → s ≠ v → u ≠ v → (s - u < v - u ↔ v - s < u - s) := by decide
  exact key _ _ _ hus hsv huv

/-- At the end of a run the free end of the second axis is to the side given by the class. -/
theorem orient_end {n m : ℤ} {b : Bool} (h : Joined w w' n m b)
    (h' : ¬ Joined w w' (n + 1) (m + direction b) b) :
    orient (behind A (n + 1)) (ahead A (n + 1)) (endVec A' (!b) (m + offset b)) ≠ 0 ∧
    (0 < orient (behind A (n + 1)) (ahead A (n + 1)) (endVec A' (!b) (m + offset b)) ↔
      ¬ ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroEnd
        (stepIdx k n, stepIdx k' m, b)) := by
  set B := wordSystem w hw Φ
  set B' := wordSystem w' hw' Φ'
  have hm : B.Matched B' (stepIdx k n, stepIdx k' m, b) :=
    (joined_iff_matched hw hw' Φ Φ' n m b).1 h
  have hnext : stepIdx k' (m + direction b) = if b then stepIdx k' m + 1 else stepIdx k' m - 1 := by
    cases b
    · simp only [direction, Bool.false_eq_true, if_false]
      rw [eq_sub_iff_add_eq, ← stepIdx_add_one]
      simp
    · simp [direction, stepIdx_add_one]
  have hsucc : B.shift B' (stepIdx k n, stepIdx k' m, b) =
      (stepIdx k (n + 1), stepIdx k' (m + direction b), b) := by
    rw [shift_wordSystem, hnext, stepIdx_add_one]
  have hm' : ¬ B.Matched B' (B.shift B' (stepIdx k n, stepIdx k' m, b)) := by
    rw [hsucc]; exact fun e => h' ((joined_iff_matched hw hw' Φ Φ' _ _ b).2 e)
  have hu : B.across (stepIdx k n, true) = (stepIdx k (n + 1), false) := by
    rw [across_wordSystem_true, stepIdx_add_one]
  have hv : B'.across (stepIdx k' m, b) = (stepIdx k' (m + direction b), !b) := by
    rw [hnext]
    cases b
    · rw [across_wordSystem_false]; rfl
    · rw [across_wordSystem_true]; rfl
  have hiff := B.zeroEnd_runSystem_iff B' hm hm'
  rw [hu, hv] at hiff
  have hbehind : InCap (letterSide w (stepIdx k n, true)) (behind A (n + 1)) :=
    inCap_behind A hw n
  have hahead : InCap (letterSide w (stepIdx k (n + 1), false)) (ahead A (n + 1)) :=
    inCap_ahead A hw (n + 1)
  have hfree : InCap (letterSide w' (stepIdx k' (m + direction b), !b))
      (endVec A' (!b) (m + offset b)) := by
    convert inCap_endVec A' hw' (m + direction b) (!b) using 2
    cases b <;> simp [offset, direction]
  have hsu : letterSide w (stepIdx k n, true) ≠ letterSide w (stepIdx k (n + 1), false) :=
    inSide_ne_outSide hw n
  have hsv : letterSide w (stepIdx k n, true) ≠
      letterSide w' (stepIdx k' (m + direction b), !b) := by
    rw [show letterSide w (stepIdx k n, true) = letterSide w' (stepIdx k' m, b) from hm]
    cases b
    · have := inSide_ne_outSide hw' (m - 1)
      rw [sub_add_cancel] at this
      simpa [letterSide, direction, sub_eq_add_neg] using this.symm
    · simpa [letterSide, direction] using inSide_ne_outSide hw' m
  have huv : letterSide w (stepIdx k (n + 1), false) ≠
      letterSide w' (stepIdx k' (m + direction b), !b) := fun e => hm' (by
    rw [hsucc]; exact (B.matched_iff_behind B' _).2 e)
  refine ⟨orient_ne_zero hbehind hahead hfree hsu huv hsv, ?_⟩
  rw [hiff, orient_pos_iff hbehind hahead hfree hsu huv hsv]
  have key : ∀ s u v : Fin 4, s ≠ u → u ≠ v → s ≠ v → (u - s < v - s ↔ ¬ v - s < u - s) := by decide
  exact key _ _ _ hsu huv hsv

/-- Along a run the axes cross when the classes at its ends are both there or both absent. -/
theorem crosses_iff_linked {n m : ℤ} {b : Bool} {T : ℕ}
    (h : ∀ t ≤ T, Joined w w' (n + t) (m + t * direction b) b)
    (h₀ : ¬ Joined w w' (n - 1) (m - direction b) b)
    (h₁ : ¬ Joined w w' (n + T + 1) (m + T * direction b + direction b) b)
    {g : FreeGroup (Fin 2)} (hg : label w w' n (m + offset (!b)) = g) :
    Crosses A A' g ↔
      (((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroStart
          (stepIdx k n, stepIdx k' m, b) ↔
        ((wordSystem w hw Φ).runSystem (wordSystem w' hw' Φ')).zeroEnd
          (stepIdx k (n + T), stepIdx k' (m + T * direction b), b)) := by
  obtain ⟨ha, ha'⟩ := orient_start A A' hw hw' Φ Φ' (by simpa using h 0 (Nat.zero_le T)) h₀
  obtain ⟨hc, hc'⟩ := orient_end A A' hw hw' Φ Φ' (h T le_rfl) h₁
  have hlast : label w w' (n + T + 1) (m + T * direction b + offset b) = g := by
    rw [← hg, h T le_rfl, label_run n m b T fun t ht => h t ht.le]
  -- the free end at the last square, seen from the first one
  have move := orient_endVec_eq A A' (hlast.trans hg.symm) (!b)
  rw [move] at hc hc'
  rw [crosses_iff_orient A A' hg]
  cases b <;> simp only [endVec, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at ha ha' hc hc' ⊢
  · rw [mul_neg_iff_pos_iff hc ha, ha', hc']
    exact not_iff_not.trans Iff.comm
  · rw [mul_neg_iff_pos_iff ha hc, ha', hc', not_not]

include hw hw' in
/-- Crossing axes pass through one square. -/
theorem exists_label_of_crosses {g : FreeGroup (Fin 2)} (hg : Crosses A A' g) :
    ∃ n m, label w w' n m = g := by
  rcases label_or_exists_shortest (w := w) (w' := w') g with h | h
  · exact h
  · exfalso
    obtain ⟨n, m, s, L, hred, hH, hfirst, hlast⟩ := h
    -- so both ends of the second axis are beyond the first side of the word between the squares
    have push : ∀ (K : List (Fin 2 × Bool)) (t : Fin 4) (s₀ : Fin 4) (x : Space),
        FreeGroup.IsReduced (sideLetter t :: K) → InCap s₀ x →
        (∀ l, (sideLetter t :: K).getLast? = some l → l ≠ sideLetter (s₀ + 2)) →
        InCap t (boost (FreeGroup.mk (sideLetter t :: K)) x) := by
      intro K
      induction K with
      | nil =>
        intro t s₀ x _ hx hl
        rw [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
        refine (hx.letterBoost fun e => hl _ rfl ?_).1
        rw [← e]
        have key : ∀ t : Fin 4, t = t + 2 + 2 := by decide
        exact congrArg sideLetter (key t)
      | cons a K ih =>
        intro t s₀ x hr hx hl
        obtain ⟨t', rfl⟩ := exists_sideLetter a
        obtain ⟨hne, hr'⟩ := FreeGroup.isReduced_cons_cons.1 hr
        have h1 := ih t' s₀ x hr' hx fun l hl' => hl l (by rw [List.getLast?_cons_cons]; exact hl')
        rw [boost_mk_cons]
        refine (h1.letterBoost ?_).1
        have key : ∀ t t' : Fin 4, ((sideLetter t).1 = (sideLetter t').1 →
            (sideLetter t).2 = (sideLetter t').2) → t + 2 ≠ t' := by decide
        exact key _ _ hne
    obtain ⟨t, rfl⟩ := exists_sideLetter s
    have hcap : ∀ (s₀ : Fin 4) (x : Space), InCap s₀ (boost (vertex w' m)⁻¹ x) →
        (∀ l, (sideLetter t :: L).getLast? = some l → l ≠ sideLetter (s₀ + 2)) →
        InCap t (boost (vertex w n)⁻¹ (boost g x)) := fun s₀ x hx hl => by
      have h1 := push L t s₀ _ hred hx hl
      rw [← hH, ← boost_mul_apply, mul_inv_cancel_right, boost_mul_apply] at h1
      exact h1
    have hP : InCap t (boost (vertex w n)⁻¹ (boost g (A'.endVector A'.dir))) := by
      refine hcap _ _ (inCap_ahead A' hw' m) fun l hl => ?_
      have key : ∀ d, outSide d + 2 = inSide d := by decide
      rw [key]
      exact (hlast l hl).1
    have hQ : InCap t (boost (vertex w n)⁻¹ (boost g (A'.endVector (-A'.dir)))) := by
      refine hcap _ _ (inCap_behind' A' hw' m) fun l hl => ?_
      have key : ∀ d, sideLetter (inSide d + 2) = dirLetter d := by decide
      rw [key]
      exact (hlast l hl).2
    have htne : inSide (w (stepIdx k (n - 1))) ≠ t ∧ outSide (w (stepIdx k n)) ≠ t :=
      ⟨fun e => hfirst.2 (by rw [e]), fun e => hfirst.1 (by rw [dirLetter_eq_sideLetter, e])⟩
    have hus : inSide (w (stepIdx k (n - 1))) ≠ outSide (w (stepIdx k n)) := by
      have := inSide_ne_outSide hw (n - 1)
      rwa [sub_add_cancel] at this
    have hX := (orient_pos_iff (inCap_behind' A hw n) (inCap_ahead A hw n) hP hus htne.2 htne.1)
    have hY := (orient_pos_iff (inCap_behind' A hw n) (inCap_ahead A hw n) hQ hus htne.2 htne.1)
    have hcross := (abs_form_lt_one_iff A (A'.conj g)).1 hg
    have hend : ∀ θ, (A'.conj g).endVector θ = boost g (A'.endVector θ) := fun θ => by
      simp [Axis.endVector, Axis.conj, map_add, map_smul]
    rw [show (A'.conj g).dir = A'.dir from rfl, hend, hend,
      ← orient_boost (vertex w n)⁻¹ _ _ (boost g (A'.endVector (-A'.dir))),
      ← orient_boost (vertex w n)⁻¹ _ _ (boost g (A'.endVector A'.dir))] at hcross
    change orient (behind A n) (ahead A n) _ * orient (behind A n) (ahead A n) _ < 0 at hcross
    rw [mul_neg_iff_pos_iff
      (orient_ne_zero (inCap_behind' A hw n) (inCap_ahead A hw n) hQ hus htne.2 htne.1)
      (orient_ne_zero (inCap_behind' A hw n) (inCap_ahead A hw n) hP hus htne.2 htne.1),
      hX, hY] at hcross
    tauto

end BorderedFloer.CurvePairing
