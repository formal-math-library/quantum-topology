/-
The fast computations in a window are the original ones.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.Certificate
import Canon.Lemmas.BorderedKnot.Duality.DD.Fast

/-!
# Fast computations are correct

The fast forms of purity, of the matrix of a word of crossings and of the selected tables equal
the original ones, and when the fast check of the five equations succeeds the tables are a
certificate.

## Main results

* `BorderedKnot.DDWindow.survives_eq_fast`, `BorderedKnot.DDWindow.Kernel.crossTab_eq`,
  `BorderedKnot.DDWindow.Kernel.selectTab_eq`: the equalities.
* `BorderedKnot.DDWindow.isCertificate_of_certifies`: a certificate from the fast check.
-/

namespace BorderedKnot.DDWindow

open Kernel (nth)

variable {w : ℕ} {upA upB : List Bool}

namespace Kernel

variable {α β : Type}

theorem nth_eq (d : α) : ∀ (l : List α) (i : ℕ), nth d l i = l.getD i d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_eq d l i

theorem map_eq (f : α → β) : ∀ l : List α, map f l = l.map f
  | [] => rfl
  | a :: l => congrArg (f a :: ·) (map_eq f l)

theorem append_eq : ∀ a b : List α, append a b = a ++ b
  | [], _ => rfl
  | x :: a, b => congrArg (x :: ·) (append_eq a b)

theorem bind_eq (f : α → List β) : ∀ l : List α, bind f l = l.flatMap f
  | [] => rfl
  | a :: l => (congrArg (append (f a)) (bind_eq f l)).trans (append_eq _ _)

theorem filter_eq (f : α → Bool) : ∀ l : List α, filter f l = l.filter f
  | [] => rfl
  | a :: l => by
    show cond (f a) (a :: filter f l) (filter f l) = _
    cases h : f a <;> simp [h, filter_eq f l]

theorem all_eq (f : α → Bool) : ∀ l : List α, all f l = l.all f
  | [] => rfl
  | a :: l => by
    show cond (f a) (all f l) false = _
    cases h : f a <;> simp [h, all_eq f l]

theorem numbers_eq : ∀ n a : ℕ, numbers n a = List.range' a n
  | 0, _ => rfl
  | n + 1, a => congrArg (a :: ·) (numbers_eq n (a + 1))

theorem numbers_zero (n : ℕ) : numbers n 0 = List.range n :=
  (numbers_eq n 0).trans List.range_eq_range'.symm

theorem beqList_iff {e : α → α → Bool} (he : ∀ a b, e a b = true ↔ a = b) :
    ∀ a b : List α, beqList e a b = true ↔ a = b
  | [], [] => iff_of_true rfl rfl
  | [], _ :: _ => iff_of_false (Bool.false_ne_true) (by simp)
  | _ :: _, [] => iff_of_false (Bool.false_ne_true) (by simp)
  | x :: a, y :: b => by
    show cond (e x y) (beqList e a b) false = true ↔ _
    cases h : e x y
    · refine iff_of_false Bool.false_ne_true fun hh => ?_
      rw [(he x y).2 (List.cons.inj hh).1] at h
      cases h
    · simp [beqList_iff he a b, (he x y).1 h]

theorem beqBool_iff (a b : Bool) : beqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqBool]

theorem beqCorner_iff (a b : Corner) : beqCorner a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqCorner, Corner.ctorIdx]

theorem natBeq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem beqCorner_eq (a b : Corner) : beqCorner a b = decide (a = b) :=
  Bool.eq_iff_iff.2 ((beqCorner_iff a b).trans decide_eq_true_iff.symm)

theorem beqData_iff (d e : Data) : beqData d e = true ↔ d = e := by
  have hn := beqList_iff natBeq_iff
  have hb := beqList_iff beqBool_iff
  obtain ⟨a, b, c, f⟩ := d
  obtain ⟨a', b', c', f'⟩ := e
  simp only [beqData, Data.mk.injEq, Bool.cond_eq_ite, ← hn, ← hb]
  cases beqList Nat.beq a a' <;> cases beqList Nat.beq c c' <;> cases beqList beqBool b b' <;>
    simp

theorem wtAt_eq (l : List ℕ) : ∀ t, wtAt l t = DDWindow.wtAt l t
  | 0 => rfl
  | t + 1 => (nth_eq 0 l t).trans (by simp [DDWindow.wtAt])

theorem genAt_eq (l : List Bool) : ∀ t, genAt l t = DDWindow.genAt l t
  | 0 => rfl
  | t + 1 => (nth_eq false l t).trans (by simp [DDWindow.genAt])

theorem swapAt_eq (c t : ℕ) : swapAt c t = DDWindow.swapAt c t := by
  simp only [swapAt, DDWindow.swapAt, Bool.cond_eq_ite, natBeq_iff]

end Kernel

/-- The occupied intervals before `t`. -/
private def before (x : List Bool) (t : ℕ) : ℕ :=
  ((List.range t).filter fun u => bit x u).length

private theorem before_succ (x : List Bool) (t : ℕ) :
    before x (t + 1) = before x t + cond (bit x t) 1 0 := by
  cases h : bit x t <;> simp [before, List.range_succ, List.filter_append, h]

private theorem before_add_count (x : List Bool) {t : ℕ} (ht : t ≤ w + 1) :
    before x t + count w x t = before x (w + 1) := by
  have h := List.length_eq_length_filter_add (l := (List.range (w + 1)).filter fun u => bit x u)
    (fun u => decide (t ≤ u))
  rw [List.filter_filter, List.filter_filter] at h
  rw [before, before, h, count, Nat.add_comm]
  congr 1
  rw [show w + 1 = t + (w + 1 - t) by omega, List.range_add, List.filter_append]
  rw [show ((List.map (fun u => t + u) (List.range (w + 1 - t))).filter fun u =>
      !decide (t ≤ u) && bit x u) = [] by simp [List.filter_eq_nil_iff]]
  simp only [List.append_nil]
  refine congrArg List.length (List.filter_congr fun u hu => ?_)
  rw [List.mem_range] at hu
  simp [show ¬ t ≤ u by omega]

/-- Whether a run of full weights from a free interval ends at the interval `t`. -/
private def runEnds (x y : List Bool) (T : List ℕ) (J : List Bool) (w t : ℕ) : Prop :=
  ∃ i, i < t ∧ (bit x i && bit y i) = false ∧ ∀ u, i < u → u ≤ t →
    count w x u = count w y u ∧ 2 + (if genAt J u then 2 else 0) ≤ wtAt T u

/-- The checks of purity at one interval. -/
private def goodAt (up x y : List Bool) (T : List ℕ) (J : List Bool) (w a : ℕ) : Prop :=
  (count w x (a + 1) ≤ count w y a ∧ count w y (a + 1) ≤ count w x a) ∧
    ((bit x a && bit y a) = false → ¬ runEnds x y T J w a) ∧
    (a < w → (if genAt J (a + 1) then 2 else 0) +
        ((count w x (a + 1) : ℤ) - count w y (a + 1)).natAbs ≤ wtAt T (a + 1) ∧
      (wtAt T (a + 1) - (if genAt J (a + 1) then 2 else 0) -
        ((count w x (a + 1) : ℤ) - count w y (a + 1)).natAbs) % 2 = 0 ∧
      (genAt J (a + 1) = false ∨ genAt up (a + 1) = true))

private theorem nth_bit (x : List Bool) (t : ℕ) : nth false x t = bit x t := Kernel.nth_eq _ _ _

private theorem nth_genAt (J : List Bool) (t : ℕ) : nth false J t = genAt J (t + 1) :=
  (Kernel.nth_eq _ _ _).trans (by simp [genAt])

private theorem nth_wtAt (T : List ℕ) (t : ℕ) : nth 0 T t = wtAt T (t + 1) :=
  (Kernel.nth_eq _ _ _).trans (by simp [wtAt])

private theorem intervalOk_iff (x y : List Bool) (t px py : ℕ) (op : Bool) :
    Kernel.intervalOk x y t px py op = true ↔ py ≤ px + cond (bit x t) 1 0 ∧
      px ≤ py + cond (bit y t) 1 0 ∧ ((bit x t && bit y t) = false → ¬ op = true) := by
  simp only [Kernel.intervalOk, nth_bit, Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq]
  refine and_congr_right' (and_congr_right' ?_)
  cases op <;> cases bit x t <;> cases bit y t <;> simp

private theorem scan_iff (up x y : List Bool) (T : List ℕ) (J : List Bool)
    (h0 : count w x 0 = count w y 0) : ∀ (n t : ℕ) (op : Bool), t + n = w →
      (op = true ↔ runEnds x y T J w t) →
        (Kernel.scan up x y T J n t (before x t) (before y t) op = true ↔
          ∀ a, t ≤ a → a ≤ w → goodAt up x y T J w a) := by
  have hz : ∀ z : List Bool, before z (w + 1) = count w z 0 := fun z => by
    have := before_add_count (w := w) z (Nat.zero_le (w + 1))
    simp [before] at this
    exact this.symm
  have hN : before x (w + 1) = before y (w + 1) := by rw [hz, hz, h0]
  intro n
  induction n with
  | zero =>
    intro t op ht hop
    obtain rfl : t = w := by omega
    have hx := before_add_count x (le_refl (t + 1))
    have hy := before_add_count y (le_refl (t + 1))
    have hx' := before_add_count (w := t) x (Nat.le_succ t)
    have hy' := before_add_count (w := t) y (Nat.le_succ t)
    rw [before_succ] at hx hy hx' hy' hN
    rw [before_succ] at hN
    have hscan : Kernel.scan up x y T J 0 t (before x t) (before y t) op =
        cond (Kernel.intervalOk x y t (before x t) (before y t) op)
          (Nat.beq (before x t + cond (bit x t) 1 0) (before y t + cond (bit y t) 1 0)) false := by
      rw [← nth_bit, ← nth_bit]
      rfl
    rw [hscan, Bool.cond_false_right, Bool.and_eq_true, intervalOk_iff, Kernel.natBeq_iff, hop]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, -⟩ a ha1 ha2
      obtain rfl : a = t := by omega
      exact ⟨⟨by omega, by omega⟩, h3, fun hlt => absurd hlt (lt_irrefl _)⟩
    · intro h
      obtain ⟨⟨c1, c2⟩, hrun, -⟩ := h t le_rfl le_rfl
      exact ⟨⟨by omega, by omega, hrun⟩, hN⟩
  | succ n ih =>
    intro t op ht hop
    have hx := before_add_count (w := w) x (show t ≤ w + 1 by omega)
    have hy := before_add_count (w := w) y (show t ≤ w + 1 by omega)
    have hx1 := before_add_count (w := w) x (show t + 1 ≤ w + 1 by omega)
    have hy1 := before_add_count (w := w) y (show t + 1 ≤ w + 1 by omega)
    rw [before_succ] at hx1 hy1
    set qx := before x t + cond (bit x t) 1 0 with hqx
    set qy := before y t + cond (bit y t) 1 0 with hqy
    set j := genAt J (t + 1) with hj
    set v := wtAt T (t + 1) with hv
    set op' : Bool := cond (Nat.beq qx qy) (cond (Nat.ble (2 + cond j 2 0) v)
      (cond (cond (bit x t) (bit y t) false) op true) false) false with hop'
    have hq : qx = qy ↔ count w x (t + 1) = count w y (t + 1) := by omega
    have hiff : op' = true ↔ (count w x (t + 1) = count w y (t + 1) ∧
        2 + (if j then 2 else 0) ≤ v) ∧ ((bit x t && bit y t) = false ∨ op = true) := by
      simp only [hop', Bool.cond_false_right, Bool.and_eq_true, Kernel.natBeq_iff, Nat.ble_eq,
        hq, and_assoc, Bool.cond_eq_ite j]
      cases bit x t <;> cases bit y t <;> cases op <;> simp
    have hstep : op' = true ↔ runEnds x y T J w (t + 1) := by
      rw [hiff, hop]
      constructor
      · rintro ⟨hfull, hf | ⟨i, hi, hif, hrun⟩⟩
        · refine ⟨t, Nat.lt_succ_self t, hf, fun u h1 h2 => ?_⟩
          obtain rfl : u = t + 1 := by omega
          exact hfull
        · refine ⟨i, by omega, hif, fun u h1 h2 => ?_⟩
          rcases Nat.lt_or_ge t u with h | h
          · obtain rfl : u = t + 1 := by omega
            exact hfull
          · exact hrun u h1 h
      · rintro ⟨i, hi, hif, hrun⟩
        refine ⟨hrun (t + 1) (by omega) le_rfl, ?_⟩
        rcases Nat.lt_or_ge i t with h | h
        · exact Or.inr ⟨i, h, hif, fun u h1 h2 => hrun u h1 (by omega)⟩
        · obtain rfl : i = t := by omega
          exact Or.inl hif
    have hscan : Kernel.scan up x y T J (n + 1) t (before x t) (before y t) op =
        cond (Kernel.intervalOk x y t (before x t) (before y t) op)
          (cond (Nat.ble (cond j 2 0 + (qx - qy + (qy - qx))) v)
            (cond (Nat.beq ((v - (cond j 2 0 + (qx - qy + (qy - qx)))) % 2) 0)
              (cond (cond j (genAt up (t + 1)) true)
                (Kernel.scan up x y T J n (t + 1) qx qy op') false) false) false) false := by
      rw [hop', hqx, hqy, hj, hv, ← nth_bit, ← nth_bit, ← nth_genAt, ← nth_genAt, ← nth_wtAt]
      rfl
    have hg : qx - qy + (qy - qx) = ((count w x (t + 1) : ℤ) - count w y (t + 1)).natAbs := by
      omega
    have hlast := ih (t + 1) op' (by omega) hstep
    rw [before_succ, before_succ, ← hqx, ← hqy] at hlast
    simp only [hscan, Bool.cond_false_right, Bool.and_eq_true, intervalOk_iff, Kernel.natBeq_iff,
      Nat.ble_eq, hlast, hg, hop, Bool.cond_eq_ite j]
    constructor
    · rintro ⟨⟨c1, c2, c3⟩, d1, d2, d3, h⟩ a h1 h2
      rcases eq_or_lt_of_le h1 with rfl | h1
      · refine ⟨⟨by omega, by omega⟩, c3, fun _ => ⟨?_, ?_, ?_⟩⟩
        · exact d1
        · rw [Nat.sub_sub]
          exact d2
        · cases hh : genAt J (t + 1) <;> simp_all
      · exact h a h1 h2
    · intro h
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := h t le_rfl (by omega)
      obtain ⟨d1, d2, d3⟩ := c4 (by omega)
      refine ⟨⟨by omega, by omega, c3⟩, d1, ?_, ?_, fun a h1 h2 => h a (by omega) h2⟩
      · rw [← Nat.sub_sub]
        exact d2
      · rcases d3 with e | e <;> simp [hj, e]

/-- Purity is decided in one pass. -/
theorem isPure_eq_fast (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) :
    isPure w up x y T J = Kernel.pure w up x y T J := by
  rw [Bool.eq_iff_iff, isPure_iff]
  have start : (false : Bool) = true ↔ runEnds x y T J w 0 :=
    iff_of_false Bool.false_ne_true fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  constructor
  · rintro ⟨h0, hc, hf, hr⟩
    refine (scan_iff up x y T J h0 w 0 false (Nat.zero_add w) start).2 fun a _ ha => ?_
    simp only [isClose, fitsData, hasRun, List.all_eq_true, List.any_eq_false, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc hf hr
    refine ⟨hc a (by omega), fun hfree hrun => ?_, fun hlt => ?_⟩
    · obtain ⟨i, hi, hif, hfull⟩ := hrun
      refine hr i (by omega) (List.any_eq_true.2 ⟨a, List.mem_range.2 (by omega), ?_⟩)
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨hi, hif⟩, hfree⟩, fun u _ => ?_⟩
      by_cases hu : i < u ∧ u ≤ a
      · exact Or.inr (hfull u hu.1 hu.2)
      · exact Or.inl (by simpa [decide_eq_true_eq] using fun e => not_le.1 fun e' => hu ⟨e, e'⟩)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hf a hlt
      exact ⟨h1, h2, h3⟩
  · intro h
    have h0 : count w x 0 = count w y 0 := by
      by_contra hne
      refine absurd h (Bool.eq_false_iff.1 ?_)
      exact scan_ne x y T J hne
    have hall := (scan_iff up x y T J h0 w 0 false (Nat.zero_add w) start).1 h
    refine ⟨h0, ?_, ?_, ?_⟩
    · simp only [isClose, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact fun a ha => (hall a (Nat.zero_le a) (by omega)).1
    · simp only [fitsData, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true']
      intro s hs
      obtain ⟨h1, h2, h3⟩ := (hall s (Nat.zero_le s) (by omega)).2.2 hs
      exact ⟨⟨h1, h2⟩, h3⟩
    · by_contra hr
      simp only [Bool.not_eq_false, hasRun, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
      obtain ⟨i, -, j, hj, ⟨⟨hij, hi⟩, hjf⟩, hfull⟩ := hr
      refine (hall j (Nat.zero_le j) (by omega)).2.1 hjf ⟨i, hij, hi, fun u h1 h2 => ?_⟩
      rcases hfull u (by omega) with e | e
      · simp [h1, h2] at e
      · exact e
where
  /-- The last check compares the numbers of occupied intervals. -/
  scan_ne (x y : List Bool) (T : List ℕ) (J : List Bool) (hne : count w x 0 ≠ count w y 0) :
      Kernel.pure w up x y T J = false := by
    have key : ∀ n t op, t + n = w →
        Kernel.scan up x y T J n t (before x t) (before y t) op = false := by
      intro n
      induction n with
      | zero =>
        intro t op ht
        obtain rfl : t = w := by omega
        have hx := before_add_count (w := t) x (Nat.zero_le (t + 1))
        have hy := before_add_count (w := t) y (Nat.zero_le (t + 1))
        simp [before] at hx hy
        show cond _ _ false = false
        rw [Kernel.nth_eq, Kernel.nth_eq, ← bit, ← bit, ← before_succ, ← before_succ]
        have hb : Nat.beq (before x (t + 1)) (before y (t + 1)) = false :=
          Bool.eq_false_iff.2 fun e => hne (by rw [hx, hy]; exact Nat.eq_of_beq_eq_true e)
        rw [hb]
        cases Kernel.intervalOk x y t (before x t) (before y t) op <;> rfl
      | succ n ih =>
        intro t op ht
        show cond _ (cond _ (cond _ (cond _ (Kernel.scan up x y T J n (t + 1) _ _ _) false) false)
          false) false = false
        simp only [nth_bit, ← before_succ]
        rw [ih (t + 1) _ (by omega)]
        simp only [Bool.cond_false_right, Bool.and_false]
    exact key w 0 false (Nat.zero_add w)

/-- Survival is decided fast. -/
theorem survives_eq_fast (w : ℕ) (upA upB : List Bool) (g h : Gen) (d : Data) :
    survives w upA upB g h d = Kernel.survives w upA upB g h d := by
  have hc : ∀ b, complBits w b = Kernel.complBits w b := fun b => by
    rw [Kernel.complBits, Kernel.map_eq, Kernel.numbers_zero]
    exact List.map_congr_left fun a _ => by rw [bit, Kernel.nth_eq]
  rw [survives, Kernel.survives, isPure_eq_fast, isPure_eq_fast, hc, hc, Bool.and_eq_decide]
  cases Kernel.pure w upA g.bot h.bot d.wt d.gens <;> simp

namespace Kernel

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {n s : ℕ} (hs : s < n) :
    ((List.range n).map f).getD s d = f s := by
  simp [List.getD_eq_getElem?_getD, hs]

theorem genNum_eq (G : List Gen) (i : ℕ) : genNum G i = DDWindow.genNum G i := nth_eq _ _ _

theorem rowAt_eq (X : Tab) (i : ℕ) : rowAt X i = DDWindow.rowAt X i := nth_eq _ _ _

theorem disjointGens_eq (w : ℕ) (J J' : List Bool) :
    disjointGens w J J' = DDWindow.disjointGens w J J' := by
  simp [disjointGens, DDWindow.disjointGens, all_eq, numbers_zero, nth_genAt]

theorem addWt_eq (w : ℕ) (T T' : List ℕ) : addWt w T T' = DDWindow.addWt w T T' := by
  simp [addWt, DDWindow.addWt, map_eq, numbers_zero, nth_wtAt]

theorem unionGens_eq (w : ℕ) (J J' : List Bool) :
    unionGens w J J' = DDWindow.unionGens w J J' := by
  simp [unionGens, DDWindow.unionGens, map_eq, numbers_zero, nth_genAt, Bool.cond_true_left]

theorem monomial_eq (T : List ℕ) (J : List Bool) (t : ℕ) :
    monomial T J t = DDWindow.monomial T J t := by
  simp [monomial, DDWindow.monomial, wtAt_eq, genAt_eq, Bool.cond_eq_ite]

theorem output_eq (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (drop : ℕ) :
    output w c X Y T J drop = (DDWindow.output w c X Y T J drop).toList := by
  set side := fun t : ℕ => fun p q : Corner =>
    cond (Nat.beq t c) (cond (firstHigh p) (cond (firstHigh q) 0 1) 0)
      (cond (Nat.beq t (c + 1)) (cond (secondHigh p) (cond (secondHigh q) 0 1) 0) 0)
  have hside : ∀ t, shiftAt c t X Y = (side t X Y : ℤ) - side t Y X := fun t => by
    simp only [shiftAt, side, Bool.cond_eq_ite, natBeq_iff]
    split_ifs <;> cases X <;> cases Y <;> simp [firstHigh, secondHigh, Corner.grading] at *
  simp only [output, DDWindow.output, map_eq, all_eq, numbers_zero, List.map_map, List.all_map,
    wtAt_eq, genAt_eq, swapAt_eq, hside, Function.comp_def]
  have hb : ((List.range w).all fun s =>
        decide (0 ≤ (DDWindow.wtAt T (DDWindow.swapAt c (s + 1)) : ℤ) +
          ((side (s + 1) X Y : ℤ) - side (s + 1) Y X))) =
      (List.range w).all fun s => Nat.ble (side (s + 1) Y X)
        (DDWindow.wtAt T (DDWindow.swapAt c (s + 1)) + side (s + 1) X Y) := by
    refine List.all_congr rfl fun s => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
    omega
  rw [hb]
  cases h : (List.range w).all fun s => Nat.ble (side (s + 1) Y X)
    (DDWindow.wtAt T (DDWindow.swapAt c (s + 1)) + side (s + 1) X Y)
  · simp
  · simp only [cond_true, if_true, Option.toList_some, List.cons.injEq, Prod.mk.injEq, and_true]
    constructor
    · refine List.map_congr_left fun s hs => ?_
      have hle := List.all_eq_true.1 h s hs
      rw [Nat.ble_eq] at hle
      simp only [side] at hle ⊢
      omega
    · refine List.map_congr_left fun s _ => ?_
      rw [Bool.cond_eq_ite]
      by_cases e : DDWindow.swapAt c (s + 1) = drop <;> simp [e]

theorem oneInput_eq (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) :
    oneInput w c X Y T J = DDWindow.oneInput w c X Y T J := by
  simp only [oneInput, DDWindow.oneInput, monomial_eq, output_eq, genAt_eq, append_eq]
  cases X <;> cases Y <;>
    simp [beqCorner_eq, moves, DDWindow.moves, Bool.cond_eq_ite,
      Nat.succ_le_iff, ite_and]

theorem twoInputs_eq (w c : ℕ) (X Y : Corner) (T : List ℕ) (J : List Bool) (T' : List ℕ)
    (J' : List Bool) :
    twoInputs w c X Y T J T' J' = DDWindow.twoInputs w c X Y T J T' J' := by
  simp only [twoInputs, DDWindow.twoInputs, monomial_eq, output_eq, addWt_eq, unionGens_eq,
    disjointGens_eq]
  generalize DDWindow.monomial T J c = p
  generalize DDWindow.monomial T J (c + 1) = q
  generalize p + DDWindow.monomial T' J' c = p'
  generalize q + DDWindow.monomial T' J' (c + 1) = q'
  have k1 : ∀ a b : ℕ, Nat.blt a b = decide (compare b a = .gt) := fun a b =>
    Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_eq, compare_gt_iff_gt])
  have k2 : ∀ a b : ℕ, Nat.blt a b = decide (compare a b = .lt) := fun a b =>
    Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_eq, compare_lt_iff_lt])
  have k3 : Nat.beq p' q' = decide (compare p' q' = .eq) :=
    Bool.eq_iff_iff.2 (by rw [natBeq_iff, decide_eq_true_eq, compare_eq_iff_eq])
  rw [k1 q p, k2 p' q', k2 p q, k1 q' p', k3]
  cases compare p q <;> cases compare p' q' <;> cases X <;> cases Y <;>
    cases DDWindow.disjointGens w J J' <;> simp [beqCorner_eq]

theorem crossOne_eq (w : ℕ) (x : Cross) (X Y : Corner) (d : Data) :
    crossOne w x X Y d = DDWindow.crossOne w x X Y d := by
  simp [crossOne, DDWindow.crossOne, map_eq, oneInput_eq, Bool.cond_eq_ite]

theorem crossTwo_eq (w : ℕ) (x : Cross) (X Y : Corner) (d e : Data) :
    crossTwo w x X Y d e = DDWindow.crossTwo w x X Y d e := by
  simp [crossTwo, DDWindow.crossTwo, map_eq, twoInputs_eq, disjointGens_eq, addWt_eq,
    unionGens_eq, Bool.cond_eq_ite]

theorem crossNone_eq (w : ℕ) (x : Cross) (X Y : Corner) :
    crossNone w x X Y = DDWindow.crossNone w x X Y := by
  simp only [crossNone, DDWindow.crossNone, map_eq, numbers_zero, output_eq, List.map_const',
    List.length_range, noGens]
  cases x.1 <;> cases X <;> cases Y <;> simp [beqCorner_eq]

theorem inBitSet_bitSet (a : ℕ) : ∀ l : List ℕ, inBitSet (bitSet l) a = l.contains a
  | [] => by
    simp [inBitSet, bitSet]
    rfl
  | b :: l => by
    have hb : bitSet (b :: l) = 2 ^ b ||| bitSet l := rfl
    have key : ∀ s, inBitSet s a = s.testBit a := fun s => by
      rw [Bool.eq_iff_iff, inBitSet, natBeq_iff, Nat.testBit, bne_iff_ne]
      show (s >>> a) &&& 1 = 1 ↔ 1 &&& (s >>> a) ≠ 0
      rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
      omega
    rw [key, hb, Nat.testBit_or, ← key (bitSet l), inBitSet_bitSet a l, Nat.testBit_two_pow,
      List.contains_cons]
    by_cases h : b = a
    · simp [h]
    · simp [h, Ne.symm h]

/-- The search for the generator above. -/
theorem aboveOf_eq (G₀ G : List Gen) : aboveOf G₀ G =
    G.map fun g => G₀.findIdx fun h => h.corners == g.corners.tail && h.top == g.top := by
  rw [aboveOf, map_eq]
  refine List.map_congr_left fun g _ => ?_
  induction G₀ with
  | nil => rfl
  | cons h l ih =>
    show cond (cond (beqList beqCorner h.corners g.corners.tail) (beqList beqBool h.top g.top) false)
      0 _ = _
    rw [List.findIdx_cons, ih, Bool.cond_false_right]
    have h1 : beqList beqCorner h.corners g.corners.tail = (h.corners == g.corners.tail) :=
      Bool.eq_iff_iff.2 ((beqList_iff beqCorner_iff _ _).trans beq_iff_eq.symm)
    have h2 : beqList beqBool h.top g.top = (h.top == g.top) :=
      Bool.eq_iff_iff.2 ((beqList_iff beqBool_iff _ _).trans beq_iff_eq.symm)
    rw [h1, h2]

theorem zip_numbers {α : Type} (d : α) (l : List α) :
    List.zip (numbers l.length 0) l = (List.range l.length).map fun i => (i, l.getD i d) := by
  rw [numbers_zero]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp at h1
  simp [List.getD_eq_getElem?_getD, h1]

theorem push_eq (w : ℕ) (up : List Bool) (st : List Cross) (x : Cross) (X : Tab) :
    push w (upBelowAll w (x :: st) up) (map (fun b => !b) up) (gensOf w (x :: st))
      (aboveOf (gensOf w st) (gensOf w (x :: st))) x X = DDWindow.push w up st x X := by
  rw [aboveOf_eq, push, DDWindow.push, map_eq, map_eq]
  set G := gensOf w (x :: st)
  set old : Gen → ℕ :=
    fun g => (gensOf w st).findIdx fun h => h.corners == g.corners.tail && h.top == g.top
  rw [show List.zip (numbers G.length 0) (List.zip (G.map old) G) =
      (List.range G.length).map fun i => (i, old (DDWindow.genNum G i), DDWindow.genNum G i) by
    rw [show List.zip (G.map old) G = G.map fun g => (old g, g) from by
        induction G with
        | nil => rfl
        | cons g l ih => simp [ih],
      show G.length = (G.map fun g => (old g, g)).length by simp,
      zip_numbers (old ⟨[], [], []⟩, ⟨[], [], []⟩)]
    simp only [List.length_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp [DDWindow.genNum, List.getD_eq_getElem?_getD, hi]]
  have hG : G = (List.range G.length).map (DDWindow.genNum G) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [DDWindow.genNum, List.getD_eq_getElem?_getD, h1]
  conv_rhs => rw [hG]
  simp only [List.map_map, bind_eq, List.flatMap_map, Function.comp_def, filter_eq, map_eq,
    append_eq, rowAt_eq, crossNone_eq, crossOne_eq, crossTwo_eq, inBitSet_bitSet, nth_eq,
    ← survives_eq_fast]
  refine List.map_congr_left fun i _ => ?_
  rw [List.length_map, List.length_range, ← hG]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j < G.length := List.mem_range.1 hj
  have habove : ((List.range G.length).map fun i =>
      (old (DDWindow.genNum G i), (DDWindow.genNum G i).corners.headD Corner.north)).getD j
        (0, Corner.north) =
      (old (DDWindow.genNum G j), (DDWindow.genNum G j).corners.headD Corner.north) :=
    getD_map_range _ _ hj'
  rw [habove]
  have hcorner : ∀ g : Gen, g.corners.getD 0 Corner.north = g.corners.headD Corner.north :=
    fun g => by cases g.corners <;> rfl
  simp only [hcorner, Bool.cond_eq_ite, natBeq_iff]
  refine ite_eq_left_iff.2 fun h => ?_
  rw [eq_comm, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro d hd
  exfalso
  simp only [List.mem_append, List.mem_flatMap, List.contains_iff_mem, List.mem_cons,
    List.mem_map] at hd h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rcases hd with hd | ⟨t, ht, hd | ⟨u, hu, hd⟩⟩
  · split_ifs at hd with e
    · exact h1 e.symm
    · exact List.not_mem_nil hd
  · split_ifs at hd with e
    · exact (h2 t ht).1 e.symm
    · exact List.not_mem_nil hd
  · split_ifs at hd with e
    · exact (h2 t ht).2 u hu e
    · exact List.not_mem_nil hd

theorem letterTab_eq (w : ℕ) (up : List Bool) : letterTab w up = DDWindow.letterTab w up := by
  have hG : ∀ g ∈ gensOf w [], g.corners = [] := fun g hg => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hg
    rfl
  simp only [letterTab, DDWindow.letterTab, map_eq, bind_eq, filter_eq, genAt_eq, numbers_zero]
  rw [← numbers_zero (gensOf w []).length, zip_numbers ⟨[], [], []⟩, numbers_zero]
  simp only [List.map_map, List.flatMap_map, Function.comp_def]
  refine List.map_congr_left fun i hi => List.flatMap_congr fun s _ => ?_
  rw [List.mem_range] at hi
  have hi' : (gensOf w []).getD i ⟨[], [], []⟩ = (gensOf w [])[i] := List.getD_eq_getElem _ _ hi
  rw [hi', pointTab, DDWindow.rowAt, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [if_pos (by
    rw [DDWindow.genNum, List.getD_eq_getElem _ _ hj, hG _ (List.getElem_mem hj),
      hG _ (List.getElem_mem hi)])]
  simp only [← survives_eq_fast, DDWindow.genNum]
  refine congrArg (fun L => (List.filter _ L).map _) ?_
  simp only [shiftData, doubleData, map_eq, numbers_zero, single, point, noGens, Bool.cond_eq_ite,
    natBeq_iff, List.cons.injEq, List.map_const', List.length_range, true_and,
    and_true]
  have hbeq : (fun r => Nat.beq (r + 1) (s + 1)) = fun r => decide (r + 1 = s + 1) :=
    funext fun r => Bool.eq_iff_iff.2 ((natBeq_iff _ _).trans decide_eq_true_iff.symm)
  simp [hbeq]

/-- The matrix of a word is computed fast. -/
theorem crossTab_eq (w : ℕ) (up : List Bool) :
    ∀ st : List Cross, crossTab w up st = DDWindow.crossTab w up st
  | [] => letterTab_eq w up
  | x :: st => by
    rw [crossTab, crossTab_eq w up st, push_eq]
    rfl

theorem stuckAt_eq (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) (t : ℕ) :
    stuckAt w up x y T J t = isStuckAt w up x y T J t := by
  simp only [stuckAt, wtAt_eq, genAt_eq, isStuckAt, Bool.cond_false_right]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  tauto

theorem complBits_eq (w : ℕ) (b : List Bool) : complBits w b = DDWindow.complBits w b := by
  simp [complBits, DDWindow.complBits, map_eq, numbers_zero, nth_eq, bit]

theorem selectTab_eq (w : ℕ) (upA upB : List Bool) (G H : List Gen) (L : List Entry) :
    selectTab w upA upB G H L = DDWindow.selectTab w upA upB G H L := by
  simp only [selectTab, DDWindow.selectTab, map_eq, bind_eq, numbers_zero, all_eq, genNum_eq,
    complBits_eq, stuckAt_eq, ← survives_eq_fast]
  refine List.map_congr_left fun i _ => ?_
  induction L with
  | nil => rfl
  | cons e l ih =>
    have hdata : entryData w e = e.data w := by
      obtain ⟨a, b, T, T', K⟩ := e
      simp only [entryData, Entry.data, map_eq, numbers_zero, noGens, List.map_const',
        List.length_range, Data.mk.injEq, true_and, List.map_inj_left]
      intro s _
      induction K with
      | nil => rfl
      | cons k K ihK =>
        show cond (Nat.beq k (s + 1)) true _ = _
        rw [ihK, List.contains_cons, Bool.cond_true_left]
        exact congrArg (· || _) (Bool.eq_iff_iff.2
          ((natBeq_iff _ _).trans (eq_comm.trans beq_iff_eq.symm)))
    rw [List.flatMap_cons, ih, hdata, List.filter_cons]
    by_cases he : e.1 = i
    swap
    · have hn : Nat.beq e.1 i = false := Bool.eq_false_iff.2 fun h => he (Nat.eq_of_beq_eq_true h)
      simp [hn, he]
    · simp only [(natBeq_iff _ _).2 he, cond_true, beq_iff_eq.2 he, if_true, List.map_cons,
        List.filter_cons, Bool.cond_false_right]
      have hlt : Nat.blt e.2.1 H.length = decide (e.2.1 < H.length) :=
        Bool.eq_iff_iff.2 (by rw [Nat.blt_eq, decide_eq_true_eq])
      simp only [hlt, Bool.and_assoc, Bool.cond_eq_ite]
      split_ifs <;> rfl

theorem toggle_eq (t : ℕ × Data) (l : List (ℕ × Data)) : toggle t l = DDWindow.toggle t l := by
  have he : ∀ h : ℕ × Data, cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false = (h == t) := fun h => by
    rw [Bool.eq_iff_iff, Bool.cond_false_right, Bool.and_eq_true, natBeq_iff, beqData_iff,
      beq_iff_eq, Prod.ext_iff]
  have hmem : ∀ l : List (ℕ × Data), (List.rec false (fun h _ r =>
      cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) true r) l : Bool) = decide (t ∈ l) := by
    intro l
    induction l with
    | nil => rfl
    | cons h l ih =>
      show cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) true _ = _
      rw [he, ih]
      by_cases e : h = t
      · simp [e]
      · simp [e, Ne.symm e]
  have herase : ∀ l : List (ℕ × Data), (List.rec [] (fun h s r =>
      cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) s (h :: r)) l : List (ℕ × Data)) =
        l.erase t := by
    intro l
    induction l with
    | nil => rfl
    | cons h l ih =>
      show cond (cond (Nat.beq h.1 t.1) (beqData h.2 t.2) false) l (h :: _) = _
      rw [he, ih, List.erase_cons, Bool.cond_eq_ite]
  rw [toggle, hmem, herase, DDWindow.toggle, Bool.cond_eq_ite]
  simp

theorem reduceRow_eq : ∀ l : List (ℕ × Data), reduceRow l = DDWindow.reduceRow l
  | [] => rfl
  | h :: l => by
    show toggle h (reduceRow l) = _
    rw [toggle_eq, reduceRow_eq l]
    rfl

/-- Reducing commutes with taking the members with a property. -/
theorem reduceRow_filter (p : ℕ × Data → Bool) : ∀ l : List (ℕ × Data),
    DDWindow.reduceRow (l.filter p) = (DDWindow.reduceRow l).filter p
  | [] => rfl
  | h :: l => by
    show _ = (DDWindow.toggle h (DDWindow.reduceRow l)).filter p
    have ih := reduceRow_filter p l
    rw [List.filter_cons]
    set r := DDWindow.reduceRow l
    by_cases hp : p h = true
    · rw [if_pos hp]
      show DDWindow.toggle h (DDWindow.reduceRow (l.filter p)) = _
      rw [ih, DDWindow.toggle, DDWindow.toggle]
      by_cases hm : h ∈ r
      · rw [if_pos hm, if_pos (List.mem_filter.2 ⟨hm, hp⟩), filter_erase r]
      · rw [if_neg hm, if_neg fun e => hm (List.mem_filter.1 e).1, List.filter_cons_of_pos hp]
    · rw [if_neg hp, ih, DDWindow.toggle]
      by_cases hm : h ∈ r
      · rw [if_pos hm, filter_erase r,
          List.erase_of_not_mem fun e => hp (List.mem_filter.1 e).2]
      · rw [if_neg hm, List.filter_cons_of_neg hp]
where
  filter_erase {a : ℕ × Data} (l : List (ℕ × Data)) :
      (l.erase a).filter p = (l.filter p).erase a := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases hb : p b = true <;> by_cases e : b = a
      · subst e
        simp [hb]
      · simp [hb, e, ih]
      · subst e
        simp [hb, List.erase_of_not_mem]
      · simp [hb, e, ih]

theorem isZero_of_vanishes {G H : List Gen} {row : ℕ → List (ℕ × Data)} {X : Tab}
    (h : vanishes w upA upB G H row = true) (hX : X.length = G.length)
    (hrow : ∀ i < G.length, DDWindow.rowAt X i = (row i).filter fun t =>
      DDWindow.survives w upA upB (DDWindow.genNum G i) (DDWindow.genNum H t.1) t.2) :
    DDWindow.isZero X = true := by
  simp only [vanishes, all_eq, numbers_zero, List.all_eq_true, List.mem_range, genNum_eq,
    reduceRow_eq, ← survives_eq_fast, Bool.not_eq_true'] at h
  rw [DDWindow.isZero, List.all_eq_true]
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [show X[i] = DDWindow.rowAt X i from (List.getD_eq_getElem _ _ hi).symm, hrow i (hX ▸ hi),
    reduceRow_filter, List.isEmpty_iff, List.filter_eq_nil_iff]
  exact fun t ht => by simp [h i (hX ▸ hi) t ht]

theorem mulRow_eq {G H : List Gen} (X Y : Tab) {i : ℕ} (hi : i < G.length) :
    ((mulRow w X Y i).filter fun t =>
      DDWindow.survives w upA upB (DDWindow.genNum G i) (DDWindow.genNum H t.1) t.2) =
      DDWindow.rowAt (DDWindow.mulTab w upA upB G H X Y) i := by
  rw [DDWindow.mulTab, Frame.rowAt_map_range _ hi]
  simp only [mulRow, bind_eq, rowAt_eq, disjointGens_eq, addWt_eq, unionGens_eq,
    List.filter_flatMap]
  refine List.flatMap_congr fun t _ => List.flatMap_congr fun u _ => ?_
  simp only [mulData]
  cases DDWindow.disjointGens w t.2.gens u.2.gens <;>
    cases DDWindow.disjointGens w t.2.gens' u.2.gens' <;> simp [List.filter_cons]
  split_ifs <;> rfl

theorem diffRow_eq {G H : List Gen} (X : Tab) {i : ℕ} (hi : i < G.length) :
    ((diffRow w X i).filter fun t =>
      DDWindow.survives w upA upB (DDWindow.genNum G i) (DDWindow.genNum H t.1) t.2) =
      DDWindow.rowAt (DDWindow.diffTab w upA upB G H X) i := by
  rw [DDWindow.diffTab, Frame.rowAt_map_range _ hi]
  simp only [diffRow, bind_eq, map_eq, append_eq, rowAt_eq, numbers_zero, List.filter_flatMap,
    List.filter_map]
  refine List.flatMap_congr fun t _ => List.flatMap_congr fun s _ => ?_
  have hoff : ∀ J : List Bool, ((List.range w).map fun r => cond (Nat.beq r s) false (nth false J r))
      = (List.range w).map fun r => decide (r ≠ s) && DDWindow.genAt J (r + 1) := fun J =>
    List.map_congr_left fun r _ => by
      rw [nth_genAt, Bool.cond_eq_ite]
      by_cases e : r = s <;> simp [e]
  simp only [hoff]
  simp only [nth_genAt, Bool.cond_eq_ite, Function.comp_def]

theorem idTerm_eq (w i : ℕ) :
    idTerm w i = (i, ⟨List.replicate w 0, noGens w, List.replicate w 0, noGens w⟩) := by
  simp [idTerm, map_eq, numbers_zero, noGens, List.map_const']

theorem idRow_eq {G : List Gen} (h : idSurvives w upA upB G = true) {i : ℕ} (hi : i < G.length)
    (l : List (ℕ × Data)) :
    ((idTerm w i :: l).filter fun t =>
      DDWindow.survives w upA upB (DDWindow.genNum G i) (DDWindow.genNum G t.1) t.2) =
      DDWindow.rowAt (idTab w G) i ++ l.filter fun t =>
        DDWindow.survives w upA upB (DDWindow.genNum G i) (DDWindow.genNum G t.1) t.2 := by
  simp only [idSurvives, all_eq, numbers_zero, List.all_eq_true, List.mem_range] at h
  have hi' := h i hi
  rw [← survives_eq_fast, genNum_eq, idTerm_eq] at hi'
  rw [List.filter_cons, idTerm_eq, idTab, Frame.rowAt_map_range _ hi]
  simp only [hi', if_true, List.singleton_append]

end Kernel

/-- Rows of a sum. -/
theorem rowAt_addTab {n i : ℕ} (hi : i < n) (X Y : Tab) :
    rowAt (addTab n X Y) i = rowAt X i ++ rowAt Y i :=
  Frame.rowAt_map_range _ hi

/-- A certificate from the fast check of the equations. -/
theorem isCertificate_of_certifies {G H : List Gen} {C D f a b c e : Tab}
    (h : Kernel.certifies w upA upB G H C D f a b c e = true)
    (hC : isTab w upA upB G G C = true) (hD : isTab w upA upB H H D = true)
    (hf : isTab w upA upB G H f = true ∧ isFreeTab w upB G H f = true)
    (ha : isTab w upA upB G G a = true ∧ isFreeTab w upB G G a = true)
    (hb : isTab w upA upB G H b = true ∧ isFreeTab w upB G H b = true)
    (hc : isTab w upA upB H G c = true ∧ isFreeTab w upB H G c = true)
    (he : isTab w upA upB H H e = true ∧ isFreeTab w upB H H e = true) :
    IsCertificate w upA upB G H C D f a b c e := by
  simp only [Kernel.certifies, Bool.cond_false_right, Bool.and_eq_true] at h
  obtain ⟨hG, hH, h1, h2, h3, h4, h5⟩ := h
  refine ⟨hC, hD, hf.1, ha.1, hb.1, hc.1, he.1, hf.2, ha.2, hb.2, hc.2, he.2,
    Kernel.isZero_of_vanishes h1 (by simp [addTab]) ?_,
    Kernel.isZero_of_vanishes h2 (by simp [addTab]) ?_,
    Kernel.isZero_of_vanishes h3 (by simp [addTab]) ?_,
    Kernel.isZero_of_vanishes h4 (by simp [addTab]) ?_,
    Kernel.isZero_of_vanishes h5 (by simp [addTab]) ?_⟩
  all_goals
    intro i hi
    simp only [rowAt_addTab hi, Kernel.append_eq, List.filter_append, Kernel.idRow_eq hG,
      Kernel.idRow_eq hH, hi, Kernel.mulRow_eq _ _ hi, Kernel.diffRow_eq _ hi]

end BorderedKnot.DDWindow
