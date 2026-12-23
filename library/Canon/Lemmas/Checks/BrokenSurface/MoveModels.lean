/-
The Roseman moves that involve triple points.
-/
import Canon.SurfaceKnot.RosemanMove
import Mathlib.Data.Set.Card

/-!
# Triple points in the Roseman moves

Three of the seven moves involve triple points: in one a pair of them appears or cancels, in one a
branch point that passes through a sheet creates or removes one, and in the tetrahedral move there
are four before and after.  The other four moves show none.

## Main definitions

* `Checks.BrokenSurface.triplePoints`: the points under three points of the sheets of a move.

## Main results

* `Checks.BrokenSurface.encard_triplePoints`: their number before and after each move.
* `Checks.BrokenSurface.exists_triplePoints_nonempty_iff`: the three moves with triple points.
-/

noncomputable section

open SurfaceKnot

namespace Checks.BrokenSurface

/-- The plane. -/
private abbrev P2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev P3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The triple points of the picture of a move at a time: the points of space over which there are
three different points of the sheets. -/
def triplePoints (T : RosemanMoveType) (t : ℝ) : Set P3 :=
  {x | ∃ a b c : Fin T.numSheets × P2, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    T.model a.1 t a.2 = x ∧ T.model b.1 t b.2 = x ∧ T.model c.1 t c.2 = x}

/-- Equality of two points of space by coordinates. -/
private theorem eq_iff {a b c : ℝ} {x : P3} : !₂[a, b, c] = x ↔ a = x 0 ∧ b = x 1 ∧ c = x 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Equality of two points of the plane by coordinates. -/
private theorem plane_ext {p q : P2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  exacts [h0, h1]

/-- Of three points of the plane with one first coordinate and one square of the second, two are
equal. -/
private theorem eq_or_of_sq {p q r : P2} {u w : ℝ} (hp : p 0 = u ∧ p 1 ^ 2 = w)
    (hq : q 0 = u ∧ q 1 ^ 2 = w) (hr : r 0 = u ∧ r 1 ^ 2 = w) : p = q ∨ q = r ∨ p = r := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hp.2.trans hq.2.symm) with h | h
  · exact .inl (plane_ext (hp.1.trans hq.1.symm) h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hq.2.trans hr.2.symm) with h' | h'
  · exact .inr (.inl (plane_ext (hq.1.trans hr.1.symm) h'))
  · exact .inr (.inr (plane_ext (hp.1.trans hr.1.symm) (by rw [h, h', neg_neg])))

/-- No three different points of one sheet with a branch point are over one point. -/
private theorem branch_sheet (f : P2 → ℝ) {x : P3} {p q r : P2}
    (hp : !₂[p 0, p 1 ^ 2, f p] = x) (hq : !₂[q 0, q 1 ^ 2, f q] = x)
    (hr : !₂[r 0, r 1 ^ 2, f r] = x) : p = q ∨ q = r ∨ p = r :=
  eq_or_of_sq ⟨(eq_iff.1 hp).1, (eq_iff.1 hp).2.1⟩ ⟨(eq_iff.1 hq).1, (eq_iff.1 hq).2.1⟩
    ⟨(eq_iff.1 hr).1, (eq_iff.1 hr).2.1⟩

/-- The move in which a bubble with two branch points appears or cancels shows no triple points at
any time. -/
theorem triplePoints_branchBubble (t : ℝ) : triplePoints .branchBubble t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x => ?_
  rintro ⟨⟨i, p⟩, ⟨j, q⟩, ⟨k, r⟩, hab, hbc, hac, ha, hb, hc⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : i = k := Subsingleton.elim (α := Fin 1) _ _
  rcases branch_sheet (fun p => p 1 * (p 1 ^ 2 + p 0 ^ 2 + t)) ha hb hc with rfl | rfl | rfl <;>
    simp at hab hbc hac

/-- The saddle of double curves in which two branch points appear or cancel shows no triple points
at any time. -/
theorem triplePoints_branchSaddle (t : ℝ) : triplePoints .branchSaddle t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x => ?_
  rintro ⟨⟨i, p⟩, ⟨j, q⟩, ⟨k, r⟩, hab, hbc, hac, ha, hb, hc⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : i = k := Subsingleton.elim (α := Fin 1) _ _
  rcases branch_sheet (fun p => p 1 * (p 1 ^ 2 - p 0 ^ 2 + t)) ha hb hc with rfl | rfl | rfl <;>
    simp at hab hbc hac

/-- Three different points over one point lie on three different sheets when the sheets are
embedded. -/
private theorem sheets_ne {T : RosemanMoveType} {t : ℝ}
    (hT : ∀ i, Function.Injective (T.model i t)) {x : P3} (hx : x ∈ triplePoints T t) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (∃ p, T.model i t p = x) ∧ (∃ p, T.model j t p = x) ∧
      ∃ p, T.model k t p = x := by
  obtain ⟨⟨i, p⟩, ⟨j, q⟩, ⟨k, r⟩, hab, hbc, hac, ha, hb, hc⟩ := hx
  refine ⟨i, j, k, ?_, ?_, ?_, ⟨p, ha⟩, ⟨q, hb⟩, ⟨r, hc⟩⟩
  · rintro rfl
    exact hab (congrArg (Prod.mk i) (hT i (ha.trans hb.symm)))
  · rintro rfl
    exact hbc (congrArg (Prod.mk j) (hT j (hb.trans hc.symm)))
  · rintro rfl
    exact hac (congrArg (Prod.mk i) (hT i (ha.trans hc.symm)))

/-- Conversely three sheets through one point make a triple point. -/
private theorem mem_of_sheets {T : RosemanMoveType} {t : ℝ} {x : P3} {i j k : Fin T.numSheets}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : ∃ p, T.model i t p = x)
    (hj : ∃ p, T.model j t p = x) (hk : ∃ p, T.model k t p = x) : x ∈ triplePoints T t := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  obtain ⟨r, hr⟩ := hk
  exact ⟨(i, p), (j, q), (k, r), fun h => hij (congrArg Prod.fst h),
    fun h => hjk (congrArg Prod.fst h), fun h => hik (congrArg Prod.fst h), hp, hq, hr⟩

/-- Two sheets that are graphs have no triple point. -/
private theorem eq_empty_of_two {T : RosemanMoveType} (h : T.numSheets = 2) {t : ℝ}
    (hT : ∀ i, Function.Injective (T.model i t)) : triplePoints T t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, j, k, hij, hjk, hik, -⟩ := sheets_ne hT hx
  omega

/-- A graph over the first two coordinates is embedded. -/
private theorem graph_injective (f : P2 → ℝ) :
    Function.Injective fun p : P2 => (!₂[p 0, p 1, f p] : P3) := fun p q h => by
  have := eq_iff.1 h
  exact plane_ext (by simpa using this.1) (by simpa using this.2.1)

/-- The move in which a closed double curve appears or cancels shows no triple points at any time.
-/
theorem triplePoints_doubleBubble (t : ℝ) : triplePoints .doubleBubble t = ∅ :=
  eq_empty_of_two rfl fun i => by
    change Fin 2 at i
    fin_cases i
    exacts [graph_injective fun _ => 0, graph_injective fun p => p 0 ^ 2 + p 1 ^ 2 + t]

/-- The saddle move between double curves shows no triple points at any time. -/
theorem triplePoints_doubleSaddle (t : ℝ) : triplePoints .doubleSaddle t = ∅ :=
  eq_empty_of_two rfl fun i => by
    change Fin 2 at i
    fin_cases i
    exacts [graph_injective fun _ => 0, graph_injective fun p => p 0 ^ 2 - p 1 ^ 2 + t]

/-- The coordinate plane of the first and third coordinate is embedded. -/
private theorem wall_injective :
    Function.Injective fun p : P2 => (!₂[p 0, 0, p 1] : P3) := fun p q h => by
  have := eq_iff.1 h
  exact plane_ext (by simpa using this.1) (by simpa using this.2.2)

/-- The coordinate plane of the last two coordinates is embedded. -/
private theorem side_injective :
    Function.Injective fun p : P2 => (!₂[0, p 0, p 1] : P3) := fun p q h => by
  have := eq_iff.1 h
  exact plane_ext (by simpa using this.2.1) (by simpa using this.2.2)

/-- The triple points of the triple pair: `(± √(-t), 0, 0)`. -/
theorem mem_triplePoints_triplePair {t : ℝ} {x : P3} :
    x ∈ triplePoints .triplePair t ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 0 ^ 2 = -t := by
  constructor
  · intro hx
    obtain ⟨i, j, k, hij, hjk, hik, hi, hj, hk⟩ := sheets_ne (fun i => by
      change Fin 3 at i
      fin_cases i
      exacts [graph_injective fun _ => 0, wall_injective,
        graph_injective fun p => p 0 ^ 2 + t - p 1]) hx
    have hall : ∀ l : Fin 3, ∃ p, RosemanMoveType.triplePair.model l t p = x := fun l => by
      change Fin 3 at i j k
      rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
      exacts [hi, hj, hk]
    obtain ⟨p, hp⟩ := hall 0
    obtain ⟨q, hq⟩ := hall 1
    obtain ⟨r, hr⟩ := hall 2
    have hp := eq_iff.1 (show !₂[p 0, p 1, 0] = x from hp)
    have hq := eq_iff.1 (show !₂[q 0, 0, q 1] = x from hq)
    have hr := eq_iff.1 (show !₂[r 0, r 1, r 0 ^ 2 + t - r 1] = x from hr)
    refine ⟨hq.2.1.symm, hp.2.2.symm, ?_⟩
    rw [← hr.1]
    linarith [hr.2.2, hr.2.1, hq.2.1, hp.2.2]
  · rintro ⟨h1, h2, h0⟩
    refine mem_of_sheets (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) ⟨!₂[x 0, x 1], ?_⟩ ⟨!₂[x 0, x 2], ?_⟩ ⟨!₂[x 0, x 1], ?_⟩
    · exact eq_iff.2 ⟨by simp, by simp, h2.symm⟩
    · exact eq_iff.2 ⟨by simp, h1.symm, by simp⟩
    · exact eq_iff.2 ⟨by simp, by simp, by simp [h0, h1, h2]⟩

/-- The triple point of the branch point that passes through a sheet. -/
theorem mem_triplePoints_branchThroughSheet {t : ℝ} {x : P3} :
    x ∈ triplePoints .branchThroughSheet t ↔ 0 < t ∧ x = !₂[0, t, 0] := by
  constructor
  · -- two points of the umbrella and one of the sheet
    have key : ∀ p q r : P2, p ≠ q → !₂[p 0, p 1 ^ 2, p 0 * p 1] = x →
        !₂[q 0, q 1 ^ 2, q 0 * q 1] = x → !₂[r 0, t - r 0, r 1] = x → 0 < t ∧ x = !₂[0, t, 0] := by
      intro p q r hpq hp hq hr
      have hp := eq_iff.1 hp
      have hq := eq_iff.1 hq
      have hr := eq_iff.1 hr
      have hne : p 1 ≠ q 1 := fun h => hpq (plane_ext (hp.1.trans hq.1.symm) h)
      have h0 : x 0 = 0 := by
        have : x 0 * (p 1 - q 1) = 0 := by
          have h1 := hp.2.2
          have h2 := hq.2.2
          rw [hp.1] at h1
          rw [hq.1] at h2
          rw [mul_sub, h1, h2, sub_self]
        exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
      have h1 : x 1 = t := by linarith [hr.1, hr.2.1]
      have hp1 : p 1 ≠ 0 := fun h => hne (by
        have := hp.2.1.trans hq.2.1.symm
        rw [h, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff] at this
        rw [h, this])
      have hpos : 0 < x 1 := hp.2.1 ▸ sq_pos_of_ne_zero hp1
      refine ⟨h1 ▸ hpos, (eq_iff.2 ⟨h0.symm, h1.symm, ?_⟩).symm⟩
      rw [← hp.2.2, hp.1, h0, zero_mul]
    have inj : ∀ p q : P2, !₂[p 0, t - p 0, p 1] = x → !₂[q 0, t - q 0, q 1] = x → p = q :=
      fun p q hp hq => plane_ext ((eq_iff.1 hp).1.trans (eq_iff.1 hq).1.symm)
        ((eq_iff.1 hp).2.2.trans (eq_iff.1 hq).2.2.symm)
    rintro ⟨⟨i, p⟩, ⟨j, q⟩, ⟨k, r⟩, hab, hbc, hac, ha, hb, hc⟩
    change Fin 2 at i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · rcases branch_sheet (fun p => p 0 * p 1) ha hb hc with rfl | rfl | rfl <;> simp at hab hbc hac
    · exact key p q r (fun h => hab (by rw [h])) ha hb hc
    · exact key p r q (fun h => hac (by rw [h])) ha hc hb
    · exact absurd (inj q r hb hc) fun h => hbc (by rw [h])
    · exact key q r p (fun h => hbc (by rw [h])) hb hc ha
    · exact absurd (inj p r ha hc) fun h => hac (by rw [h])
    · exact absurd (inj p q ha hb) fun h => hab (by rw [h])
    · exact absurd (inj p q ha hb) fun h => hab (by rw [h])
  · rintro ⟨ht, rfl⟩
    have hs : 0 < √t := Real.sqrt_pos.2 ht
    refine ⟨((0 : Fin 2), !₂[0, √t]), ((0 : Fin 2), !₂[0, -√t]), ((1 : Fin 2), 0),
      fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun a : Fin 2 × P2 => a.2 1) h
      simp at this
      linarith
    · exact absurd (congrArg Prod.fst h) (show (0 : Fin 2) ≠ 1 by decide)
    · exact absurd (congrArg Prod.fst h) (show (0 : Fin 2) ≠ 1 by decide)
    · exact eq_iff.2 ⟨by simp, by simp [ht.le], by simp⟩
    · exact eq_iff.2 ⟨by simp, by simp [ht.le], by simp⟩
    · exact eq_iff.2 ⟨by simp, by simp, by simp⟩

/-- The triple points of the tetrahedral move: the corners of a tetrahedron. -/
theorem mem_triplePoints_tetrahedral {t : ℝ} {x : P3} :
    x ∈ triplePoints .tetrahedral t ↔
      x = !₂[0, 0, 0] ∨ x = !₂[t, 0, 0] ∨ x = !₂[0, t, 0] ∨ x = !₂[0, 0, t] := by
  -- the planes through a point
  have h0 : (∃ p, RosemanMoveType.tetrahedral.model (0 : Fin 4) t p = x) ↔ x 2 = 0 := by
    constructor
    · rintro ⟨p, hp⟩
      exact (eq_iff.1 (show !₂[p 0, p 1, 0] = x from hp)).2.2.symm
    · exact fun h => ⟨!₂[x 0, x 1], eq_iff.2 ⟨by simp, by simp, h.symm⟩⟩
  have h1 : (∃ p, RosemanMoveType.tetrahedral.model (1 : Fin 4) t p = x) ↔ x 1 = 0 := by
    constructor
    · rintro ⟨p, hp⟩
      exact (eq_iff.1 (show !₂[p 0, 0, p 1] = x from hp)).2.1.symm
    · exact fun h => ⟨!₂[x 0, x 2], eq_iff.2 ⟨by simp, h.symm, by simp⟩⟩
  have h2 : (∃ p, RosemanMoveType.tetrahedral.model (2 : Fin 4) t p = x) ↔ x 0 = 0 := by
    constructor
    · rintro ⟨p, hp⟩
      exact (eq_iff.1 (show !₂[0, p 0, p 1] = x from hp)).1.symm
    · exact fun h => ⟨!₂[x 1, x 2], eq_iff.2 ⟨h.symm, by simp, by simp⟩⟩
  have h3 : (∃ p, RosemanMoveType.tetrahedral.model (3 : Fin 4) t p = x) ↔
      x 0 + x 1 + x 2 = t := by
    constructor
    · rintro ⟨p, hp⟩
      have := eq_iff.1 (show !₂[p 0, p 1, t - p 0 - p 1] = x from hp)
      linarith [this.1, this.2.1, this.2.2]
    · exact fun h => ⟨!₂[x 0, x 1], eq_iff.2 ⟨by simp, by simp, by simp; linarith⟩⟩
  constructor
  · intro hx
    obtain ⟨i, j, k, hij, hjk, hik, hi, hj, hk⟩ := sheets_ne (fun i => by
      change Fin 4 at i
      fin_cases i
      exacts [graph_injective fun _ => 0, wall_injective, side_injective,
        graph_injective fun p => t - p 0 - p 1]) hx
    change Fin 4 at i j k
    obtain ⟨m, hmi, hmj, hmk⟩ : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k :=
      (by decide : ∀ i j k : Fin 4, ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k) i j k
    have hall : ∀ l : Fin 4, l ≠ m → ∃ p, RosemanMoveType.tetrahedral.model l t p = x :=
      fun l hl => by
        rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
        exacts [hi, hj, hk]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · have e1 := h1.1 (hall 1 (by decide))
      have e2 := h2.1 (hall 2 (by decide))
      have e3 := h3.1 (hall 3 (by decide))
      exact .inr (.inr (.inr (eq_iff.2 ⟨e2.symm, e1.symm, by linarith⟩).symm))
    · have e0 := h0.1 (hall 0 (by decide))
      have e2 := h2.1 (hall 2 (by decide))
      have e3 := h3.1 (hall 3 (by decide))
      exact .inr (.inr (.inl (eq_iff.2 ⟨e2.symm, by linarith, e0.symm⟩).symm))
    · have e0 := h0.1 (hall 0 (by decide))
      have e1 := h1.1 (hall 1 (by decide))
      have e3 := h3.1 (hall 3 (by decide))
      exact .inr (.inl (eq_iff.2 ⟨by linarith, e1.symm, e0.symm⟩).symm)
    · have e0 := h0.1 (hall 0 (by decide))
      have e1 := h1.1 (hall 1 (by decide))
      have e2 := h2.1 (hall 2 (by decide))
      exact .inl (eq_iff.2 ⟨e2.symm, e1.symm, e0.symm⟩).symm
  · have d01 : (0 : Fin 4) ≠ 1 := by decide
    have d12 : (1 : Fin 4) ≠ 2 := by decide
    have d02 : (0 : Fin 4) ≠ 2 := by decide
    have d13 : (1 : Fin 4) ≠ 3 := by decide
    have d03 : (0 : Fin 4) ≠ 3 := by decide
    have d23 : (2 : Fin 4) ≠ 3 := by decide
    rintro (rfl | rfl | rfl | rfl)
    · exact mem_of_sheets d01 d12 d02 (h0.2 (by simp)) (h1.2 (by simp)) (h2.2 (by simp))
    · exact mem_of_sheets d01 d13 d03 (h0.2 (by simp)) (h1.2 (by simp)) (h3.2 (by simp))
    · exact mem_of_sheets d02 d23 d03 (h0.2 (by simp)) (h2.2 (by simp)) (h3.2 (by simp))
    · exact mem_of_sheets d12 d23 d13 (h1.2 (by simp)) (h2.2 (by simp)) (h3.2 (by simp))

/-- **The triple points of the moves.**  The number of triple points in the picture of a move
before and after it: two on one side and none on the other when a pair of them appears or cancels,
one and none when a branch point passes through a sheet, four on both sides of the tetrahedral
move, and none in the other moves. -/
theorem encard_triplePoints {t : ℝ} (ht : t ≠ 0) (T : RosemanMoveType) :
    (triplePoints T t).encard = match T with
      | .triplePair => if t < 0 then 2 else 0
      | .branchThroughSheet => if 0 < t then 1 else 0
      | .tetrahedral => 4
      | _ => 0 := by
  cases T with
  | branchBubble => simp [triplePoints_branchBubble]
  | branchSaddle => simp [triplePoints_branchSaddle]
  | doubleBubble => simp [triplePoints_doubleBubble]
  | doubleSaddle => simp [triplePoints_doubleSaddle]
  | triplePair =>
    dsimp only
    split_ifs with h
    · have hs : 0 < √(-t) := Real.sqrt_pos.2 (by linarith)
      have hset : triplePoints .triplePair t = {!₂[√(-t), 0, 0], !₂[-√(-t), 0, 0]} := by
        ext x
        have hsq : x 0 ^ 2 = -t ↔ x 0 = √(-t) ∨ x 0 = -√(-t) := by
          rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (by linarith)]
        rw [mem_triplePoints_triplePair, Set.mem_insert_iff, Set.mem_singleton_iff,
          eq_comm (a := x), eq_comm (a := x), eq_iff, eq_iff, hsq]
        constructor
        · rintro ⟨h1, h2, h0 | h0⟩
          exacts [.inl ⟨h0.symm, h1.symm, h2.symm⟩, .inr ⟨h0.symm, h1.symm, h2.symm⟩]
        · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
          exacts [⟨h1.symm, h2.symm, .inl h0.symm⟩, ⟨h1.symm, h2.symm, .inr h0.symm⟩]
      rw [hset, Set.encard_pair fun e => ?_]
      have := (eq_iff.1 e).1
      simp at this
      linarith
    · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      intro x hx
      have := (mem_triplePoints_triplePair.1 hx).2.2
      have h' : 0 < t := lt_of_le_of_ne (not_lt.1 h) ht.symm
      nlinarith [sq_nonneg (x 0)]
  | branchThroughSheet =>
    dsimp only
    split_ifs with h
    · rw [show triplePoints .branchThroughSheet t = {!₂[0, t, 0]} by
        ext x
        rw [mem_triplePoints_branchThroughSheet, and_iff_right h, Set.mem_singleton_iff],
        Set.encard_singleton]
    · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
      exact fun x hx => h (mem_triplePoints_branchThroughSheet.1 hx).1
  | tetrahedral =>
    dsimp only
    rw [show triplePoints .tetrahedral t = {!₂[0, 0, 0], !₂[t, 0, 0], !₂[0, t, 0], !₂[0, 0, t]} by
      ext x
      rw [mem_triplePoints_tetrahedral]; rfl]
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair]
    · norm_num
    · intro e
      have := (eq_iff.1 e).2.1
      simp [ht] at this
    · rintro (e | e) <;> have := (eq_iff.1 e).1 <;> simp [ht] at this
    · rintro (e | e | e)
      · have := (eq_iff.1 e).1
        simp [ht.symm] at this
      · have := (eq_iff.1 e).2.1
        simp [ht.symm] at this
      · have := (eq_iff.1 e).2.2
        simp [ht.symm] at this

/-- **The moves that involve triple points** are the creation or cancellation of a pair of them,
the passage of a branch point through a sheet, and the tetrahedral move. -/
theorem exists_triplePoints_nonempty_iff (T : RosemanMoveType) :
    (∃ t, (triplePoints T t).Nonempty) ↔
      T = .triplePair ∨ T = .branchThroughSheet ∨ T = .tetrahedral := by
  cases T with
  | branchBubble => simp [triplePoints_branchBubble]
  | branchSaddle => simp [triplePoints_branchSaddle]
  | doubleBubble => simp [triplePoints_doubleBubble]
  | doubleSaddle => simp [triplePoints_doubleSaddle]
  | triplePair => simpa using ⟨0, 0, mem_triplePoints_triplePair.2 (by simp)⟩
  | branchThroughSheet =>
    simpa using ⟨1, _, mem_triplePoints_branchThroughSheet.2 ⟨one_pos, rfl⟩⟩
  | tetrahedral => simpa using ⟨0, _, mem_triplePoints_tetrahedral.2 (.inl rfl)⟩

end Checks.BrokenSurface
