/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StraightApart

/-!
# The faces along a triangle

At a time a triangle of a table is shown by the curve of one face: of the lower face of the next
flip at it, or of the upper face of the last one, as the time is after or before their join.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.IsFaceOf`: a face along a triangle of a table.

## Main results

* `Cell.exists_isFaceOf`, `Cell.exists_isFaceOf_of_mem`: the faces at a time.
* `Cell.IsFaceOf.after_eq`, `Cell.IsFaceOf.obj_eq`: their triangles, directions and colours.
* `Cell.IsFaceOf.mem_laneSpan`: the times of such a face are those of the strand.
-/

open Set RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule after)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)

universe u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {l : List (Flip (Vertex n) N)}
  {T : Fin N → Ordered (Vertex n)}

/-- **A face along the triangle `i` of the table after `k` flips**: lower at the next flip at it or
upper at the last. -/
def IsFaceOf (l : List (Flip (Vertex n) N)) (k : ℕ) (i : Fin N) (a : Fin l.length × Fin 4) :
    Prop :=
  ∃ b, l[a.1.1].pair b = i ∧
    ((a.2 = lowerFace l[a.1.1].order b ∧ k ≤ a.1.1 ∧
        ∀ p (hp : p < l.length) b', k ≤ p → p < a.1.1 → l[p].pair b' ≠ i) ∨
      (a.2 = upperFace l[a.1.1].order b ∧ a.1.1 < k ∧
        ∀ p (hp : p < l.length) b', a.1.1 < p → p < k → l[p].pair b' ≠ i))

theorem mem_laneTimes_lower {ε : ℝ} {m : Fin l.length} {b : Bool} {s : ℝ} :
    s ∈ laneTimes l ε (m, lowerFace l[m.1].order b) ↔
      faceLevel l ε (m, lowerFace l[m.1].order b) ≤ s ∧
        (l.length : ℝ) * s ≤ m.1 + 1 / 2 - MoveBall.rate / 12 := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  simp [laneTimes, windowEdge, sense_lowerFace, le_div_iff₀ hF, mul_comm s, and_comm]

theorem mem_laneTimes_upper {ε : ℝ} {m : Fin l.length} {b : Bool} {s : ℝ} :
    s ∈ laneTimes l ε (m, upperFace l[m.1].order b) ↔
      (m.1 : ℝ) + 1 / 2 + MoveBall.rate / 12 ≤ l.length * s ∧
        s ≤ faceLevel l ε (m, upperFace l[m.1].order b) := by
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  simp [laneTimes, windowEdge, sense_upperFace, div_le_iff₀ hF, mul_comm s]

/-- The times of the strand of a face are those from its level to the edge of its window. -/
theorem laneTimes_eq_faceSpan (ε : ℝ) (a : Fin l.length × Fin 4) :
    laneTimes l ε a = faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l ε a) := by
  ext s
  rcases sense_eq_or l[a.1.1] a.2 with h | h <;>
    simp [laneTimes, faceSpan, h, show (-1 : ℝ) ≠ 1 by norm_num, and_comm]

section Schedule

variable (hr : Schedule W T l) {k : ℕ} (hk : k ≤ l.length)

include hr hk

/-- **Its triangle and direction** are those of the table. -/
theorem IsFaceOf.after_eq {i : Fin N} {a : Fin l.length × Fin 4} (h : IsFaceOf l k i a) :
    (after T (l.take k) i).1 = faceCorners l[a.1.1] a.2 ∧
      (decide (sense l[a.1.1] a.2 = 1) == leaves l[a.1.1] a.2) =
        !(after T (l.take k) i).2 := by
  obtain ⟨b, rfl, ⟨e, hkm, hne⟩ | ⟨e, hmk, hne⟩⟩ := h <;> rw [e]
  · rw [after_eq_lower (valid_flip hr) a.1 b hkm hne]
    refine ⟨rfl, ?_⟩
    have h := outward_lower (l := l) a.1 b
    rw [sense_lowerFace] at h ⊢
    revert h
    cases leaves l[a.1.1] (lowerFace l[a.1.1].order b) <;> cases (l[a.1.1].lower b).2 <;>
      norm_num [outward]
  · rw [after_eq_upper (valid_flip hr) a.1 b hmk hk hne]
    refine ⟨rfl, ?_⟩
    have h := outward_upper (l := l) a.1 b
    rw [sense_upperFace] at h ⊢
    revert h
    cases leaves l[a.1.1] (upperFace l[a.1.1].order b) <;> cases (l[a.1.1].upper b).2 <;>
      norm_num [outward]

omit hr in
/-- **Its colour** is that of the triangle. -/
theorem IsFaceOf.obj_eq {C : Type u} (col : ℕ → Fin N → C) (obj : Fin l.length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
      (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (lowerFace l[m.1].order b) = col k (l[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
      (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
      obj m (upperFace l[m.1].order b) = col k (l[m.1].pair b))
    {i : Fin N} {a : Fin l.length × Fin 4} (h : IsFaceOf l k i a) : obj a.1 a.2 = col k i := by
  obtain ⟨b, rfl, ⟨e, hkm, hne⟩ | ⟨e, hmk, hne⟩⟩ := h <;> rw [e]
  · exact hloCol k a.1 b hkm hne
  · exact hhiCol k a.1 b hmk hk hne

omit hk in
/-- **The face of a triangle at a time** that is short of the windows of the flips at it. -/
theorem exists_isFaceOf (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    {ε s : ℝ} (hs : s ∈ Icc ε (1 - ε)) {i : Fin N}
    (hlow : ∀ p (hp : p < l.length) b, p < k → l[p].pair b = i →
      (p : ℝ) + 1 / 2 + MoveBall.rate / 12 ≤ l.length * s)
    (hhigh : ∀ p (hp : p < l.length) b, k ≤ p → l[p].pair b = i →
      (l.length : ℝ) * s ≤ p + 1 / 2 - MoveBall.rate / 12) :
    ∃ a, IsFaceOf l k i a ∧ s ∈ laneTimes l ε a := by
  classical
  have hvalid := valid_flip hr
  obtain ⟨m₀, b₀, hm₀⟩ := hcover i
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m₀.pos
  by_cases hnx : ∃ q : ℕ, k ≤ q ∧ ∃ (hq : q < l.length) (b : Bool), l[q].pair b = i
  · obtain ⟨q, ⟨hkq, hq, b, hb⟩, hmin⟩ := Nat.findX hnx
    have hkeep : ∀ p (hp : p < l.length) b', k ≤ p → p < q → l[p].pair b' ≠ i :=
      fun p hp b' h₁ h₂ e => hmin p h₂ ⟨h₁, hp, b', e⟩
    have hE := hhigh q hq b hkq hb
    rcases partner_lowerFace hvalid ⟨q, hq⟩ b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
    · refine ⟨(⟨q, hq⟩, lowerFace l[q].order b), ⟨b, hb, Or.inl ⟨rfl, hkq, hkeep⟩⟩, ?_⟩
      refine mem_laneTimes_lower.2 ⟨?_, hE⟩
      simp only [faceLevel, h, Option.elim, sense_lowerFace, if_true]
      exact hs.1
    · obtain ⟨e₁, e₂⟩ := hn.faceLevel_eq hvalid ε
      rcases le_total (((p.1 : ℝ) + 1) / l.length) s with hle | hle
      · refine ⟨(⟨q, hq⟩, lowerFace l[q].order b), ⟨b, hb, Or.inl ⟨rfl, hkq, hkeep⟩⟩, ?_⟩
        exact mem_laneTimes_lower.2 ⟨e₂.trans_le hle, hE⟩
      · have hpi : l[p.1].pair b' = i := hn.2.1.symm.trans hb
        have hpk : p.1 < k := not_le.1 fun h => hkeep p.1 p.2 b' h hn.1 hpi
        refine ⟨(p, upperFace l[p.1].order b'), ⟨b', hpi, Or.inr ⟨rfl, hpk, fun x hx b'' h₁ h₂ e =>
          hn.2.2 x hx b'' h₁ (h₂.trans_le hkq) (e.trans hpi.symm)⟩⟩, ?_⟩
        exact mem_laneTimes_upper.2 ⟨hlow p.1 p.2 b' hpk hpi, hle.trans_eq e₁.symm⟩
  · have hkeep : ∀ p (hp : p < l.length) b', k ≤ p → l[p].pair b' ≠ i :=
      fun p hp b' h e => hnx ⟨p, h, hp, b', e⟩
    obtain ⟨p, ⟨hpk, b', hpi⟩, hmax⟩ := exists_last_of_lt
      (P := fun p : Fin l.length => ∃ b', l[p.1].pair b' = i) (k := k)
      ⟨m₀, not_le.1 fun h => hkeep m₀ m₀.2 b₀ h hm₀, b₀, hm₀⟩
    refine ⟨(p, upperFace l[p.1].order b'), ⟨b', hpi, Or.inr ⟨rfl, hpk, fun x hx b'' h₁ h₂ e =>
      hmax ⟨x, hx⟩ h₁ h₂ ⟨b'', e⟩⟩⟩, ?_⟩
    rcases partner_upperFace hvalid p b' with ⟨h, -⟩ | ⟨q, b'', hn, -⟩
    · refine mem_laneTimes_upper.2 ⟨hlow p.1 p.2 b' hpk hpi, ?_⟩
      simp only [faceLevel, h, Option.elim, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num,
        if_false]
      exact hs.2
    · exact ((lt_or_ge q.1 k).elim (fun h => hmax q hn.1 h ⟨b'', hn.2.1.trans hpi⟩)
        (fun h => hkeep q.1 q.2 b'' h (hn.2.1.trans hpi))).elim

variable {ε : ℝ} (hε : 0 ≤ ε)

include hε

omit hk in
/-- **A face at a time is along a triangle of a table next to it.** -/
theorem exists_isFaceOf_of_mem {s : ℝ} {a : Fin l.length × Fin 4} (hs : s ∈ laneTimes l ε a)
    (h₀ : (k : ℝ) - 1 < l.length * s) (h₁ : (l.length : ℝ) * s < k + 1)
    (hlow : sense l[a.1.1] a.2 = 1 → k ≤ a.1.1) (hupp : sense l[a.1.1] a.2 = -1 → a.1.1 < k) :
    ∃ i, IsFaceOf l k i a := by
  obtain ⟨m, j⟩ := a
  simp only at hs hlow hupp
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨l[m.1].pair b, b, rfl,
      Or.inl ⟨rfl, hlow (sense_lowerFace _ b), fun x hx b' h h' e => ?_⟩⟩
    refine (lowerLane_facts hr hε hs).2.2 x hx h' ?_ b' e
    have : (k : ℝ) ≤ x := Nat.cast_le.2 h
    linarith
  · refine ⟨l[m.1].pair b, b, rfl,
      Or.inr ⟨rfl, hupp (sense_upperFace _ b), fun x hx b' h h' e => ?_⟩⟩
    refine (upperLane_facts hr hε hs).2.2 x hx h ?_ b' e
    have : (x : ℝ) + 1 ≤ k := by exact_mod_cast h'
    linarith

omit hk in
/-- A face at a time past the beginning of another flip leaves this one alone. -/
theorem IsFaceOf.pair_ne {s : ℝ} {i : Fin N} {a : Fin l.length × Fin 4} (h : IsFaceOf l k i a)
    (hs : s ∈ laneTimes l ε a) (hks : (k : ℝ) < l.length * s) (hne : a.1.1 ≠ k)
    (hkF : k < l.length) (b' : Bool) : l[k].pair b' ≠ i := by
  obtain ⟨b, rfl, ⟨-, hkm, hkeep⟩ | ⟨e, hmk, -⟩⟩ := h
  · exact hkeep k hkF b' le_rfl (lt_of_le_of_ne hkm hne.symm)
  · rw [show a = (a.1, upperFace l[a.1.1].order b) from Prod.ext rfl e] at hs
    exact (upperLane_facts hr hε hs).2.2 k hkF hmk hks b'

omit hk in
/-- **The times of a face along a triangle are times of its strand.** -/
theorem IsFaceOf.mem_laneSpan {s : ℝ} {i : Fin N} {a : Fin l.length × Fin 4}
    (h : IsFaceOf l k i a) (hs : s ∈ laneTimes l ε a) (h01 : s ∈ Icc (0 : ℝ) 1)
    (h₀ : (k : ℝ) - 1 / 2 ≤ l.length * s) (h₁ : (l.length : ℝ) * s ≤ k + 1 / 2) :
    s ∈ laneSpan l k i := by
  classical
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 a.1.pos
  have hr₀ : MoveBall.rate / 12 < 1 / 2 := by norm_num [MoveBall.rate]
  obtain ⟨b, rfl, hcase⟩ := h
  refine ⟨h01, ?_, ?_⟩ <;> simp only [div_le_iff₀ hF, le_div_iff₀ hF] <;> split_ifs with hc <;>
    try linarith
  · obtain ⟨hq, b', hk0, e⟩ := hc
    rcases hcase with ⟨ej, hkm, -⟩ | ⟨ej, hmk, hkeep⟩
    · rw [show a = (a.1, lowerFace l[a.1.1].order b) from Prod.ext rfl ej] at hs
      have hge : ((k - 1 : ℕ) : ℝ) + 1 ≤ l.length * s := not_lt.1 fun hlt =>
        (lowerLane_facts hr hε hs).2.2 _ hq (by omega) hlt b' e
      rw [Nat.cast_sub hk0] at hge
      push_cast at hge
      linarith
    · rw [show a = (a.1, upperFace l[a.1.1].order b) from Prod.ext rfl ej] at hs
      have : a.1.1 = k - 1 :=
        le_antisymm (by omega) (not_lt.1 fun hlt => hkeep _ hq b' hlt (by omega) e)
      have : (k : ℝ) = a.1.1 + 1 := by exact_mod_cast (show k = a.1.1 + 1 by omega)
      linarith [(mem_laneTimes_upper.1 hs).1]
  · obtain ⟨hq, b', e⟩ := hc
    rcases hcase with ⟨ej, hkm, hkeep⟩ | ⟨ej, hmk, -⟩
    · rw [show a = (a.1, lowerFace l[a.1.1].order b) from Prod.ext rfl ej] at hs
      have : (k : ℝ) = a.1.1 := by
        exact_mod_cast hkm.antisymm (not_lt.1 fun hlt => hkeep k hq b' le_rfl hlt e)
      linarith [(mem_laneTimes_lower.1 hs).2]
    · rw [show a = (a.1, upperFace l[a.1.1].order b) from Prod.ext rfl ej] at hs
      have hle : (l.length : ℝ) * s ≤ k := not_lt.1 fun hlt =>
        (upperLane_facts hr hε hs).2.2 k hq hmk hlt b' e
      linarith

end Schedule

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
