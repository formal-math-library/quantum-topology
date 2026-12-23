/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Layering

/-!
# The strands of the straight picture flip by flip

The stretches of the strands of the straight picture, given table by table, are the stretches
that reach from every flip back to the time of its lower faces and forth to that of its upper
ones, when these times lie between the flip and its neighbours at the triangle.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.after_eq_of_keeps`: a triangle that is not flipped.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.iSup_lane_eq`: the strands flip by flip.
-/

open Set CategoryTheory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip after Schedule.after_take_succ)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {T : Fin N → Ordered (Vertex n)} {l : List (Flip (Vertex n) N)}

/-- A triangle stays while no flip takes it. -/
theorem after_eq_of_keeps {i : Fin N} {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ l.length)
    (h : ∀ m (hm : m < l.length) b, j ≤ m → m < k → l[m].pair b ≠ i) :
    after T (l.take k) i = after T (l.take j) i := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [Schedule.after_take_succ hk, Flip.apply_of_ne _ _ fun b => h k hk b hjk k.lt_succ_self]
    exact ih (Nat.le_of_succ_le hk) fun m hm b h₁ h₂ => h m hm b h₁ (h₂.trans k.lt_succ_self)

/-- After a flip the triangle is that above it. -/
theorem after_eq_upper (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (m : Fin l.length) (b : Bool) {k : ℕ} (hmk : m.1 < k) (hk : k ≤ l.length)
    (h : ∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) :
    after T (l.take k) (l[m.1].pair b) = l[m.1].upper b := by
  rw [after_eq_of_keeps (Nat.succ_le_of_lt hmk) hk fun p hp b' h₁ => h p hp b' h₁,
    Schedule.after_take_succ m.2, Flip.apply_pair (hvalid m).pair_ne]

/-- Before a flip the triangle is that below it. -/
theorem after_eq_lower (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (m : Fin l.length) (b : Bool) {k : ℕ} (hkm : k ≤ m.1)
    (h : ∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) :
    after T (l.take k) (l[m.1].pair b) = l[m.1].lower b := by
  rw [← after_eq_of_keeps hkm m.2.le fun p hp b' => h p hp b']
  exact (hvalid m).eq_lower b

theorem exists_last_of_lt {F : ℕ} {P : Fin F → Prop} {k : ℕ} (h : ∃ p : Fin F, p.1 < k ∧ P p) :
    ∃ p : Fin F, (p.1 < k ∧ P p) ∧ ∀ q : Fin F, p.1 < q.1 → q.1 < k → ¬P q := by
  classical
  obtain ⟨p, hp, hmax⟩ := (Finset.univ.filter fun p : Fin F => p.1 < k ∧ P p).exists_max_image
    (fun p => p.1) (by obtain ⟨p, hp⟩ := h; exact ⟨p, by simp [hp]⟩)
  exact ⟨p, (Finset.mem_filter.1 hp).2, fun q h₁ h₂ hq =>
    (hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂, hq⟩)).not_gt h₁⟩

variable {C : Type u} [Category.{v} C]

theorem mem_lane_fst {c : ℝ → Fin n → ℂ} {t : Ordered (Vertex n)} {I : Set ℝ} {X : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (lane c t I X).1 ↔ ∃ s ∈ I, z ∈ (lane c t {s} X).1 := by
  simp [lane, curveFigureOn]

theorem lane_snd (c : ℝ → Fin n → ℂ) (t : Ordered (Vertex n)) (I : Set ℝ) (X : C) :
    (lane c t I X).2 = ∅ := rfl

/-- **The strands flip by flip.** -/
theorem iSup_lane_eq (c : ℝ → Fin n → ℂ) (lo hi : Fin l.length → Bool → ℝ)
    (loCol hiCol : Fin l.length → Bool → C) (col : ℕ → Fin N → C)
    (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))
    (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
    (hlo : ∀ (m : Fin l.length) b, lo m b ∈ Icc (0 : ℝ) ((m : ℕ) / l.length))
    (hhi : ∀ (m : Fin l.length) b, hi m b ∈ Icc ((((m : ℕ) : ℝ) + 1) / l.length) 1)
    (hstart : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) → lo m b = 0)
    (hend : ∀ (m : Fin l.length) b,
      (∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) → hi m b = 1)
    (hnext : ∀ (m m' : Fin l.length) b b', m.1 < m'.1 → l[m'.1].pair b' = l[m.1].pair b →
      (∀ p (hp : p < l.length) b'', m.1 < p → p < m'.1 → l[p].pair b'' ≠ l[m.1].pair b) →
      hi m b = lo m' b')
    (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
      (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
      loCol m b = col k (l[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
      (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
      hiCol m b = col k (l[m.1].pair b)) :
    (⨆ (k : Fin (l.length + 1)) (i : Fin N),
        lane c (after T (l.take k) i) (laneSpan l k i) (col k i)) =
      (⨆ (m : Fin l.length) (b : Bool), lane c (l[m.1].lower b)
          (Icc (lo m b) (((m : ℕ) + 1 / 2 - MoveBall.rate / 12) / l.length)) (loCol m b)) ⊔
        ⨆ (m : Fin l.length) (b : Bool), lane c (l[m.1].upper b)
          (Icc (((m : ℕ) + 1 / 2 + MoveBall.rate / 12) / l.length) (hi m b)) (hiCol m b) := by
  have hr : (0 : ℝ) < MoveBall.rate / 12 ∧ MoveBall.rate / 12 < 1 / 2 := by
    norm_num [MoveBall.rate]
  set r := MoveBall.rate / 12 with hrd
  refine Prod.ext (Set.ext fun z => ?_) (by simp only [Prod.snd_sup, Prod.snd_iSup, lane_snd, Set.union_empty, sup_eq_union, iSup_eq_iUnion, iUnion_empty])
  simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion]
  constructor
  · rintro ⟨k, i, hz⟩
    obtain ⟨s, ⟨⟨hs0, hs1⟩, hslo, hshi⟩, hz⟩ := mem_lane_fst.1 hz
    rw [← hrd] at hslo hshi
    obtain ⟨m₀, b₀, hm₀⟩ := hcover i
    have hFpos : (0 : ℝ) < l.length := Nat.cast_pos.2 m₀.pos
    rw [div_le_iff₀ hFpos] at hslo
    rw [le_div_iff₀ hFpos] at hshi
    by_cases hnx : ∃ m : ℕ, k.1 ≤ m ∧ ∃ (hm : m < l.length) (b : Bool), l[m].pair b = i
    · obtain ⟨m, ⟨hkm, hm, b, hb⟩, hmin⟩ := Nat.findX hnx
      have hkeep : ∀ p (hp : p < l.length) b', k.1 ≤ p → p < m → l[p].pair b' ≠ i :=
        fun p hp b' h₁ h₂ e => hmin p h₂ ⟨h₁, hp, b', e⟩
      have htab : after T (l.take k.1) i = l[m].lower b := by
        rw [← hb]
        exact after_eq_lower hvalid ⟨m, hm⟩ b hkm fun p hp b' h₁ h₂ => hb ▸ hkeep p hp b' h₁ h₂
      have hX : loCol ⟨m, hm⟩ b = col k.1 i := by
        rw [hloCol k.1 ⟨m, hm⟩ b hkm fun p hp b' h₁ h₂ => hb ▸ hkeep p hp b' h₁ h₂, ← hb]
      by_cases hle : lo ⟨m, hm⟩ b ≤ s
      · refine Or.inl ⟨⟨m, hm⟩, b, mem_lane_fst.2 ⟨s, ⟨hle, ?_⟩, ?_⟩⟩
        · rw [le_div_iff₀ hFpos]
          refine hshi.trans ?_
          rcases hkm.eq_or_lt with rfl | hlt
          · rw [if_pos ⟨hm, b, hb⟩]
          · have : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast hlt
            split_ifs <;> linarith
        · rw [← htab, hX]
          exact hz
      · by_cases hpv : ∃ p : Fin l.length, p.1 < k.1 ∧ ∃ b', l[p.1].pair b' = i
        · obtain ⟨p, ⟨hpk, b', hb'⟩, hmax⟩ := exists_last_of_lt hpv
          have hkp : ∀ q (hq : q < l.length) b'', p.1 < q → q < k.1 → l[q].pair b'' ≠ i :=
            fun q hq b'' h₁ h₂ e => hmax ⟨q, hq⟩ h₁ h₂ ⟨b'', e⟩
          refine Or.inr ⟨p, b', mem_lane_fst.2 ⟨s, ⟨?_, ?_⟩, ?_⟩⟩
          · rw [div_le_iff₀ hFpos]
            refine le_trans ?_ hslo
            rcases (Nat.succ_le_of_lt hpk).eq_or_lt with he | hlt
            · rw [if_pos ⟨by omega, b', by omega, by simp [← he, hb']⟩, ← he]
              push_cast
              linarith
            · have : (p.1 : ℝ) + 2 ≤ k.1 := by exact_mod_cast hlt
              split_ifs <;> linarith
          · rw [hnext p ⟨m, hm⟩ b' b (hpk.trans_le hkm) (hb.trans hb'.symm) fun q hq b'' h₁ h₂ =>
              hb' ▸ (lt_or_ge q k.1).elim (hkp q hq b'' h₁) fun h => hkeep q hq b'' h h₂]
            exact (not_le.1 hle).le
          · rw [hhiCol k.1 p b' hpk (Nat.lt_succ_iff.1 k.2) fun q hq b'' h₁ h₂ =>
              hb' ▸ hkp q hq b'' h₁ h₂, hb', ← after_eq_upper hvalid p b' hpk (Nat.lt_succ_iff.1 k.2)
            fun q hq b'' h₁ h₂ => hb' ▸ hkp q hq b'' h₁ h₂, hb']
            exact hz
        · refine absurd (?_ : lo ⟨m, hm⟩ b ≤ s) hle
          rw [hstart ⟨m, hm⟩ b fun q hq b'' h₁ e => (lt_or_ge q k.1).elim
            (fun h => hpv ⟨⟨q, hq⟩, h, b'', e.trans hb⟩)
            (fun h => hkeep q hq b'' h h₁ (e.trans hb))]
          exact hs0
    · have hkeep : ∀ q (hq : q < l.length) b'', k.1 ≤ q → l[q].pair b'' ≠ i :=
        fun q hq b'' h e => hnx ⟨q, h, hq, b'', e⟩
      have hpv : ∃ p : Fin l.length, p.1 < k.1 ∧ ∃ b', l[p.1].pair b' = i :=
        ⟨m₀, not_le.1 fun h => hkeep m₀ m₀.2 b₀ h hm₀, b₀, hm₀⟩
      obtain ⟨p, ⟨hpk, b', hb'⟩, hmax⟩ := exists_last_of_lt hpv
      have hkp : ∀ q (hq : q < l.length) b'', p.1 < q → q < k.1 → l[q].pair b'' ≠ i :=
        fun q hq b'' h₁ h₂ e => hmax ⟨q, hq⟩ h₁ h₂ ⟨b'', e⟩
      refine Or.inr ⟨p, b', mem_lane_fst.2 ⟨s, ⟨?_, ?_⟩, ?_⟩⟩
      · rw [div_le_iff₀ hFpos]
        refine le_trans ?_ hslo
        rcases (Nat.succ_le_of_lt hpk).eq_or_lt with he | hlt
        · rw [if_pos ⟨by omega, b', by omega, by simp [← he, hb']⟩, ← he]
          push_cast
          linarith
        · have : (p.1 : ℝ) + 2 ≤ k.1 := by exact_mod_cast hlt
          split_ifs <;> linarith
      · rw [hend p b' fun q hq b'' h₁ => hb' ▸
          (lt_or_ge q k.1).elim (hkp q hq b'' h₁) (hkeep q hq b'')]
        exact hs1
      · rw [hhiCol k.1 p b' hpk (Nat.lt_succ_iff.1 k.2) fun q hq b'' h₁ h₂ =>
          hb' ▸ hkp q hq b'' h₁ h₂, hb', ← after_eq_upper hvalid p b' hpk (Nat.lt_succ_iff.1 k.2)
            fun q hq b'' h₁ h₂ => hb' ▸ hkp q hq b'' h₁ h₂, hb']
        exact hz
  · rintro (⟨m, b, hz⟩ | ⟨m, b, hz⟩) <;> obtain ⟨s, ⟨h₀, h₁⟩, hz⟩ := mem_lane_fst.1 hz <;>
      have hFpos : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
    · -- the table of the time is between the flip before and this one
      have hE : s * l.length ≤ (m : ℕ) + 1 / 2 - r := (le_div_iff₀ hFpos).1 h₁
      have hs0 : 0 ≤ s := (hlo m b).1.trans h₀
      set k := ⌊s * l.length + 1 / 2⌋₊ with hk
      have hk₁ : (k : ℝ) ≤ s * l.length + 1 / 2 := Nat.floor_le (by positivity)
      have hk₂ : s * l.length + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
      have hkm : k ≤ m.1 := Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).1 (by push_cast; linarith))
      have hkF : k < l.length + 1 := by omega
      have hkeep : ∀ p (hp : p < l.length) b', k ≤ p → p < m.1 →
          l[p].pair b' ≠ l[m.1].pair b := fun p hp b' hkp hpm e => by
        obtain ⟨q, ⟨hqm, b'', hq⟩, hmax⟩ := exists_last_of_lt
          (P := fun q : Fin l.length => ∃ b'', l[q.1].pair b'' = l[m.1].pair b)
          (k := m.1) ⟨⟨p, hp⟩, hpm, b', e⟩
        have hpq : p ≤ q.1 := not_lt.1 fun h => hmax ⟨p, hp⟩ h hpm ⟨b', e⟩
        have hL : (((q : ℕ) : ℝ) + 1) / l.length ≤ lo m b :=
          hnext q m b'' b hqm hq.symm (fun p hp b₂ h h' e₂ =>
            hmax ⟨p, hp⟩ h h' ⟨b₂, e₂.trans hq⟩) ▸ (hhi q b'').1
        have := (div_le_iff₀ hFpos).1 (hL.trans h₀)
        have : (k : ℝ) ≤ q.1 := Nat.cast_le.2 (hkp.trans hpq)
        linarith
      have hs1 : s ≤ 1 := by
        have : ((m : ℕ) : ℝ) + 1 ≤ l.length := by exact_mod_cast m.2
        nlinarith
      refine ⟨⟨k, hkF⟩, l[m.1].pair b, mem_lane_fst.2 ⟨s, ⟨⟨hs0, hs1⟩, ?_, ?_⟩, ?_⟩⟩
      · simp only [← hrd]
        rw [div_le_iff₀ hFpos]
        split_ifs with hpv
        · obtain ⟨hq, b', hk0, hb'⟩ := hpv
          have hqm : k - 1 < m.1 := by omega
          have hL := hnext ⟨k - 1, hq⟩ m b' b hqm hb'.symm (fun p hp b₂ h h' e₂ =>
            hkeep p hp b₂ (by simp only [] at h; omega) h' (e₂.trans hb')) ▸ (hhi ⟨k - 1, hq⟩ b').1
          have := (div_le_iff₀ hFpos).1 (hL.trans h₀)
          push_cast [Nat.cast_sub hk0] at this
          linarith
        · linarith
      · simp only [← hrd]
        rw [le_div_iff₀ hFpos]
        split_ifs with hpv
        · obtain ⟨hq, b', hb'⟩ := hpv
          have : (k : ℝ) = m.1 := by
            congr 1
            exact hkm.antisymm (not_lt.1 fun h => hkeep k hq b' le_rfl h hb')
          linarith
        · linarith
      · rw [after_eq_lower hvalid m b hkm hkeep, ← hloCol k m b hkm hkeep]
        exact hz
    · -- the table of the time is between this flip and the next one
      have hE : ((m : ℕ) : ℝ) + 1 / 2 + r ≤ s * l.length := (div_le_iff₀ hFpos).1 h₀
      have hs1 : s ≤ 1 := h₁.trans (hhi m b).2
      have hs0 : 0 ≤ s := by
        by_contra h
        nlinarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
      set k := min ⌊s * l.length + 1 / 2⌋₊ l.length with hk
      have hk₁ : (k : ℝ) ≤ s * l.length + 1 / 2 :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
      have hk₂ : s * l.length ≤ k + 1 / 2 := by
        rcases le_total ⌊s * l.length + 1 / 2⌋₊ l.length with h | h
        · rw [hk, min_eq_left h]
          linarith [Nat.lt_floor_add_one (s * l.length + 1 / 2 : ℝ)]
        · rw [hk, min_eq_right h]
          nlinarith
      have hmk : m.1 < k := Nat.cast_lt (α := ℝ).1 (by linarith)
      have hkF : k ≤ l.length := min_le_right _ _
      have hkeep : ∀ p (hp : p < l.length) b', m.1 < p → p < k →
          l[p].pair b' ≠ l[m.1].pair b := fun p hp b' hmp hpk e => by
        classical
        obtain ⟨q, ⟨hmq, hq, b'', hb''⟩, hmin⟩ := Nat.findX (p := fun q =>
          m.1 < q ∧ ∃ (hq : q < l.length) (b'' : Bool), l[q].pair b'' = l[m.1].pair b)
          ⟨p, hmp, hp, b', e⟩
        have hqp : q ≤ p := not_lt.1 fun h => hmin p h ⟨hmp, hp, b', e⟩
        have hH : hi m b ≤ (q : ℝ) / l.length :=
          (hnext m ⟨q, hq⟩ b b'' hmq hb'' fun p hp b₂ h h' e₂ =>
            hmin p h' ⟨h, hp, b₂, e₂⟩).trans_le (hlo ⟨q, hq⟩ b'').2
        have := (le_div_iff₀ hFpos).1 (h₁.trans hH)
        have : (q : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (hqp.trans_lt hpk)
        linarith
      refine ⟨⟨k, Nat.lt_succ_iff.2 hkF⟩, l[m.1].pair b,
        mem_lane_fst.2 ⟨s, ⟨⟨hs0, hs1⟩, ?_, ?_⟩, ?_⟩⟩
      · simp only [← hrd]
        rw [div_le_iff₀ hFpos]
        split_ifs with hpv
        · obtain ⟨hq, b', hk0, hb'⟩ := hpv
          have : (m.1 : ℝ) + 1 = k := by
            have : m.1 = k - 1 := le_antisymm (by omega)
              (not_lt.1 fun h => hkeep (k - 1) hq b' h (by omega) hb')
            exact_mod_cast (show m.1 + 1 = k by omega)
          linarith
        · linarith
      · simp only [← hrd]
        rw [le_div_iff₀ hFpos]
        split_ifs with hpv
        · obtain ⟨hq, b', hb'⟩ := hpv
          have hH : hi m b ≤ (k : ℝ) / l.length :=
            (hnext m ⟨k, hq⟩ b b' hmk hb' hkeep).trans_le (hlo ⟨k, hq⟩ b').2
          have := (le_div_iff₀ hFpos).1 (h₁.trans hH)
          linarith
        · linarith
      · rw [after_eq_upper hvalid m b hmk hkF hkeep, ← hhiCol k m b hmk hkF hkeep]
        exact hz

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
