/-
Colourings by reflections and one central mark.
-/
import Canon.Bridge.Proofs.Montesinos.Invariance
import Canon.Bridge.Proofs.Montesinos.Small.Dihedral
import Canon.Bridge.Proofs.Montesinos.TangleMontesinos
import Canon.Knot.MontesinosLink

/-!
# Colourings by reflections and a central mark

In the product of the dihedral group of order `2n` with the group of two elements take the
reflections and the central element that is the mark.  For `n ≥ 3` a colouring of a row of three
tangles by these involutions that generates the group marks one of the three gaps, gives the
other two gaps reflections, and the tangle between these two has a denominator divisible by `n`.
A row of a tangle of denominator `n` and two of even denominators has such a colouring.  So `n`
is read from the link.

## Main definitions

* `Montesinos.MarkedGroup`, `Montesinos.markedClass`, `Montesinos.IsMarked`

## Main results

* `Montesinos.exists_marked_gap`
* `Montesinos.exists_generating_colouring`
* `Montesinos.dvd_den_of_reidemeisterEquiv`
-/

noncomputable section

namespace Montesinos

open DihedralGroup (r sr)
open Canon (InvolutionClass)
open Diagram (IsMontesinosTuple montesinosOfRat)

/-- A dihedral group times a mark. -/
abbrev MarkedGroup (n : ℕ) := DihedralGroup n × Multiplicative (ZMod 2)

variable {n : ℕ}

/-- The central mark. -/
def mark : MarkedGroup n := (1, Multiplicative.ofAdd 1)

/-- The colours that carry the mark. -/
def IsMarked (x : MarkedGroup n) : Prop := x.2 ≠ 1

theorem isMarked_conj (g x : MarkedGroup n) : IsMarked (g * x * g⁻¹) ↔ IsMarked x := by
  simp [IsMarked, mul_comm g.2]

theorem isMarked_mark : IsMarked (mark (n := n)) :=
  (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)

theorem not_isMarked_sr (i : ZMod n) : ¬IsMarked ((sr i, 1) : MarkedGroup n) := by
  simp [IsMarked]

/-- The reflections and the mark. -/
def markedClass (n : ℕ) : InvolutionClass (MarkedGroup n) where
  carrier := {x | (∃ i, x = (sr i, 1)) ∨ x = mark}
  mul_self := by
    rintro _ (⟨i, rfl⟩ | rfl)
    · simp [Prod.ext_iff]
    · exact Prod.ext (one_mul 1)
        (by decide : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1)
  ne_one := by
    rintro _ (⟨i, rfl⟩ | rfl) h
    · exact (Dihedral.reflections n).ne_one _ ⟨i, rfl⟩ (congrArg Prod.fst h)
    · exact isMarked_mark (congrArg Prod.snd h)
  conj_mem := by
    rintro x (⟨i, rfl⟩ | rfl) g
    · obtain ⟨j, hj⟩ := (Dihedral.reflections n).conj_mem _ ⟨i, rfl⟩ g.1
      exact Or.inl ⟨j, Prod.ext hj.symm (by simp)⟩
    · exact Or.inr (Prod.ext (by simp [mark]) (by simp [mark, mul_comm g.2]))

theorem exists_of_mem {x : MarkedGroup n} (hx : x ∈ (markedClass n).carrier)
    (h : ¬IsMarked x) : ∃ i, x = (sr i, 1) :=
  hx.resolve_right fun e => h (e ▸ isMarked_mark)

theorem eq_mark_of_mem {x : MarkedGroup n} (hx : x ∈ (markedClass n).carrier)
    (h : IsMarked x) : x = mark :=
  hx.resolve_left fun ⟨i, e⟩ => not_isMarked_sr i (e ▸ h)

/-- Generators whose first parts are `1`, `sr a` or `sr b` make `b - a` a unit. -/
theorem exists_mul_eq_one {S : Set (MarkedGroup n)} (hS : Subgroup.closure S = ⊤) {a b : ZMod n}
    (h : ∀ x ∈ S, x.1 = 1 ∨ x.1 = sr a ∨ x.1 = sr b) : ∃ m : ℤ, (m : ZMod n) * (b - a) = 1 := by
  suffices key : ∀ x ∈ Subgroup.closure S, ∃ m : ℤ,
      x.1 = r ((m : ZMod n) * (b - a)) ∨ x.1 = sr (a + (m : ZMod n) * (b - a)) by
    obtain ⟨m, hm | hm⟩ := key (r 1, 1) (hS ▸ Subgroup.mem_top _)
    · exact ⟨m, (DihedralGroup.r.inj hm).symm⟩
    · cases hm
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases h y hy with h' | h' | h'
    · exact ⟨0, Or.inl (by simp [h'])⟩
    · exact ⟨0, Or.inr (by simp [h'])⟩
    · exact ⟨1, Or.inr (by simp [h'])⟩
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨k, hk | hk⟩ := hy <;> obtain ⟨m, hm | hm⟩ := hz
    · exact ⟨k + m, Or.inl (by simp [hk, hm]; ring)⟩
    · exact ⟨m - k, Or.inr (by simp [hk, hm]; ring)⟩
    · exact ⟨k + m, Or.inr (by simp [hk, hm]; ring)⟩
    · exact ⟨m - k, Or.inl (by simp [hk, hm]; ring)⟩
  | inv y _ hy =>
    obtain ⟨k, hk | hk⟩ := hy
    · exact ⟨-k, Or.inl (by simp [hk])⟩
    · exact ⟨k, Or.inr (by simp [hk])⟩

/-- In a generating triple of colours one gap is marked and the opposite tangle has denominator
divisible by `n`. -/
theorem exists_marked_gap (hn : 3 ≤ n) {e : ℤ} {l : List ℚ} {t : ℕ → MarkedGroup n}
    {h : MarkedGroup n} (hl : l.length = 3) (ht : IsMontesinosTuple (markedClass n) e l t h)
    (hgen : Subgroup.closure {x | ∃ j < 3, x = t j ∨ x = t j * h} = ⊤) :
    h = 1 ∧ ∃ j < 3, t j = mark ∧ (∀ i < 3, i ≠ j → ¬IsMarked (t i)) ∧
      ∀ hj : (j + 1) % 3 < l.length, n ∣ (l[(j + 1) % 3]'hj).den := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hm : ∀ j < 3, t j ∈ (markedClass n).carrier ∧ t j * h ∈ (markedClass n).carrier :=
    fun j hj => ht.mem j (by omega)
  have one : ∀ a, (∀ x ∈ {x | ∃ j < 3, x = t j ∨ x = t j * h}, x.1 = 1 ∨ x.1 = sr a) → False :=
    fun a ha => by
      obtain ⟨m, hm'⟩ := exists_mul_eq_one hgen (a := a) (b := a)
        fun x hx => (ha x hx).imp_right Or.inl
      rw [sub_self, mul_zero] at hm'
      exact zero_ne_one hm'
  -- the ends of one tangle are both marked or both reflections
  have htype : ∀ j < 3, IsMarked (t j) ↔ IsMarked (t j * h) := by
    intro j hj
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, h.1 = sr a ∧ IsMarked h := by
      have hh : h = t j * (t j * h) := by
        rw [← mul_assoc, (markedClass n).mul_self _ (hm j hj).1, one_mul]
      by_cases hmk : IsMarked (t j)
      · obtain ⟨b, hb⟩ := exists_of_mem (hm j hj).2 fun hx => hne (iff_of_true hmk hx)
        rw [hb, eq_mark_of_mem (hm j hj).1 hmk] at hh
        exact ⟨b, by simp [hh, mark], hh ▸ by simp [IsMarked, mark]⟩
      · obtain ⟨b, hb⟩ := exists_of_mem (hm j hj).1 hmk
        have h2 : IsMarked (t j * h) := by
          by_contra hx
          exact hne (iff_of_false hmk hx)
        rw [eq_mark_of_mem (hm j hj).2 h2, hb] at hh
        exact ⟨b, by simp [hh, mark], hh ▸ by simp [IsMarked, mark]⟩
    have hcol : ∀ i < 3, (t i).1 = 1 ∨ (t i).1 = sr a := by
      intro i hi
      by_cases hmk : IsMarked (t i)
      · exact Or.inl (by simp [eq_mark_of_mem (hm i hi).1 hmk, mark])
      · obtain ⟨b, hb⟩ := exists_of_mem (hm i hi).1 hmk
        have h2 : t i * h = mark := eq_mark_of_mem (hm i hi).2 (by
          simpa [IsMarked, hb] using ha.2)
        have h3 := congrArg Prod.fst h2
        rw [Prod.fst_mul, hb, ha.1, DihedralGroup.sr_mul_sr] at h3
        simp only [mark, DihedralGroup.one_def] at h3
        exact Or.inr (by rw [hb, sub_eq_zero.1 (DihedralGroup.r.inj h3)])
    refine one a fun x hx => ?_
    obtain ⟨i, hi, rfl | rfl⟩ := hx
    · exact hcol i hi
    · rcases hcol i hi with h' | h' <;> simp [h', ha.1]
  obtain rfl : h = 1 := by
    by_contra hh
    have hu : ∀ i < 3, ¬IsMarked (t i) ∧ ¬IsMarked (t i * h) := by
      intro i hi
      refine (iff_iff_and_or_not_and_not.1 (htype i hi)).resolve_left fun hi' => hh ?_
      exact mul_left_cancel ((eq_mark_of_mem (hm i hi).2 hi'.2).trans
        ((eq_mark_of_mem (hm i hi).1 hi'.1).symm.trans (mul_one _).symm))
    have hle : Subgroup.closure {x | ∃ j < 3, x = t j ∨ x = t j * h} ≤
        (MonoidHom.snd (DihedralGroup n) (Multiplicative (ZMod 2))).ker := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x ⟨i, hi, rfl | rfl⟩
      exacts [not_not.1 (hu i hi).1, not_not.1 (hu i hi).2]
    rw [hgen] at hle
    exact isMarked_mark (n := n) (hle (Subgroup.mem_top (mark : MarkedGroup n)))
  refine ⟨rfl, ?_⟩
  have hclose : t 3 = t 0 := by simpa [hl] using ht.closing
  have hrel : ∀ i (hi : i < l.length), (t i * t (i + 1)) ^ (l[i]).den = 1 := fun i hi => by
    simpa using ht.relation i hi
  obtain ⟨j, hj, hjm⟩ : ∃ j < 3, IsMarked (t j) := by
    by_contra hc
    push Not at hc
    have hle : Subgroup.closure {x | ∃ j < 3, x = t j ∨ x = t j * 1} ≤
        (MonoidHom.snd (DihedralGroup n) (Multiplicative (ZMod 2))).ker := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x ⟨i, hi, hx⟩
      rw [mul_one, or_self] at hx
      exact hx ▸ not_not.1 (hc i hi)
    rw [hgen] at hle
    exact isMarked_mark (n := n) (hle (Subgroup.mem_top (mark : MarkedGroup n)))
  have hother : ∀ i < 3, i ≠ j → ¬IsMarked (t i) := by
    intro i hi hij him
    obtain ⟨k, hk, hki, hkj⟩ : ∃ k < 3, k ≠ i ∧ k ≠ j :=
      ⟨3 - i - j, by omega, by omega, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, (t k).1 = 1 ∨ (t k).1 = sr a := by
      rcases (hm k hk).1 with ⟨a, ha⟩ | ha
      exacts [⟨a, Or.inr (by rw [ha])⟩, ⟨0, Or.inl (by rw [ha]; rfl)⟩]
    refine one a fun x hx => ?_
    obtain ⟨p, hp, hx⟩ := hx
    rw [mul_one, or_self] at hx
    subst hx
    rcases (by omega : p = i ∨ p = j ∨ p = k) with rfl | rfl | rfl
    exacts [Or.inl (by rw [eq_mark_of_mem (hm p hp).1 him]; rfl),
      Or.inl (by rw [eq_mark_of_mem (hm p hp).1 hjm]; rfl), ha]
  refine ⟨j, hj, eq_mark_of_mem (hm j hj).1 hjm, hother, fun hi => ?_⟩
  obtain ⟨a, ha⟩ := exists_of_mem (hm ((j + 1) % 3) (by omega)).1 (hother _ (by omega) (by omega))
  obtain ⟨b, hb⟩ := exists_of_mem (hm ((j + 2) % 3) (by omega)).1 (hother _ (by omega) (by omega))
  obtain ⟨m, hm'⟩ := exists_mul_eq_one hgen (a := a) (b := b) fun x hx => by
    obtain ⟨p, hp, hx⟩ := hx
    rw [mul_one, or_self] at hx
    subst hx
    rcases (by omega : p = j ∨ p = (j + 1) % 3 ∨ p = (j + 2) % 3) with rfl | rfl | rfl
    exacts [Or.inl (by rw [eq_mark_of_mem (hm p hp).1 hjm]; rfl), Or.inr (Or.inl (by rw [ha])),
      Or.inr (Or.inr (by rw [hb]))]
  have hd : (t ((j + 1) % 3) * t ((j + 2) % 3)) ^ (l[(j + 1) % 3]'hi).den = 1 := by
    have := hrel ((j + 1) % 3) hi
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact this
    · simpa [hclose] using this
    · exact this
  have hd' := congrArg Prod.fst hd
  rw [ha, hb, Prod.pow_fst, Prod.fst_mul, DihedralGroup.sr_mul_sr, DihedralGroup.r_pow,
    Prod.fst_one, DihedralGroup.one_def] at hd'
  rw [← ZMod.natCast_eq_zero_iff]
  linear_combination (m : ZMod n) * DihedralGroup.r.inj hd' -
    ((l[(j + 1) % 3]'hi).den : ZMod n) * hm'

/-- The colours of a generating colouring are those of a generating triple at the ends. -/
theorem exists_tuple_of_colouring {e : ℤ} {l : List ℚ} (hl : l.length = 3)
    (hden : ∀ x ∈ l, 2 ≤ x.den) (C : (montesinosOfRat e l).toUnoriented.Colouring (markedClass n))
    (hC : Subgroup.closure C.colours = ⊤) :
    ∃ t h, IsMontesinosTuple (markedClass n) e l t h ∧
      Subgroup.closure {x | ∃ j < 3, x = t j ∨ x = t j * h} = ⊤ := by
  obtain ⟨a, b, hfree, hall, -⟩ := Diagram.exists_montesinosEndSlots e l
    (List.ne_nil_of_length_pos (by omega)) hden
  obtain ⟨t, h, ht, hslot, hran⟩ := (hall (markedClass n) C).1
  refine ⟨t, h, ht, eq_top_iff.2 (hC ▸ (Subgroup.closure_le _).2 ?_)⟩
  rintro x (⟨y, rfl⟩ | ⟨i, rfl⟩)
  · refine (Subgroup.closure_le _).2 ?_ (hran ⟨y, rfl⟩)
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Subgroup.subset_closure ⟨j, by omega, Or.inl (hslot j).1⟩
    · exact Subgroup.subset_closure ⟨j, by omega, Or.inr (hslot j).2⟩
  · exact (finCongr hfree i).elim0

/-- A row of a tangle of denominator `n`, two tangles of even denominators and a band has a
generating colouring by reflections and the mark. -/
theorem exists_generating_colouring {e : ℤ} {y z w : ℚ} (hy : 2 ≤ y.den) (hz : 2 ∣ z.den)
    (hw : 2 ∣ w.den) :
    ∃ C : (montesinosOfRat e [y, z, w]).toUnoriented.Colouring (markedClass y.den),
      Subgroup.closure C.colours = ⊤ := by
  have hden : ∀ x ∈ [y, z, w], 2 ≤ x.den := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    exacts [hy, Nat.le_of_dvd x.den_pos hz, Nat.le_of_dvd x.den_pos hw]
  obtain ⟨a, b, -, -, hmk⟩ :=
    Diagram.exists_montesinosEndSlots e [y, z, w] (by simp) hden
  let t : ℕ → MarkedGroup y.den := fun j =>
    if j = 1 then (sr 1, 1) else if j = 2 then mark else (sr 0, 1)
  have hmark : (mark : MarkedGroup y.den) * mark = 1 :=
    (markedClass y.den).mul_self _ (Or.inr rfl)
  have ht : IsMontesinosTuple (markedClass y.den) e [y, z, w] t 1 := by
    refine ⟨fun j _ => ?_, by simp [t], fun j hj => ?_⟩
    · rw [mul_one, and_self]
      simp only [t]
      split_ifs
      exacts [Or.inl ⟨1, rfl⟩, Or.inr rfl, Or.inl ⟨0, rfl⟩]
    · rw [one_zpow, zpow_natCast]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
      · simp [t, Prod.ext_iff]
      · show (t 1 * t 2) ^ z.den = 1
        obtain ⟨m, hm⟩ := hz
        rw [hm, pow_mul]
        simp [t, Prod.ext_iff, mark, sq]
        exact congrArg (· ^ m) (by decide : Multiplicative.ofAdd (1 : ZMod 2) * _ = 1) |>.trans
          (one_pow m)
      · show (t 2 * t 3) ^ w.den = 1
        obtain ⟨m, hm⟩ := hw
        rw [hm, pow_mul]
        simp [t, Prod.ext_iff, mark, sq]
        exact congrArg (· ^ m) (by decide : Multiplicative.ofAdd (1 : ZMod 2) * _ = 1) |>.trans
          (one_pow m)
  obtain ⟨C, hC⟩ := hmk (markedClass y.den) t 1 ht
  refine ⟨C, eq_top_iff.2 fun x _ => ?_⟩
  have h0 : ∀ j : Fin 3, t j ∈ Subgroup.closure C.colours := fun j =>
    (hC j).1 ▸ Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
  have hr : ∀ k : ℕ,
      ((r (k : ZMod y.den), 1) : MarkedGroup y.den) ∈ Subgroup.closure C.colours := by
    intro k
    have := Subgroup.pow_mem _ (Subgroup.mul_mem _ (h0 0) (h0 1)) k
    simpa [t, Prod.pow_mk] using this
  have : NeZero y.den := ⟨y.den_ne_zero⟩
  obtain ⟨d, ε⟩ := x
  have hd : ((d, 1) : MarkedGroup y.den) ∈ Subgroup.closure C.colours := by
    rcases d with i | i
    · simpa using hr i.val
    · have := Subgroup.mul_mem _ (h0 0) (hr i.val)
      simpa [t] using this
  rcases (by decide : ∀ ε : Multiplicative (ZMod 2), ε = 1 ∨ ε = Multiplicative.ofAdd 1) ε with
    rfl | rfl
  · exact hd
  · have := Subgroup.mul_mem _ hd (h0 2)
    simpa [t, mark] using this

open Canon in
/-- If the row of a tangle of denominator at least three, a half and a negative half has a code
equivalent to that of a row of three tangles, one of the three denominators is divisible by
it. -/
theorem dvd_den_of_reidemeisterEquiv {y : ℚ} (hy : 3 ≤ y.den) {e : ℤ} {l : List ℚ}
    (hl : l.length = 3) (hden : ∀ x ∈ l, 2 ≤ x.den)
    (h : (montesinosOfRat 0 [y, 1 / 2, -1 / 2]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e l).toUnoriented) : ∃ x ∈ l, y.den ∣ x.den := by
  obtain ⟨C, hC⟩ := exists_generating_colouring (e := 0) (y := y) (z := 1 / 2) (w := -1 / 2) (by omega)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨T⟩ := h.nonempty_colouringTransfer
  obtain ⟨t, u, ht, hgen⟩ := exists_tuple_of_colouring hl hden (T.equiv _ C)
    ((T.closure_colours C).trans hC)
  obtain ⟨-, j, hj, -, -, hdvd⟩ := exists_marked_gap hy hl ht hgen
  exact ⟨_, List.getElem_mem (by omega), hdvd (by omega)⟩

end Montesinos
