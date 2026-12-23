import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Following arcs through a seam

Two involutions `a` and `b` of a finite type describe a system of curves: `a` joins the two ends
of each arc, and `b` joins the two sides of each seam point, while it fixes the free ends.
Starting at a free end and following arcs and seam crossings alternately one arrives at another
free end.  This file defines that map, `BarNatan.through a b`, and proves that it is a
fixed-point-free involution of the free ends.
-/

namespace BarNatan

variable {Z : Type*}

/-- One step along a curve made of arcs `a` and seam crossings `b`: from a seam point cross the
seam and follow the next arc; a free end (a fixed point of `b`) is not moved. -/
def throughStep (a b : Z → Z) [DecidableEq Z] (y : Z) : Z := if b y = y then y else a (b y)

/-- The other free end of the curve that starts at the end `z`: follow the arc at `z`, then cross
the seam and follow the next arc until a free end is reached. -/
def through (a b : Z → Z) [Fintype Z] [DecidableEq Z] (z : Z) : Z :=
  (throughStep a b)^[Fintype.card Z] (a z)

section

variable {a b : Z → Z}

/-- The permutation `y ↦ a (b y)` attached to two involutions. -/
def throughPerm (ha : Function.Involutive a) (hb : Function.Involutive b) : Equiv.Perm Z :=
  ha.toPerm * hb.toPerm

/-- The value of the permutation attached to two involutions. -/
theorem throughPerm_apply (ha : Function.Involutive a) (hb : Function.Involutive b) (y : Z) :
    throughPerm ha hb y = a (b y) := rfl

/-- The inverse of `y ↦ a (b y)` is `y ↦ b (a y)`. -/
theorem throughPerm_inv (ha : Function.Involutive a) (hb : Function.Involutive b) :
    (throughPerm ha hb)⁻¹ = hb.toPerm * ha.toPerm := by
  rw [inv_eq_iff_mul_eq_one]
  ext y
  simp [throughPerm, ha _, hb _]

/-- Conjugating `y ↦ a (b y)` by `b` gives its inverse, on all powers. -/
theorem throughPerm_pow_apply_b (ha : Function.Involutive a) (hb : Function.Involutive b)
    (n : ℕ) (y : Z) :
    ((throughPerm ha hb) ^ n) (b y) = b (((throughPerm ha hb)⁻¹ ^ n) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have h1 : ((throughPerm ha hb) ^ (n + 1)) (b y) = ((throughPerm ha hb) ^ n) (a y) := by
      rw [pow_succ, Equiv.Perm.mul_apply, throughPerm_apply, hb y]
    have h2 : ((throughPerm ha hb)⁻¹ ^ (n + 1)) y = ((throughPerm ha hb)⁻¹ ^ n) (b (a y)) := by
      rw [pow_succ, Equiv.Perm.mul_apply, throughPerm_inv]
      rfl
    rw [h1, h2, ← ih (b (a y)), hb (a y)]

/-- If the `t`-th power of `y ↦ a (b y)` carries `x` to a free end, then from that free end the
`j`-th power leads to the image under `b` of the `(t - j)`-th point of the path from `x`. -/
theorem throughPerm_pow_return (ha : Function.Involutive a) (hb : Function.Involutive b)
    {x : Z} {t : ℕ}
    (hR : b (((throughPerm ha hb) ^ t) x) = ((throughPerm ha hb) ^ t) x) {j : ℕ} (hj : j ≤ t) :
    ((throughPerm ha hb) ^ j) (((throughPerm ha hb) ^ t) x) =
      b (((throughPerm ha hb) ^ (t - j)) x) := by
  have h1 : ((throughPerm ha hb) ^ j) (((throughPerm ha hb) ^ t) x) =
      ((throughPerm ha hb) ^ j) (b (((throughPerm ha hb) ^ t) x)) := by rw [hR]
  rw [h1, throughPerm_pow_apply_b ha hb j _]
  congr 1
  have h2 : (throughPerm ha hb) ^ t = (throughPerm ha hb) ^ j * (throughPerm ha hb) ^ (t - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [h2, inv_pow, Equiv.Perm.mul_apply]
  exact Equiv.symm_apply_apply _ _

/-- Iterating `throughStep` from `a z` follows the powers of `y ↦ a (b y)` as long as these stay
on the seam. -/
theorem iterate_throughStep_eq [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z : Z} (hz : b z = z) (n : ℕ)
    (h : ∀ j, 0 < j → j ≤ n → b (((throughPerm ha hb) ^ j) z) ≠ ((throughPerm ha hb) ^ j) z) :
    (throughStep a b)^[n] (a z) = ((throughPerm ha hb) ^ (n + 1)) z := by
  induction n with
  | zero => simp [throughPerm_apply, hz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj hjn => h j hj (Nat.le_succ_of_le hjn)),
      throughStep, if_neg (h (n + 1) (Nat.succ_pos n) le_rfl), pow_succ' _ (n + 1),
      Equiv.Perm.mul_apply, throughPerm_apply]

/-- Once a free end is reached, `throughStep` stays there. -/
theorem iterate_throughStep_fixed [DecidableEq Z] {y : Z} (hy : b y = y) (n : ℕ) :
    (throughStep a b)^[n] y = y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, throughStep, if_pos hy]

/-- The curve starting at a free end `z` arrives at a free end after finitely many steps:
`through a b z` is a power `t ≥ 1` of `y ↦ a (b y)` applied to `z`, the first one that is a free
end. -/
theorem through_eq_pow [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z : Z} (hz : b z = z) :
    ∃ t : ℕ, 0 < t ∧ through a b z = ((throughPerm ha hb) ^ t) z ∧
      b (((throughPerm ha hb) ^ t) z) = ((throughPerm ha hb) ^ t) z ∧
      ∀ j, 0 < j → j < t → b (((throughPerm ha hb) ^ j) z) ≠ ((throughPerm ha hb) ^ j) z := by
  classical
  set φ := throughPerm ha hb with hφ
  have hex : ∃ t : ℕ, 0 < t ∧ b ((φ ^ t) z) = (φ ^ t) z :=
    ⟨orderOf φ, orderOf_pos φ, by rw [pow_orderOf_eq_one]; simpa using hz⟩
  let t := Nat.find hex
  have ht : 0 < t ∧ b ((φ ^ t) z) = (φ ^ t) z := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < t → b ((φ ^ j) z) ≠ (φ ^ j) z := fun j hj hjt hb' =>
    Nat.find_min hex hjt ⟨hj, hb'⟩
  -- the points `z, φ z, …, φ ^ (t - 1) z` are distinct
  have hinj : Set.InjOn (fun j : ℕ => (φ ^ j) z) (Set.Iio t) := by
    intro i hi j hj hij
    simp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (φ ^ (j - i)) z = z := by
        have : (φ ^ i) ((φ ^ (j - i)) z) = (φ ^ i) z := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hij]
        exact (φ ^ i).injective this
      exact hmin (j - i) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le j i) hj)
        (by rw [h1]; exact hz)
    · have h1 : (φ ^ (i - j)) z = z := by
        have : (φ ^ j) ((φ ^ (i - j)) z) = (φ ^ j) z := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hij]
        exact (φ ^ j).injective this
      exact hmin (i - j) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le i j) hi)
        (by rw [h1]; exact hz)
  have hcard : t ≤ Fintype.card Z := by
    have := Finset.card_le_card_of_injOn (s := Finset.range t) (t := Finset.univ)
      (fun j : ℕ => (φ ^ j) z) (fun _ _ => Finset.mem_univ _)
      (by intro i hi j hj hij; exact hinj (by simpa using hi) (by simpa using hj) hij)
    simpa using this
  refine ⟨t, ht.1, ?_, ht.2, hmin⟩
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.succ_pred_eq_of_pos ht.1).symm⟩
  have h1 : (throughStep a b)^[s] (a z) = (φ ^ t) z := by
    rw [hs]
    exact iterate_throughStep_eq ha hb hz s (fun j hj hjs => hmin j hj (by omega))
  have h2 : Fintype.card Z = (Fintype.card Z - s) + s := by omega
  rw [through, h2, Function.iterate_add_apply, h1, iterate_throughStep_fixed ht.2]

/-- A curve that starts at a free end arrives at a free end. -/
theorem b_through [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z : Z} (hz : b z = z) : b (through a b z) = through a b z := by
  obtain ⟨t, -, h, hR, -⟩ := through_eq_pow ha hb hz
  rw [h]
  exact hR

/-- Following a curve back from its second free end returns to the first. -/
theorem through_through [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) {z : Z} (hz : b z = z) : through a b (through a b z) = z := by
  obtain ⟨t, ht, h, hR, hmin⟩ := through_eq_pow ha hb hz
  have key := fun j (hj : j ≤ t) => throughPerm_pow_return ha hb hR hj
  obtain ⟨t', ht', h', hR', hmin'⟩ := through_eq_pow ha hb hR
  rw [h, h']
  have hbS : ∀ y, b y ≠ y → b (b y) ≠ b y := fun y hy h => hy (by rw [hb y] at h; exact h.symm)
  have htt : t' = t := by
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · exfalso
      have h3 := hmin (t - t') (Nat.sub_pos_of_lt hlt) (Nat.sub_lt ht ht')
      rw [key t' hlt.le] at hR'
      exact hbS _ h3 hR'
    · exact heq
    · exfalso
      have h3 := hmin' t ht hgt
      rw [key t le_rfl] at h3
      simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq] at h3
      rw [hz, hz] at h3
      exact h3 rfl
  rw [htt, key t le_rfl]
  simp [hz]

/-- If the arcs have two different ends, then so have the curves through the seam. -/
theorem through_ne [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a)
    (hb : Function.Involutive b) (ha' : ∀ y, a y ≠ y) {z : Z} (hz : b z = z) :
    through a b z ≠ z := by
  obtain ⟨t, ht, h, hR, hmin⟩ := through_eq_pow ha hb hz
  intro hfix
  rw [h] at hfix
  have key : ∀ j, j ≤ t → ((throughPerm ha hb) ^ j) z =
      b (((throughPerm ha hb) ^ (t - j)) z) := by
    intro j hj
    have := throughPerm_pow_return ha hb hR hj
    rwa [hfix] at this
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · have hm : 0 < m := by omega
    have h1 := key m (by omega)
    have h2 : 2 * m - m = m := by omega
    rw [h2] at h1
    exact hmin m hm (by omega) h1.symm
  · have h1 := key (m + 1) (by omega)
    have h2 : 2 * m + 1 - (m + 1) = m := by omega
    rw [h2, pow_succ', Equiv.Perm.mul_apply, throughPerm_apply] at h1
    exact ha' _ h1

/-- Conjugating `y ↦ a (b y)` by `b` gives its inverse. -/
theorem toPerm_mul_throughPerm_mul_toPerm (ha : Function.Involutive a)
    (hb : Function.Involutive b) :
    hb.toPerm * throughPerm ha hb * hb.toPerm⁻¹ = (throughPerm ha hb)⁻¹ := by
  rw [throughPerm_inv]
  ext y
  simp [throughPerm, hb _]

/-- Two points lie on one cycle of `y ↦ a (b y)` exactly when their images under `b` do. -/
theorem sameCycle_throughPerm_b_b (ha : Function.Involutive a) (hb : Function.Involutive b)
    {x y : Z} :
    (throughPerm ha hb).SameCycle (b x) (b y) ↔ (throughPerm ha hb).SameCycle x y := by
  have h := Equiv.Perm.sameCycle_conj (f := throughPerm ha hb) (g := hb.toPerm) (x := b x)
    (y := b y)
  rw [toPerm_mul_throughPerm_mul_toPerm, Equiv.Perm.sameCycle_inv] at h
  have e : ∀ z, hb.toPerm⁻¹ (b z) = z := fun z => by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    rfl
  rw [h, e, e]

/-- The relation of lying on the same curve made of arcs `a` and seam crossings `b`: two points
lie on one curve when the second is reached from the first, or from the point across the seam, by
running along the curve in one direction. -/
def curveSetoid (ha : Function.Involutive a) (hb : Function.Involutive b) : Setoid Z where
  r x y := (throughPerm ha hb).SameCycle x y ∨ (throughPerm ha hb).SameCycle (b x) y
  iseqv := by
    refine ⟨fun x => Or.inl (Equiv.Perm.SameCycle.refl _ _), ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · refine Or.inr ?_
        have h' := (sameCycle_throughPerm_b_b ha hb).2 h
        rw [hb x] at h'
        exact h'.symm
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (((sameCycle_throughPerm_b_b ha hb).2 h).trans h')
      · exact Or.inr (h.trans h')
      · refine Or.inl ?_
        have h2 := (sameCycle_throughPerm_b_b ha hb).2 h
        rw [hb x] at h2
        exact h2.trans h'

instance [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a) (hb : Function.Involutive b) :
    DecidableRel (curveSetoid ha hb).r := fun x y =>
  inferInstanceAs (Decidable ((throughPerm ha hb).SameCycle x y ∨
    (throughPerm ha hb).SameCycle (b x) y))

/-- The closed curves made of arcs `a` and seam crossings `b`: the curves without a free end. -/
def ClosedCurve (ha : Function.Involutive a) (hb : Function.Involutive b) : Type _ :=
  {c : Quotient (curveSetoid ha hb) // ∀ x, Quotient.mk (curveSetoid ha hb) x = c → b x ≠ x}

instance [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a) (hb : Function.Involutive b) :
    Fintype (ClosedCurve ha hb) :=
  inferInstanceAs (Fintype {c : Quotient (curveSetoid ha hb) //
    ∀ x, Quotient.mk (curveSetoid ha hb) x = c → b x ≠ x})

instance [Fintype Z] [DecidableEq Z] (ha : Function.Involutive a) (hb : Function.Involutive b) :
    DecidableEq (ClosedCurve ha hb) :=
  inferInstanceAs (DecidableEq {c : Quotient (curveSetoid ha hb) //
    ∀ x, Quotient.mk (curveSetoid ha hb) x = c → b x ≠ x})

end

/-- A colouring of the points which changes along every arc and across every seam crossing takes
different values at the two free ends of a curve. -/
theorem through_flip [Fintype Z] [DecidableEq Z] {a b : Z → Z} {f : Z → Bool}
    (hfa : ∀ y, f (a y) = !f y) (hfb : ∀ y, b y ≠ y → f (b y) = !f y) (z : Z) :
    f (through a b z) = !f z := by
  have hstep : ∀ y, f (throughStep a b y) = f y := by
    intro y
    unfold throughStep
    split_ifs with h
    · rfl
    · rw [hfa, hfb y h, Bool.not_not]
  have hiter : ∀ (n : ℕ) (y : Z), f ((throughStep a b)^[n] y) = f y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', hstep, ih]
  rw [through, hiter, hfa]

/-- A finite type whose elements are exchanged in pairs by a map has evenly many elements. -/
theorem even_card_of_involutive {α : Type*} [Fintype α] (p : α → α) (h1 : ∀ x, p (p x) = x)
    (h2 : ∀ x, p x ≠ x) : Even (Fintype.card α) := by
  have h := Finset.sum_involution (s := (Finset.univ : Finset α))
    (f := fun _ => (1 : ZMod 2)) (fun a _ => p a) (fun _ _ => by decide) (fun a _ _ => h2 a)
    (fun _ _ => Finset.mem_univ _) (fun a _ => h1 a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

end BarNatan
