/-
Commuting elements of a free group.
-/
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Commuting elements of a free group

A subgroup of a free group with a non-trivial element that commutes with all squares is cyclic.
So commuting is transitive through a non-trivial element, and centralizers are cyclic.

## Main results

* `SkeinStructure.Guts.exists_le_zpowers_of_sq_commute`.
* `SkeinStructure.Guts.commute_trans_of_ne_one`.
* `SkeinStructure.Guts.sq_commute_of_commute_conj`.
-/

open Subgroup

namespace SkeinStructure.Guts

variable {α : Type*}

/-- A free group in which commuting is not a restriction has one generator at most. -/
theorem subsingleton_generators_of_commute {G : Type*} [Group G] [IsFreeGroup G]
    (h : ∀ a b : G, Commute a b) : Subsingleton (IsFreeGroup.Generators G) := by
  classical
  refine ⟨fun i j => by_contra fun hij => ?_⟩
  let e := IsFreeGroup.toFreeGroup G
  have hc := congrArg e (h (e.symm (FreeGroup.of i)) (e.symm (FreeGroup.of j))).eq
  simp only [map_mul, MulEquiv.apply_symm_apply] at hc
  have hw := congrArg FreeGroup.toWord hc
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mul] at hw
  simp [FreeGroup.toWord_of, FreeGroup.reduce.cons, hij, Ne.symm hij] at hw

/-- A free group with one generator at most is cyclic. -/
theorem exists_forall_mem_zpowers {G : Type*} [Group G] [IsFreeGroup G]
    [Subsingleton (IsFreeGroup.Generators G)] : ∃ c : G, ∀ g, g ∈ zpowers c := by
  let e := IsFreeGroup.toFreeGroup G
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with hempty | ⟨⟨i⟩⟩
  · refine ⟨1, fun g => ?_⟩
    have : e g = 1 := Subsingleton.elim _ _
    rw [show g = 1 from e.injective (this.trans (map_one e).symm)]
    exact one_mem _
  · refine ⟨e.symm (FreeGroup.of i), fun g => ?_⟩
    have hg : e g ∈ zpowers (FreeGroup.of i) := by
      induction e g using FreeGroup.induction_on with
      | C1 => exact one_mem _
      | of j =>
        rw [Subsingleton.elim j i]
        exact mem_zpowers _
      | inv_of j hj => exact inv_mem hj
      | mul a b ha hb => exact mul_mem ha hb
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hg
    exact mem_zpowers_iff.2 ⟨k, by rw [← map_zpow, hk, MulEquiv.symm_apply_apply]⟩

/-- Two commuting elements of a free group are powers of one element. -/
theorem exists_eq_zpow_of_commute {a b : FreeGroup α} (h : Commute a b) :
    ∃ (c : FreeGroup α) (i j : ℤ), a = c ^ i ∧ b = c ^ j := by
  let H := closure ({a, b} : Set (FreeGroup α))
  have hcomm : ∀ x y : H, Commute x y := by
    have hab : ∀ x ∈ ({a, b} : Set (FreeGroup α)), ∀ y ∈ ({a, b} : Set (FreeGroup α)),
        x * y = y * x := by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [rfl, h.eq, h.symm.eq, rfl]
    have := isMulCommutative_closure hab
    exact fun x y => mul_comm' x y
  have := subsingleton_generators_of_commute hcomm
  obtain ⟨c, hc⟩ := exists_forall_mem_zpowers (G := H)
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (hc ⟨a, subset_closure (by simp)⟩)
  obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (hc ⟨b, subset_closure (by simp)⟩)
  exact ⟨c, i, j, by simpa using (congrArg Subtype.val hi).symm,
    by simpa using (congrArg Subtype.val hj).symm⟩

/-- A subgroup of a free group with a non-trivial element commuting with all its squares is
cyclic. -/
theorem exists_le_zpowers_of_sq_commute (H : Subgroup (FreeGroup α)) {h : FreeGroup α}
    (hh : h ∈ H) (h1 : h ≠ 1) (hc : ∀ g ∈ H, Commute (g ^ 2) h) :
    ∃ c : FreeGroup α, H ≤ zpowers c := by
  classical
  have hgen : Subsingleton (IsFreeGroup.Generators H) := by
    refine ⟨fun i j => by_contra fun hij => ?_⟩
    let e := IsFreeGroup.toFreeGroup H
    set k := e ⟨h, hh⟩ with hk
    have hk1 : k ≠ 1 := fun hk1 => h1 (congrArg Subtype.val
      (e.injective (hk1.trans (map_one e).symm)))
    have hsq : ∀ l, Commute (FreeGroup.of l ^ 2) k := fun l => by
      have hH : Commute ((e.symm (FreeGroup.of l)) ^ 2) (⟨h, hh⟩ : H) :=
        Subtype.ext (hc _ (e.symm (FreeGroup.of l)).2).eq
      exact (by simpa [hk] using congrArg e hH.eq : FreeGroup.of l ^ 2 * k = k * FreeGroup.of l ^ 2)
    obtain ⟨c, p, q, hp, hq⟩ := exists_eq_zpow_of_commute (hsq i)
    obtain ⟨d, r, s, hr, hs⟩ := exists_eq_zpow_of_commute (hsq j)
    let φ : FreeGroup (IsFreeGroup.Generators H) →* Multiplicative ℤ :=
      FreeGroup.lift fun l => Multiplicative.ofAdd (if l = i then 1 else 0)
    have e1 := congrArg (fun x => (φ x).toAdd) hp
    have e2 := congrArg (fun x => (φ x).toAdd) hr
    have e3 := congrArg (fun x => (φ x).toAdd) (hq.symm.trans hs)
    simp [φ, Ne.symm hij] at e1 e2 e3
    have hq0 : q ≠ 0 := fun h0 => hk1 (by rw [hq, h0, zpow_zero])
    have hr0 : r ≠ 0 := fun h0 => by
      rw [h0, zpow_zero] at hr
      simpa using pow_left_injective two_ne_zero (hr.trans (one_pow 2).symm)
    have hd : (φ d).toAdd = 0 := e2.resolve_left hr0
    rw [hd, mul_zero] at e3
    have hc0 : (φ c).toAdd = 0 := (mul_eq_zero.1 e3).resolve_left hq0
    rw [hc0, mul_zero] at e1
    omega
  obtain ⟨c, hc'⟩ := exists_forall_mem_zpowers (G := H)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc' ⟨g, hg⟩)
  exact mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩

/-- The centralizer of a non-trivial element is cyclic. -/
theorem exists_zpowers_eq_centralizer {a : FreeGroup α} (ha : a ≠ 1) :
    ∃ c : FreeGroup α, zpowers c = centralizer {a} := by
  obtain ⟨c, hc⟩ := exists_le_zpowers_of_sq_commute (centralizer {a}) (h := a)
    (mem_centralizer_singleton_iff.2 rfl) ha
    fun g hg => (Commute.pow_left (mem_centralizer_singleton_iff.1 hg) 2)
  refine ⟨c, le_antisymm ?_ hc⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc (mem_centralizer_singleton_iff.2 rfl : a ∈ _))
  rw [zpowers_le, mem_centralizer_singleton_iff, ← hk]
  exact (Commute.zpow_self c k).eq.symm

/-- Commuting is transitive through a non-trivial element. -/
theorem commute_trans_of_ne_one {a b c : FreeGroup α} (hb : b ≠ 1) (hab : Commute a b)
    (hbc : Commute b c) : Commute a c := by
  obtain ⟨d, hd⟩ := exists_zpowers_eq_centralizer hb
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1
    (hd.symm ▸ mem_centralizer_singleton_iff.2 hab.eq : a ∈ zpowers d)
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1
    (hd.symm ▸ mem_centralizer_singleton_iff.2 hbc.eq.symm : c ∈ zpowers d)
  exact Commute.zpow_zpow_self d i j

/-- An element that conjugates `h ≠ 1` to an element commuting with it has its square commuting
with `h`. -/
theorem sq_commute_of_commute_conj {g h : FreeGroup α} (h1 : h ≠ 1)
    (hc : Commute (g * h * g⁻¹) h) : Commute (g ^ 2) h := by
  obtain ⟨c, hcen⟩ := exists_zpowers_eq_centralizer h1
  have hg1 : g * h * g⁻¹ ≠ 1 := fun e => h1 (conj_eq_one_iff.1 e)
  have hiff : ∀ x, Commute x h ↔ Commute (g * x * g⁻¹) h := fun x =>
    ⟨fun hx => commute_trans_of_ne_one hg1 ((Commute.conj_iff g).2 hx) hc,
      fun hx => (Commute.conj_iff g).1 (commute_trans_of_ne_one h1 hx hc.symm)⟩
  have hch : ∀ x, x ∈ zpowers c ↔ Commute x h := fun x => by
    rw [hcen, mem_centralizer_singleton_iff]
    rfl
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 ((hch _).2 ((hiff c).1 ((hch c).1 (mem_zpowers c))))
  obtain ⟨j, hj⟩ : ∃ j : ℤ, c ^ j = g⁻¹ * c * g := by
    refine mem_zpowers_iff.1 ((hch _).2 ((hiff _).2 ?_))
    simpa [mul_assoc] using (hch c).1 (mem_zpowers c)
  have hc1 : c ≠ 1 := fun e => by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 ((hch h).2 (Commute.refl h))
    exact h1 (by rw [← hk, e, one_zpow])
  have hij : c ^ (i * j) = c ^ (1 : ℤ) := by
    rw [zpow_mul, hi, conj_zpow, hj, zpow_one]
    group
  have hu : i * j = 1 := by
    by_contra hne
    exact hc1 (zpow_left_injective (sub_ne_zero.2 hne)
      (show c ^ (i * j - 1) = 1 ^ (i * j - 1) by rw [zpow_sub, hij, mul_inv_cancel, one_zpow]))
  have hfix : g ^ 2 * c = c * g ^ 2 := by
    have hgc : g * c = c ^ i * g := by rw [hi, inv_mul_cancel_right]
    have hii : c ^ (i * i) = c := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have hci : c ^ (i * i) = g * c ^ i * g⁻¹ := by
      rw [zpow_mul, ← conj_zpow, ← hi]
    calc g ^ 2 * c = g * (g * c) := by rw [sq, mul_assoc]
      _ = g * c ^ i * g⁻¹ * (g * g) := by rw [hgc]; group
      _ = c ^ (i * i) * (g * g) := by rw [hci]
      _ = c * g ^ 2 := by rw [hii, sq]
  exact ((hch _).1 (by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 ((hch h).2 (Commute.refl h))
    rw [hcen, mem_centralizer_singleton_iff, ← hk]
    exact (Commute.zpow_right hfix k).eq))

end SkeinStructure.Guts
