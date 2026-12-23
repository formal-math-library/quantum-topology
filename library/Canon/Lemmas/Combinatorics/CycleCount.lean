/-
The numbers of cycles of two permutations whose quotient is an involution.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the cycles of a product with an involution

If the orbits of a permutation `σ` and an involution `f` on a finite set form one class, then the
cycles of `σ` and of `σ * f` number together at most one more than the pairs of `f`, plus one.
This is the inequality `V - E + F ≤ 2` for connected maps. It is proved one pair at a time: a
transposition joins two cycles that lie in different classes and adds at most one cycle otherwise.

## Main results

* `Equiv.Perm.two_mul_numCycles_mul_add_le`: the inequality, with the classes counted.
-/

open Equiv Equiv.Perm

namespace Setoid

variable {α : Type*}

/-- The relation `r` with the classes of `a` and `b` made one. -/
def glue (r : Setoid α) (a b : α) : Setoid α where
  r x y := r x y ∨ r x a ∧ r b y ∨ r x b ∧ r a y
  iseqv :=
    { refl := fun x => Or.inl (r.refl x)
      symm := by
        rintro x y (h | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact Or.inl (r.symm h)
        · exact Or.inr (Or.inr ⟨r.symm h', r.symm h⟩)
        · exact Or.inr (Or.inl ⟨r.symm h', r.symm h⟩)
      trans := by
        rintro x y z (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (h' | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩)
        · exact Or.inl (r.trans h h')
        · exact Or.inr (Or.inl ⟨r.trans h h₁', h₂'⟩)
        · exact Or.inr (Or.inr ⟨r.trans h h₁', h₂'⟩)
        · exact Or.inr (Or.inl ⟨h₁, r.trans h₂ h'⟩)
        · exact Or.inr (Or.inl ⟨h₁, h₂'⟩)
        · exact Or.inl (r.trans h₁ h₂')
        · exact Or.inr (Or.inr ⟨h₁, r.trans h₂ h'⟩)
        · exact Or.inl (r.trans h₁ h₂')
        · exact Or.inr (Or.inr ⟨h₁, h₂'⟩) }

/-- Gluing two classes keeps what was related. -/
theorem le_glue (r : Setoid α) (a b : α) : r ≤ r.glue a b := fun _ _ => Or.inl

/-- The two glued elements are related. -/
theorem glue_rel (r : Setoid α) (a b : α) : r.glue a b a b :=
  Or.inr (Or.inl ⟨r.refl a, r.refl b⟩)

/-- Gluing related elements changes nothing. -/
theorem glue_of_rel {r : Setoid α} {a b : α} (h : r a b) : r.glue a b = r :=
  le_antisymm (fun x y => by
    rintro (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [h', r.trans h₁ (r.trans h h₂), r.trans h₁ (r.trans (r.symm h) h₂)]) (r.le_glue a b)

/-- A coarser relation has fewer classes. -/
theorem natCard_quotient_le [Finite α] {r s : Setoid α} (h : r ≤ s) :
    Nat.card (Quotient s) ≤ Nat.card (Quotient r) :=
  Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ hxy => h hxy)
    fun q => Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩

/-- Gluing two different classes loses one class. -/
theorem natCard_quotient_glue_add_one [Finite α] {r : Setoid α} {a b : α} (h : ¬ r a b) :
    Nat.card (Quotient (r.glue a b)) + 1 = Nat.card (Quotient r) := by
  classical
  have := Fintype.ofFinite (Quotient r)
  let π : {q : Quotient r // q ≠ Quotient.mk'' b} → Quotient (r.glue a b) := fun q =>
    Quotient.map' id (fun _ _ hxy => r.le_glue a b hxy) q.1
  have hπ : Function.Bijective π := by
    refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_, fun q => ?_⟩
    · induction p using Quotient.inductionOn'
      induction q using Quotient.inductionOn'
      rename_i x y
      intro he
      have he' : r.glue a b x y := Quotient.exact' he
      rw [Subtype.mk.injEq, Quotient.eq'']
      rcases he' with h' | ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact h'
      · exact absurd (Quotient.sound' (r.symm h₂)) hq
      · exact absurd (Quotient.sound' h₁) hp
    · induction q using Quotient.inductionOn'
      rename_i x
      by_cases hx : r x b
      · exact ⟨⟨Quotient.mk'' a, fun he => h (Quotient.exact' he)⟩,
          Quotient.sound' (Or.inr (Or.inl ⟨r.refl a, r.symm hx⟩))⟩
      · exact ⟨⟨Quotient.mk'' x, fun he => hx (Quotient.exact' he)⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective π hπ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := Fintype.card_pos_iff.2 ⟨(Quotient.mk'' b : Quotient r)⟩
  omega

/-- Gluing loses at most one class. -/
theorem natCard_quotient_le_glue_add_one [Finite α] (r : Setoid α) (a b : α) :
    Nat.card (Quotient r) ≤ Nat.card (Quotient (r.glue a b)) + 1 := by
  by_cases h : r a b
  · rw [glue_of_rel h]; omega
  · rw [natCard_quotient_glue_add_one h]

end Setoid

namespace Equiv.Perm

variable {α : Type*}

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def numCycles (τ : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid τ))

variable [Finite α]

/-- An equivalence that contains the steps of a permutation contains its cycles. -/
theorem sameCycle_setoid_le {τ : Perm α} {s : Setoid α} (h : ∀ x, s x (τ x)) :
    SameCycle.setoid τ ≤ s := fun x y hxy => by
  obtain ⟨k, rfl⟩ := SameCycle.exists_nat_pow_eq (f := τ) hxy
  clear hxy
  induction k with
  | zero => exact s.refl x
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact s.trans ih (h _)

variable [DecidableEq α] (τ : Perm α) (a b : α)

/-- The cycles of `τ` are within those of `τ * swap a b` with those of `a` and `b` made one. -/
theorem sameCycle_setoid_le_glue_mul_swap :
    SameCycle.setoid τ ≤ (SameCycle.setoid (τ * swap a b)).glue a b := by
  refine sameCycle_setoid_le fun x => ?_
  set J := (SameCycle.setoid (τ * swap a b)).glue a b
  have hstep : ∀ y, J y (τ (swap a b y)) := fun y =>
    Setoid.le_glue _ a b (sameCycle_apply_right.2 (SameCycle.refl _ y) :
      SameCycle.setoid (τ * swap a b) y ((τ * swap a b) y))
  have hab := Setoid.glue_rel (SameCycle.setoid (τ * swap a b)) a b
  by_cases ha : x = a
  · subst ha; exact J.trans hab (by simpa using hstep b)
  by_cases hb : x = b
  · subst hb; exact J.trans (J.symm hab) (by simpa using hstep a)
  simpa [swap_apply_of_ne_of_ne ha hb] using hstep x

/-- A transposition adds at most one cycle. -/
theorem numCycles_mul_swap_le : (τ * swap a b).numCycles ≤ τ.numCycles + 1 :=
  (Setoid.natCard_quotient_le_glue_add_one _ a b).trans
    (Nat.add_le_add_right (Setoid.natCard_quotient_le (τ.sameCycle_setoid_le_glue_mul_swap a b)) 1)

variable {τ a b}

/-- A transposition of points in different cycles puts them in one cycle. -/
theorem sameCycle_mul_swap (h : ¬ τ.SameCycle a b) : (τ * swap a b).SameCycle a b := by
  have key : ∀ k : ℕ, (τ * swap a b).SameCycle a b ∨
      ((τ * swap a b) ^ (k + 1)) a = (τ ^ (k + 1)) b := fun k => by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rcases ih with ih | ih
      · exact Or.inl ih
      have hb : τ.SameCycle b ((τ ^ (k + 1)) b) := ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩
      by_cases hxb : (τ ^ (k + 1)) b = b
      · exact Or.inl ⟨(k + 1 : ℕ), by rw [zpow_natCast, ih, hxb]⟩
      have hxa : (τ ^ (k + 1)) b ≠ a := fun he => h (he ▸ hb).symm
      exact Or.inr (by rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply,
        swap_apply_of_ne_of_ne hxa hxb, ← Perm.mul_apply, ← pow_succ'])
  have hn := orderOf_pos τ
  rcases key (orderOf τ - 1) with h' | h'
  · exact h'
  · rw [Nat.sub_add_cancel hn, pow_orderOf_eq_one] at h'
    exact ⟨(orderOf τ : ℕ), by rw [zpow_natCast]; exact h'⟩

/-- A transposition of points in different cycles loses one cycle. -/
theorem numCycles_mul_swap_add_one_le (h : ¬ τ.SameCycle a b) :
    (τ * swap a b).numCycles + 1 ≤ τ.numCycles := by
  have hle : (SameCycle.setoid τ).glue a b ≤ SameCycle.setoid (τ * swap a b) := by
    have hτ : SameCycle.setoid τ ≤ SameCycle.setoid (τ * swap a b) := fun x y hxy => by
      have := τ.sameCycle_setoid_le_glue_mul_swap a b hxy
      rwa [Setoid.glue_of_rel (sameCycle_mul_swap h :
        SameCycle.setoid (τ * swap a b) a b)] at this
    rintro x y (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [hτ h', SameCycle.trans (hτ h₁) (SameCycle.trans (sameCycle_mul_swap h) (hτ h₂)),
      SameCycle.trans (hτ h₁) (SameCycle.trans (sameCycle_mul_swap h).symm (hτ h₂))]
  exact (Nat.add_le_add_right (Setoid.natCard_quotient_le hle) 1).trans_eq
    (Setoid.natCard_quotient_glue_add_one h)

/-- **The count.** Some equivalence relation contains the steps of `σ` and the pairs of the
involution `f`, and the cycles of `σ * f` and `σ` are at most half the points moved by `f` and
twice its classes. -/
theorem exists_setoid_two_mul_numCycles_mul_add_le (σ : Perm α) :
    ∀ {f : Perm α}, Function.Involutive f → ∃ r : Setoid α, (∀ x, r x (σ x)) ∧ (∀ x, r x (f x)) ∧
      SameCycle.setoid (σ * f) ≤ r ∧
      2 * ((σ * f).numCycles + σ.numCycles) ≤
        Nat.card {x // f x ≠ x} + 4 * Nat.card (Quotient r) := by
  suffices ∀ (n : ℕ) (f : Perm α), Nat.card {x // f x ≠ x} = n → Function.Involutive f →
      ∃ r : Setoid α, (∀ x, r x (σ x)) ∧ (∀ x, r x (f x)) ∧ SameCycle.setoid (σ * f) ≤ r ∧
        2 * ((σ * f).numCycles + σ.numCycles) ≤
          Nat.card {x // f x ≠ x} + 4 * Nat.card (Quotient r) from fun {f} hf => this _ f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn hf
    by_cases hfix : ∀ x, f x = x
    · obtain rfl : f = 1 := Perm.ext hfix
      refine ⟨SameCycle.setoid σ, fun x => sameCycle_apply_right.2 (SameCycle.refl _ x),
        fun x => SameCycle.refl σ x, by rw [mul_one], ?_⟩
      rw [mul_one]
      show 2 * (σ.numCycles + σ.numCycles) ≤ _ + 4 * σ.numCycles
      omega
    push Not at hfix
    obtain ⟨a, ha⟩ := hfix
    set g := f * swap a (f a) with hg
    have hga : g a = a := by simp [g, hf a]
    have hgb : g (f a) = f a := by simp [g]
    have hgx : ∀ {x}, x ≠ a → x ≠ f a → g x = f x := fun h₁ h₂ => by
      simp [g, swap_apply_of_ne_of_ne h₁ h₂]
    have hginv : Function.Involutive g := fun x => by
      by_cases h₁ : x = a
      · rw [h₁, hga, hga]
      by_cases h₂ : x = f a
      · rw [h₂, hgb, hgb]
      rw [hgx h₁ h₂, hgx (fun e => h₂ (by rw [← e, hf])) (fun e => h₁ (f.injective e)), hf]
    have hcard : Nat.card {x // g x ≠ x} + 2 = Nat.card {x // f x ≠ x} := by
      have := Fintype.ofFinite α
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [show Finset.univ.filter (fun x => f x ≠ x) =
        Finset.univ.filter (fun x => g x ≠ x) ∪ {a, f a} by
          ext x
          by_cases h₁ : x = a
          · simp [h₁, ha, hga]
          by_cases h₂ : x = f a
          · simp [h₂, hgb, hf a, Ne.symm ha]
          simp [h₁, h₂, hgx h₁ h₂],
        Finset.card_union_of_disjoint (by simp [Finset.disjoint_right, hga, hgb]),
        Finset.card_pair (Ne.symm ha)]
    obtain ⟨r, hrσ, hrg, hle, hcount⟩ := ih _ (by omega) g rfl hginv
    have hσf : σ * f = σ * g * swap a (f a) := by rw [hg, mul_assoc, mul_assoc, swap_mul_self,
      mul_one]
    have hrf : ∀ x, r.glue a (f a) x (f x) := fun x => by
      by_cases h₁ : x = a
      · rw [h₁]; exact Setoid.glue_rel r a (f a)
      by_cases h₂ : x = f a
      · rw [h₂, hf]; exact (r.glue a (f a)).symm (Setoid.glue_rel r a (f a))
      exact Setoid.le_glue r _ _ (hgx h₁ h₂ ▸ hrg x)
    refine ⟨r.glue a (f a), fun x => Setoid.le_glue r _ _ (hrσ x), hrf,
      sameCycle_setoid_le fun x => (r.glue a (f a)).trans (hrf x)
        (Setoid.le_glue r _ _ (hrσ (f x))), ?_⟩
    by_cases hab : r a (f a)
    · rw [Setoid.glue_of_rel hab, hσf]
      have := numCycles_mul_swap_le (σ * g) a (f a)
      omega
    · have := numCycles_mul_swap_add_one_le (τ := σ * g) fun h => hab (hle h)
      have := Setoid.natCard_quotient_glue_add_one hab
      rw [hσf]
      omega

/-- **Euler's inequality for a connected map.** If an involution without fixed points and a
permutation have only one class together, the cycles obey `V - E + F ≤ 2`. -/
theorem two_mul_numCycles_mul_add_le {σ f : Perm α} (hf : Function.Involutive f)
    (hfix : ∀ x, f x ≠ x)
    (hconn : ∀ r : Setoid α, (∀ x, r x (σ x)) → (∀ x, r x (f x)) → ∀ x y, r x y) :
    2 * ((σ * f).numCycles + σ.numCycles) ≤ Nat.card α + 4 := by
  obtain ⟨r, hσ, hr, -, h⟩ := exists_setoid_two_mul_numCycles_mul_add_le σ hf
  have hone : Nat.card (Quotient r) ≤ 1 := Finite.card_le_one_iff_subsingleton.2
    ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (hconn r hσ hr x y)⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hfix)] at h
  omega

end Equiv.Perm
