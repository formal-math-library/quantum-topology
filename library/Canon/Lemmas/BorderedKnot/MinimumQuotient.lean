/-
The quotient module behind the bimodule of a leftmost minimum, and its retraction.
-/
import Canon.Lemmas.BorderedKnot.MinimumStates
import Canon.Lemmas.BorderedKnot.PerturbationRelation
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The quotient module of a leftmost minimum

The elements whose left state contains the interval `1` and not `0`, up to those with weight at
both of the first two points, form a complex with the differential `d + U₁C₂`, and a right module
by multiplication.  A homotopy moves a full turn at one of the two points to or from the exterior
generator `C₂`; it retracts the complex onto the elements of two kinds at the first two points,
those of `R₂` and those of `L₁C₂`.  Homological perturbation then gives the operations of the
minimum.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumQuotient.homotopy_relation`: the retraction.
* `BorderedKnot.MinimumQuotient.module_relation`: the quotient is a module.
* `BorderedKnot.MinimumQuotient.transfer_relation`: the transferred operations satisfy the
  relation.
-/

open Finsupp

namespace BorderedKnot.MinimumQuotient

open SliceState SlicePure Coefficients

/-- The upward leg of a leftmost minimum; `r` says whether it is the right one. -/
abbrev up (r : Bool) : ℕ := bif r then 2 else 1

/-- The downward leg of a leftmost minimum. -/
abbrev dn (r : Bool) : ℕ := bif r then 1 else 2

/-- The two legs are the first two points. -/
theorem legs (r : Bool) : (up r = 2 ∧ dn r = 1) ∨ (up r = 1 ∧ dn r = 2) := by
  cases r <;> simp [up, dn]

/-- The legs differ. -/
theorem up_ne_dn (r : Bool) : up r ≠ dn r := by
  cases r <;> simp [up, dn]

/-- The upward leg is one of the first two points, and the downward leg is the other. -/
theorem up_cases (r : Bool) : (up r = 1 ∨ up r = 2) ∧ 3 - up r = dn r := by
  cases r <;> simp [up, dn]

/-- The downward leg is one of the first two points, and the upward leg is the other. -/
theorem dn_cases (r : Bool) : (dn r = 1 ∨ dn r = 2) ∧ 3 - dn r = up r := by
  cases r <;> simp [up, dn]

attribute [local simp] up_ne_dn

/-- The legs differ, in the other order. -/
theorem dn_ne_up (r : Bool) : dn r ≠ up r := (up_ne_dn r).symm

attribute [local simp] dn_ne_up

/-- Admissible data: a pure element whose weights have the parities of the counts and which has
no exterior generator at the first point. -/
structure Adm (r : Bool) (n : ℕ) (p : SlicePure) : Prop where
  pure : IsPure n p
  parity : ∀ t, Even ((p.weight t : ℤ) - (countFrom p.left t - countFrom p.right t))
  notMem : dn r ∉ p.gens

/-- The basis of the quotient. -/
abbrev Kept (r : Bool) (n : ℕ) := {p : SlicePure // Adm r n p ∧ LeftLifted p ∧ ¬ Lost n p}

/-- The retained basis: the kinds of `R₂` and of `L₁C₂` at the first two points. -/
def Core (r : Bool) (p : SlicePure) : Prop :=
  (up r ∈ p.gens ∧ p.weight (dn r) = 1 ∧ p.weight (up r) = 0) ∨
    (up r ∉ p.gens ∧ p.weight (dn r) = 0 ∧ p.weight (up r) = 1)

/-- The basis of the retract. -/
abbrev Retained (r : Bool) (n : ℕ) := {k : Kept r n // Core r k.1}

/-- The class of an element. -/
noncomputable def cls (r : Bool) (n : ℕ) (p : SlicePure) : Kept r n →₀ ZMod 2 :=
  open Classical in if h : Adm r n p ∧ LeftLifted p ∧ ¬ Lost n p then single ⟨p, h⟩ 1 else 0

/-- The element with one exterior generator replaced by a full turn. -/
def turn (j : ℕ) (p : SlicePure) : SlicePure :=
  ⟨p.left, p.right, raise j p.weight, p.gens.erase j⟩

/-- The element times `U₁C₂`. -/
def twist (r : Bool) (p : SlicePure) : SlicePure :=
  ⟨p.left, p.right, raise (dn r) p.weight, insert (up r) p.gens⟩

/-- The composite of two elements. -/
def comp (p a : SlicePure) : SlicePure :=
  ⟨p.left, a.right, fun t => p.weight t + a.weight t, p.gens ∪ a.gens⟩

/-- The doubled weight with one full turn less at `j`. -/
def lower (j : ℕ) (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  W t - if t = j then 2 else 0

/-- The differential `d + U₁C₂` on an element. -/
noncomputable def bdry (r : Bool) (n : ℕ) (p : SlicePure) : Kept r n →₀ ZMod 2 :=
  ∑ j ∈ p.gens, cls r n (turn j p) + if up r ∈ p.gens then 0 else cls r n (twist r p)

/-- An element times an element on the right. -/
noncomputable def act (r : Bool) (n : ℕ) (p a : SlicePure) : Kept r n →₀ ZMod 2 :=
  if p.right = a.left ∧ Disjoint p.gens a.gens then cls r n (comp p a) else 0

/-- The homotopy on an element. -/
noncomputable def hom (r : Bool) (n : ℕ) (p : SlicePure) : Kept r n →₀ ZMod 2 :=
  if up r ∉ p.gens ∧ p.weight (dn r) = 0 ∧ 2 ≤ p.weight (up r) then
    cls r n ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩
  else if up r ∈ p.gens ∧ p.weight (up r) = 0 ∧ 2 ≤ p.weight (dn r) then
    cls r n ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩
  else 0

variable {r : Bool} {n : ℕ} {p q a b : SlicePure}

/-- Elements are equal when their data are. -/
theorem pure_ext (hl : p.left = q.left) (hr : p.right = q.right)
    (hw : ∀ t, p.weight t = q.weight t) (hg : p.gens = q.gens) : p = q := by
  obtain ⟨pl, pr, pw, pg⟩ := p
  obtain ⟨ql, qr, qw, qg⟩ := q
  simp only at hl hr hw hg
  obtain rfl : pw = qw := funext hw
  subst hl hr hg
  rfl

/-- A derivative is admissible. -/
theorem Adm.turn (h : Adm r n p) (j : ℕ) : Adm r n (turn j p) where
  pure := h.pure.raise j _
  parity t := by
    show Even ((raise j p.weight t : ℤ) - _)
    simp only [SlicePure.raise, MinimumQuotient.turn]
    push_cast
    rw [show (p.weight t : ℤ) + (if t = j then 2 else 0) -
      (countFrom p.left t - countFrom p.right t) = (p.weight t : ℤ) -
        (countFrom p.left t - countFrom p.right t) + (if t = j then 2 else 0) by omega]
    exact (h.parity t).add (by split <;> decide)
  notMem := fun hm => h.notMem (Finset.mem_of_mem_erase hm)

/-- The twist is admissible. -/
theorem Adm.twist (h : Adm r n p) : Adm r n (twist r p) where
  pure := h.pure.raise (dn r) _
  parity := (h.turn (dn r)).parity
  notMem := by simp [MinimumQuotient.twist, h.notMem]

/-- A composite is admissible. -/
theorem Adm.comp (hp : Adm r n p) (ha : Adm r n a) (h : p.right = a.left) :
    Adm r n (comp p a) where
  pure := hp.pure.comp ha.pure h _
  parity t := by
    have e : ((p.weight t + a.weight t : ℕ) : ℤ) - (countFrom p.left t - countFrom a.right t) =
        ((p.weight t : ℤ) - (countFrom p.left t - countFrom p.right t)) +
          ((a.weight t : ℤ) - (countFrom a.left t - countFrom a.right t)) := by
      rw [h]; push_cast; omega
    exact e ▸ (hp.parity t).add (ha.parity t)
  notMem := by simp [MinimumQuotient.comp, hp.notMem, ha.notMem]

/-- The class of a dropped element is zero. -/
theorem cls_of_lost (h : Lost n p) : cls r n p = 0 :=
  dif_neg fun hh => hh.2.2 h

/-- The class of an element with weight at both of the first two points is zero. -/
theorem cls_of_both (h1 : 1 ≤ p.weight (dn r)) (h2 : 1 ≤ p.weight (up r)) : cls r n p = 0 :=
  cls_of_lost <| Or.inr <| by
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h2 <;> rw [e'] at h1 <;> omega

/-- The class of a kept element. -/
theorem cls_kept (k : Kept r n) : cls r n k.1 = single k 1 :=
  dif_pos k.2

/-- The homotopy lowers an admissible element to an admissible one. -/
theorem adm_lower (hp : Adm r n p) (hl : LeftLifted p) {i : ℕ} (hi : i = 1 ∨ i = 2)
    (h2 : 2 ≤ p.weight i) (h0 : p.weight (3 - i) = 0) {J : Finset ℕ} (hJ : dn r ∉ J) :
    Adm r n ⟨p.left, p.right, lower i p.weight, J⟩ := by
  obtain ⟨g1, g2⟩ := hl.gap_eq hp.pure
  have hb : ∀ a, 0 ≤ ind p.right a ∧ ind p.right a ≤ 1 := fun a => by
    unfold ind; split <;> norm_num
  have := hb 0
  have := hb 1
  refine ⟨⟨hp.pure.left_le, hp.pure.right_le, hp.pure.card_eq, fun t => ?_⟩, fun t => ?_, hJ⟩
  · by_cases ht : t = i
    · subst ht
      obtain ⟨r, hr⟩ := hp.parity t
      have := hp.pure.min_le (3 - t)
      rw [h0] at this
      rw [abs_le] at this ⊢
      simp only [lower, if_true]
      rcases hi with rfl | rfl <;> simp only [show 3 - 1 = 2 from rfl,
        show 3 - 2 = 1 from rfl] at this <;> omega
    · simpa [lower, ht] using hp.pure.min_le t
  · obtain ⟨r, hr⟩ := hp.parity t
    by_cases ht : t = i
    · subst ht
      exact ⟨r - 1, by simp only [lower, if_true]; omega⟩
    · exact ⟨r, by simpa [lower, ht] using hr⟩

/-- The differential passes to classes. -/
theorem spread_bdry (hp : Adm r n p) (hl : LeftLifted p) :
    spread (fun k : Kept r n => bdry r n k.1) (cls r n p) = bdry r n p := by
  by_cases h : Lost n p
  · have h1 : ∀ j, cls r n (turn j p) = 0 := fun j => cls_of_lost (h.raise hp.pure j _)
    have h2 : cls r n (twist r p) = 0 := cls_of_lost (h.raise hp.pure (dn r) _)
    simp [cls_of_lost h, bdry, h1, h2]
  · rw [cls, dif_pos ⟨hp, hl, h⟩, spread_single]

/-- Multiplication passes to classes. -/
theorem spread_act (hp : Adm r n p) (hl : LeftLifted p) (ha : IsPure n a) :
    spread (fun k : Kept r n => act r n k.1 a) (cls r n p) = act r n p a := by
  by_cases h : Lost n p
  · rw [cls_of_lost h, map_zero, act]
    split_ifs with hd
    · exact (cls_of_lost (h.comp hp.pure ha hd.1 _)).symm
    · rfl
  · rw [cls, dif_pos ⟨hp, hl, h⟩, spread_single]

/-- The homotopy passes to classes. -/
theorem spread_hom (hp : Adm r n p) (hl : LeftLifted p) :
    spread (fun k : Kept r n => hom r n k.1) (cls r n p) = hom r n p := by
  by_cases h : Lost n p
  · rw [cls_of_lost h, map_zero, hom]
    have key : ∀ i J, i = 1 ∨ i = 2 → 2 ≤ p.weight i → p.weight (3 - i) = 0 → dn r ∉ J →
        cls r n ⟨p.left, p.right, lower i p.weight, J⟩ = 0 := by
      intro i J hi h2 h0 hJ
      refine cls_of_lost (Or.inl ((vanishes_congr_high hl hp.pure
        (adm_lower hp hl hi h2 h0 hJ).pure rfl rfl ?_ ?_ fun t ht => ?_).2 ?_))
      · rcases hi with rfl | rfl
        · exact Or.inr h0
        · exact Or.inl h0
      · rcases hi with rfl | rfl
        · exact Or.inr (by simpa [lower] using h0)
        · exact Or.inl (by simpa [lower] using h0)
      · simp [lower, show t ≠ i by omega]
      · rcases h with h | h
        · exact h
        · rcases hi with rfl | rfl <;> simp only [show 3 - 1 = 2 from rfl,
            show 3 - 2 = 1 from rfl] at h0 <;> omega
    split_ifs with h1 h2
    · exact (key (up r) _ (up_cases r).1 h1.2.2 (by rw [(up_cases r).2]; exact h1.2.1)
        (by simp [hp.notMem])).symm
    · exact (key (dn r) _ (dn_cases r).1 h2.2.2 (by rw [(dn_cases r).2]; exact h2.2.1)
        (by simp [hp.notMem])).symm
    · rfl
  · rw [cls, dif_pos ⟨hp, hl, h⟩, spread_single]

/-- A sum over ordered pairs of distinct elements of a symmetric function vanishes. -/
theorem sum_erase_symm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (s : Finset ℕ)
    (f : ℕ → ℕ → V) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = f j i) :
    ∑ j ∈ s, ∑ i ∈ s.erase j, f i j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 : ∑ j ∈ s, ∑ i ∈ (insert x s).erase j, f i j =
        ∑ j ∈ s, f x j + ∑ j ∈ s, ∑ i ∈ s.erase j, f i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : x ≠ j := fun e => hx (e ▸ hj)
      rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (by simp [hx])]
    rw [Finset.sum_insert hx, Finset.erase_insert hx, h1,
      ih fun i hi j hj => hf i (by simp [hi]) j (by simp [hj]), add_zero]
    rw [show ∑ i ∈ s, f i x = ∑ j ∈ s, f x j from Finset.sum_congr rfl fun i hi =>
      hf i (by simp [hi]) x (by simp) (fun e => hx (e ▸ hi))]
    exact ZModModule.add_self _

/-- The differential with the term at the second point singled out. -/
theorem bdry_eq (p : SlicePure) : bdry r n p = ∑ j ∈ p.gens.erase (up r), cls r n (turn j p) +
    cls r n (if up r ∈ p.gens then turn (up r) p else twist r p) := by
  unfold bdry
  by_cases h : up r ∈ p.gens
  · rw [if_pos h, if_pos h, add_zero, ← Finset.add_sum_erase _ _ h, add_comm]
  · rw [if_neg h, if_neg h, Finset.erase_eq_of_notMem h]

/-- The differential squares to zero. -/
theorem spread_bdry_bdry (hp : Adm r n p) (hl : LeftLifted p) :
    spread (fun k : Kept r n => bdry r n k.1) (bdry r n p) = 0 := by
  set s : SlicePure → SlicePure := fun u => if up r ∈ u.gens then turn (up r) u else twist r u with hs
  have hadm : ∀ u, Adm r n u → Adm r n (s u) := fun u hu => by
    simp only [hs]; split_ifs <;> [exact hu.turn (up r); exact hu.twist]
  have hsl : LeftLifted (s p) := by
    simp only [hs, LeftLifted, turn, twist]; split_ifs <;> exact hl
  have hg : (s p).gens.erase (up r) = p.gens.erase (up r) := by
    simp only [hs, turn, twist]; split_ifs <;> simp
  have hlt : ∀ j, LeftLifted (turn j p) := fun j => hl
  have hcomm : ∀ j ∈ p.gens.erase (up r), s (turn j p) = turn j (s p) := by
    intro j hj
    obtain ⟨hj2, hj⟩ := Finset.mem_erase.1 hj
    by_cases h : up r ∈ p.gens
    · have : up r ∈ (turn j p).gens := Finset.mem_erase.2 ⟨Ne.symm hj2, h⟩
      simp only [hs, h, this, if_true]
      exact pure_ext rfl rfl (fun t => by simp only [turn, raise]; omega)
        (Finset.erase_right_comm)
    · have : up r ∉ (turn j p).gens := fun hh => h (Finset.mem_of_mem_erase hh)
      simp only [hs, h, this, if_false]
      exact pure_ext rfl rfl (fun t => by simp only [turn, twist, raise]; omega)
        (Finset.erase_insert_of_ne (Ne.symm hj2)).symm
  have hss : cls r n (s (s p)) = 0 := by
    refine cls_of_both ?_ ?_
    all_goals
      by_cases h : up r ∈ p.gens <;> simp [hs, h, turn, twist, raise]
  rw [bdry_eq, map_add, map_sum, Finset.sum_congr rfl fun j _ =>
    (spread_bdry (hp.turn j) (hlt j)).trans (bdry_eq _), spread_bdry (hadm p hp) hsl, bdry_eq,
    Finset.sum_add_distrib, hg]
  rw [show cls r n (if up r ∈ (s p).gens then turn (up r) (s p) else twist r (s p)) = 0 from hss, add_zero,
    add_assoc, Finset.sum_congr rfl fun j hj => (show cls r n (if up r ∈ (turn j p).gens then
      turn (up r) (turn j p) else twist r (turn j p)) = cls r n (turn j (s p)) by rw [← hcomm j hj]),
    ZModModule.add_self, add_zero]
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr
    (show (turn j p).gens.erase (up r) = (p.gens.erase (up r)).erase j from Finset.erase_right_comm)
    fun i _ => rfl]
  refine sum_erase_symm _ _ fun i _ j _ _ => congrArg (cls r n) (pure_ext rfl rfl
    (fun t => by simp only [turn, raise]; omega) ?_)
  exact Finset.erase_right_comm

/-- The homotopy gives a retraction onto the retained basis. -/
theorem homotopy_relation (k : Kept r n) :
    spread (fun k : Kept r n => bdry r n k.1) (hom r n k.1) +
      spread (fun k : Kept r n => hom r n k.1) (bdry r n k.1) + single k 1 =
    open Classical in if Core r k.1 then single k 1 else 0 := by
  classical
  obtain ⟨p, hp, hl, hk⟩ := k
  have hlt : ∀ j, LeftLifted (turn j p) := fun j => hl
  have hltw : LeftLifted (twist r p) := hl
  have hboth : p.weight (dn r) = 0 ∨ p.weight (up r) = 0 := by
    by_contra hh
    refine hk (Or.inr ?_)
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hh <;> omega
  have hne : ∀ j ∈ p.gens.erase (up r), j ≠ dn r ∧ j ≠ up r := fun j hj =>
    ⟨fun e => hp.notMem (e ▸ Finset.mem_of_mem_erase hj), (Finset.mem_erase.1 hj).1⟩
  have hmem : ∀ j ∈ p.gens.erase (up r), (up r ∈ (turn j p).gens ↔ up r ∈ p.gens) := fun j hj => by
    simp [turn, Ne.symm (hne j hj).2]
  have hw : ∀ j ∈ p.gens.erase (up r),
      (turn j p).weight (dn r) = p.weight (dn r) ∧ (turn j p).weight (up r) = p.weight (up r) := fun j hj => by
    simp [turn, raise, Ne.symm (hne j hj).1, Ne.symm (hne j hj).2]
  have e₁ : ∀ q : Kept r n, cls r n q.1 = single q 1 := cls_kept
  show spread (fun k : Kept r n => bdry r n k.1) (hom r n p) +
      spread (fun k : Kept r n => hom r n k.1) (bdry r n p) + _ = if Core r p then _ else 0
  rw [← e₁ ⟨p, hp, hl, hk⟩, bdry_eq, map_add, map_sum,
    Finset.sum_congr rfl fun j _ => spread_hom (hp.turn j) (hlt j)]
  by_cases h2 : up r ∈ p.gens
  · rw [if_pos h2, spread_hom (hp.turn (up r)) (hlt 2)]
    by_cases hA : p.weight (up r) = 0 ∧ 2 ≤ p.weight (dn r)
    · -- a full turn at the first point is traded for the generator
      have hq : Adm r n ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩ :=
        adm_lower hp hl (dn_cases r).1 hA.2 (by rw [(dn_cases r).2]; exact hA.1)
          (by simp [hp.notMem])
      rw [if_neg fun h => by rcases h with h | h <;> [omega; exact h.1 h2],
        show hom r n p = cls r n ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩ by
          simp [hom, h2, hA.1, hA.2],
        spread_bdry hq hl, bdry_eq]
      simp only [Finset.erase_idem, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        if_false]
      rw [show hom r n (turn (up r) p) = 0 by
          have : 2 ≤ p.weight (dn r) := hA.2
          simp [hom, turn, raise, h2]; omega,
        show cls r n (twist r ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩) = cls r n p from
          congrArg (cls r n) (pure_ext rfl rfl
            (fun t => by simp only [twist, raise, lower]; split_ifs with e <;> [subst e; skip] <;> omega)
            (Finset.insert_erase h2))]
      rw [Finset.sum_congr rfl fun j hj => (show hom r n (turn j p) = cls r n (turn j
        ⟨p.left, p.right, lower (dn r) p.weight, p.gens.erase (up r)⟩) by
          obtain ⟨w1, w2⟩ := hw j hj
          rw [hom, if_neg (by simp [(hmem j hj).2 h2]),
            if_pos ⟨(hmem j hj).2 h2, w2.trans hA.1, by rw [w1]; exact hA.2⟩]
          exact congrArg (cls r n) (pure_ext rfl rfl (fun t => by
            simp only [turn, raise, lower]
            split_ifs with e1 e2 <;> first | omega | (exfalso; exact (hne j hj).1 (by omega)))
            Finset.erase_right_comm))]
      abel_nf
      simp [two_zsmul, ZModModule.add_self]
    · rw [show hom r n p = 0 by simp [hom, h2]; omega, map_zero, zero_add,
        Finset.sum_eq_zero fun j hj => (show hom r n (turn j p) = 0 by
          obtain ⟨w1, w2⟩ := hw j hj
          simp [hom, (hmem j hj).2 h2, w1, w2]; omega), zero_add]
      by_cases hB : p.weight (dn r) = 0
      · rw [if_neg fun h => by rcases h with h | h <;> [omega; exact h.1 h2],
          show hom r n (turn (up r) p) = cls r n p by
            rw [hom, if_pos (by simp [turn, raise, hB])]
            exact congrArg (cls r n) (pure_ext rfl rfl
              (fun t => by simp only [turn, raise, lower]; omega) (Finset.insert_erase h2))]
        exact ZModModule.add_self _
      · rw [if_pos (show Core r p from Or.inl ⟨h2, by omega, by omega⟩),
          show hom r n (turn (up r) p) = 0 by simp [hom, turn, raise, hB], zero_add]
  · rw [if_neg h2, spread_hom hp.twist hltw]
    by_cases hA : p.weight (dn r) = 0 ∧ 2 ≤ p.weight (up r)
    · -- a full turn at the second point is traded for the generator
      have hq : Adm r n ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩ :=
        adm_lower hp hl (up_cases r).1 hA.2 (by rw [(up_cases r).2]; exact hA.1)
          (by simp [hp.notMem])
      rw [if_neg fun h => by rcases h with h | h <;> [exact h2 h.1; omega],
        show hom r n p = cls r n ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩ by
          simp [hom, h2, hA.1, hA.2],
        spread_bdry hq hl, bdry_eq]
      simp only [Finset.mem_insert_self, if_true, Finset.erase_insert h2,
        Finset.erase_eq_of_notMem h2]
      rw [show hom r n (twist r p) = 0 by
          have : 2 ≤ p.weight (up r) := hA.2
          simp [hom, twist, raise, hA.1]; omega,
        show cls r n (turn (up r) ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩) = cls r n p from
          congrArg (cls r n) (pure_ext rfl rfl
            (fun t => by simp only [turn, raise, lower]; split_ifs with e <;> [subst e; skip] <;> omega)
            (Finset.erase_insert h2))]
      rw [Finset.sum_congr rfl fun j hj => (show hom r n (turn j p) = cls r n (turn j
        ⟨p.left, p.right, lower (up r) p.weight, insert (up r) p.gens⟩) by
          have hj' : j ∈ p.gens.erase (up r) := Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hj), hj⟩
          obtain ⟨w1, w2⟩ := hw j hj'
          rw [hom, if_pos ⟨fun h => h2 ((hmem j hj').1 h), w1.trans hA.1,
            by rw [w2]; exact hA.2⟩]
          exact congrArg (cls r n) (pure_ext rfl rfl (fun t => by
            simp only [turn, raise, lower]
            split_ifs with e1 e2 <;> first | omega | (exfalso; exact (hne j hj').2 (by omega)))
            (Finset.erase_insert_of_ne (hne j hj').2.symm).symm))]
      abel_nf
      simp [two_zsmul, ZModModule.add_self]
    · rw [show hom r n p = 0 by simp [hom, h2]; omega, map_zero, zero_add,
        Finset.sum_eq_zero fun j hj => (show hom r n (turn j p) = 0 by
          obtain ⟨w1, w2⟩ := hw j hj
          have : up r ∉ (turn j p).gens := fun h => h2 ((hmem j hj).1 h)
          simp [hom, this, w1, w2]; omega), zero_add]
      by_cases hB : p.weight (up r) = 0
      · rw [if_neg fun h => by rcases h with h | h <;> [exact h2 h.1; omega],
          show hom r n (twist r p) = cls r n p by
            rw [hom, if_neg (by simp [twist]), if_pos (by simp [twist, raise, hB])]
            exact congrArg (cls r n) (pure_ext rfl rfl
              (fun t => by simp only [twist, raise, lower]; omega) (Finset.erase_insert h2))]
        exact ZModModule.add_self _
      · rw [if_pos (show Core r p from Or.inr ⟨h2, by omega, by omega⟩),
          show hom r n (twist r p) = 0 by simp [hom, twist, raise, hB], zero_add]

/-- The Leibniz rule of the differential and multiplication. -/
theorem bdry_act (hp : Adm r n p) (hl : LeftLifted p) (ha : Adm r n a) :
    spread (fun k : Kept r n => bdry r n k.1) (act r n p a) =
      spread (fun k : Kept r n => act r n k.1 a) (bdry r n p) + ∑ j ∈ a.gens, act r n p (turn j a) := by
  classical
  have e0 : spread (fun k : Kept r n => act r n k.1 a) (bdry r n p) =
      ∑ j ∈ p.gens, act r n (turn j p) a + if up r ∈ p.gens then 0 else act r n (twist r p) a := by
    rw [bdry, map_add, map_sum, Finset.sum_congr rfl fun j _ =>
      spread_act (hp.turn j) (show LeftLifted (turn j p) from hl) ha.pure]
    split_ifs
    · rw [map_zero]
    · rw [spread_act hp.twist (show LeftLifted (twist r p) from hl) ha.pure]
  rw [e0]
  by_cases h : p.right = a.left
  swap
  · have h1 : ∀ j, act r n (turn j p) a = 0 := fun j => if_neg fun hh => h hh.1
    have h2 : ∀ j, act r n p (turn j a) = 0 := fun j => if_neg fun hh => h hh.1
    have h3 : act r n (twist r p) a = 0 := if_neg fun hh => h hh.1
    have h4 : act r n p a = 0 := if_neg fun hh => h hh.1
    simp [h1, h2, h3, h4]
  by_cases hd : Disjoint p.gens a.gens
  · have h1 : ∀ j ∈ p.gens, act r n (turn j p) a = cls r n (turn j (comp p a)) := fun j hj => by
      rw [act, if_pos ⟨h, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd⟩]
      refine congrArg (cls r n) (pure_ext rfl rfl (fun t => by simp only [turn, comp, raise]; omega) ?_)
      show p.gens.erase j ∪ a.gens = (p.gens ∪ a.gens).erase j
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hd hj)]
    have h2 : ∀ j ∈ a.gens, act r n p (turn j a) = cls r n (turn j (comp p a)) := fun j hj => by
      rw [act, if_pos ⟨h, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd⟩]
      refine congrArg (cls r n) (pure_ext rfl rfl (fun t => by simp only [turn, comp, raise]; omega) ?_)
      show p.gens ∪ a.gens.erase j = (p.gens ∪ a.gens).erase j
      rw [Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hd hj)]
    have h3 : (if up r ∈ p.gens then 0 else act r n (twist r p) a) =
        if up r ∈ (comp p a).gens then 0 else cls r n (twist r (comp p a)) := by
      by_cases hp2 : up r ∈ p.gens
      · simp [hp2, comp]
      by_cases ha2 : up r ∈ a.gens
      · rw [if_neg hp2, if_pos (by simp [comp, ha2]), act, if_neg fun hh =>
          Finset.disjoint_left.1 hh.2 (by simp [twist]) ha2]
      · rw [if_neg hp2, if_neg (by simp [comp, hp2, ha2]), act,
          if_pos ⟨h, Finset.disjoint_insert_left.2 ⟨ha2, hd⟩⟩]
        exact congrArg (cls r n) (pure_ext rfl rfl
          (fun t => by simp only [twist, comp, raise]; omega) (Finset.insert_union _ _ _))
    rw [act, if_pos ⟨h, hd⟩, spread_bdry (hp.comp ha h) (show LeftLifted (comp p a) from hl),
      Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, h3, bdry]
    simp only [comp, Finset.sum_union hd]
    abel
  · have h1 : ∑ j ∈ p.gens, act r n (turn j p) a = ∑ j ∈ p.gens ∩ a.gens, act r n (turn j p) a := by
      refine (Finset.sum_subset Finset.inter_subset_left fun j hj hj' => if_neg fun hh => hd ?_).symm
      have hja : j ∉ a.gens := fun hh' => hj' (Finset.mem_inter.2 ⟨hj, hh'⟩)
      have := hh.2
      simp only [turn] at this
      rw [← Finset.insert_erase hj, Finset.disjoint_insert_left]
      exact ⟨hja, this⟩
    have h2 : ∑ j ∈ a.gens, act r n p (turn j a) = ∑ j ∈ p.gens ∩ a.gens, act r n p (turn j a) := by
      refine (Finset.sum_subset Finset.inter_subset_right fun j hj hj' => if_neg fun hh => hd ?_).symm
      have hjp : j ∉ p.gens := fun hh' => hj' (Finset.mem_inter.2 ⟨hh', hj⟩)
      have := hh.2
      simp only [turn] at this
      rw [← Finset.insert_erase hj, Finset.disjoint_insert_right]
      exact ⟨hjp, this⟩
    have h3 : (if up r ∈ p.gens then 0 else act r n (twist r p) a) = 0 := by
      split_ifs
      · rfl
      · exact if_neg fun hh => hd (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hh.2)
    have h4 : ∀ j ∈ p.gens ∩ a.gens, act r n (turn j p) a = act r n p (turn j a) := fun j hj => by
      obtain ⟨hjp, hja⟩ := Finset.mem_inter.1 hj
      have hiff : Disjoint (p.gens.erase j) a.gens ↔ Disjoint p.gens (a.gens.erase j) :=
        Finset.disjoint_erase_comm
      rw [act, act]
      by_cases hh : p.right = a.left ∧ Disjoint p.gens (a.gens.erase j)
      · rw [if_pos (show p.right = (turn j a).left ∧ Disjoint p.gens (turn j a).gens from hh),
          if_pos (show (turn j p).right = a.left ∧ Disjoint (turn j p).gens a.gens from
            ⟨hh.1, hiff.2 hh.2⟩)]
        refine congrArg (cls r n) (pure_ext rfl rfl (fun t => by simp only [comp, turn, raise]; omega) ?_)
        ext t
        simp only [comp, turn, Finset.mem_union, Finset.mem_erase]
        grind
      · rw [if_neg (show ¬ (p.right = (turn j a).left ∧ Disjoint p.gens (turn j a).gens) from hh),
          if_neg fun h' : (turn j p).right = a.left ∧ Disjoint (turn j p).gens a.gens =>
            hh ⟨h'.1, hiff.1 h'.2⟩]
    rw [show act r n p a = 0 from if_neg fun hh => hd hh.2, map_zero, h3, h1, h2,
      Finset.sum_congr rfl h4, add_zero, ZModModule.add_self]

/-- Multiplication by two elements in turn is multiplication by their product. -/
theorem act_act (hp : Adm r n p) (hl : LeftLifted p) (ha : Adm r n a) (hb : IsPure n b) :
    spread (fun k : Kept r n => act r n k.1 b) (act r n p a) = (mul n a b).elim 0 (act r n p) := by
  classical
  by_cases h1 : p.right = a.left ∧ Disjoint p.gens a.gens
  · rw [act, if_pos h1, spread_act (hp.comp ha h1.1) (show LeftLifted (comp p a) from hl) hb,
      act]
    by_cases h2 : a.right = b.left
    · by_cases hd : Disjoint p.gens b.gens ∧ Disjoint a.gens b.gens
      · rw [if_pos ⟨h2, Finset.disjoint_union_left.2 hd⟩]
        unfold SlicePure.mul keep
        rw [if_pos ⟨h2, hd.2⟩]
        by_cases hv : Vanishes n a.left b.right fun t => a.weight t + b.weight t
        · rw [if_pos hv, Option.elim_none]
          refine cls_of_lost ?_
          have := lost_comp_of_vanishes hp.pure (ha.pure.comp hb h2 ∅) h1.1
            ((comp (comp p a) b).gens) hv
          simpa [comp, add_assoc] using this
        · rw [if_neg hv, Option.elim_some, act,
            if_pos ⟨h1.1, Finset.disjoint_union_right.2 ⟨h1.2, hd.1⟩⟩]
          exact congrArg (cls r n) (pure_ext rfl rfl (fun t => by simp only [comp]; omega)
            (Finset.union_assoc _ _ _))
      · rw [if_neg fun hh => hd (Finset.disjoint_union_left.1 hh.2)]
        unfold SlicePure.mul keep
        split_ifs with hh hv
        · rfl
        · rw [Option.elim_some, act, if_neg fun hh' =>
            hd ⟨(Finset.disjoint_union_right.1 hh'.2).2, hh.2⟩]
        · rfl
    · rw [if_neg fun hh => h2 hh.1]
      unfold SlicePure.mul
      rw [if_neg fun hh => h2 hh.1, Option.elim_none]
  · rw [act, if_neg h1, map_zero]
    unfold SlicePure.mul keep
    split_ifs with hh hv
    · rfl
    · rw [Option.elim_some, act, if_neg fun hh' =>
        h1 ⟨hh'.1, (Finset.disjoint_union_right.1 hh'.2).1⟩]
    · rfl

variable {α : Type*} (r n) (f : α → SlicePure)

/-- The operations of the quotient: the differential, and multiplication by one input. -/
noncomputable def moduleOp : List α → (Kept r n →₀ ZMod 2) →ₗ[ZMod 2] (Kept r n →₀ ZMod 2)
  | [] => spread fun k => bdry r n k.1
  | [a] => spread fun k => act r n k.1 (f a)
  | _ :: _ :: _ => 0

/-- The inclusion of the retained basis. -/
noncomputable def incl : (Retained r n →₀ ZMod 2) →ₗ[ZMod 2] (Kept r n →₀ ZMod 2) :=
  spread fun u => single u.1 1

/-- The projection to the retained basis. -/
noncomputable def proj : (Kept r n →₀ ZMod 2) →ₗ[ZMod 2] (Retained r n →₀ ZMod 2) :=
  spread fun k => open Classical in if h : Core r k.1 then single ⟨k, h⟩ 1 else 0

/-- The homotopy as a linear map. -/
noncomputable def homMap : (Kept r n →₀ ZMod 2) →ₗ[ZMod 2] (Kept r n →₀ ZMod 2) :=
  spread fun k => hom r n k.1

/-- The differential of the retract. -/
noncomputable def coreDiff : (Retained r n →₀ ZMod 2) →ₗ[ZMod 2] (Retained r n →₀ ZMod 2) :=
  proj r n ∘ₗ (spread fun k : Kept r n => bdry r n k.1) ∘ₗ incl r n

/-- The inclusion after the projection keeps exactly the retained classes. -/
theorem incl_proj_cls (q : SlicePure) :
    incl r n (proj r n (cls r n q)) = open Classical in if Core r q then cls r n q else 0 := by
  classical
  by_cases h : Adm r n q ∧ LeftLifted q ∧ ¬ Lost n q
  · rw [cls, dif_pos h, proj, spread_single]
    split_ifs with hc <;> simp [incl]
  · simp [cls, dif_neg h]

/-- The projection kills the classes that are not retained. -/
theorem proj_cls_of_not_core {q : SlicePure} (hq : ¬ Core r q) : proj r n (cls r n q) = 0 := by
  classical
  by_cases h : Adm r n q ∧ LeftLifted q ∧ ¬ Lost n q
  · rw [cls, dif_pos h, proj, spread_single, dif_neg hq]
  · simp [cls, dif_neg h]

/-- Away from the second point derivatives keep the two kinds. -/
theorem core_turn (h1 : dn r ∉ p.gens) {j : ℕ} (hj : j ∈ p.gens.erase (up r)) :
    Core r (turn j p) ↔ Core r p := by
  obtain ⟨hj2, hj'⟩ := Finset.mem_erase.1 hj
  have hj1 : j ≠ dn r := fun e => h1 (e ▸ hj')
  simp [Core, turn, raise, Ne.symm hj2, Ne.symm hj1]

/-- The differential respects the retained and the dropped classes. -/
theorem bdry_core (k : Kept r n) :
    (Core r k.1 → incl r n (proj r n (bdry r n k.1)) = bdry r n k.1) ∧
      (¬ Core r k.1 → proj r n (bdry r n k.1) = 0) := by
  classical
  obtain ⟨p, hp, hl, hk⟩ := k
  dsimp only
  rw [bdry_eq]
  constructor <;> intro hc
  · have hz : cls r n (if up r ∈ p.gens then turn (up r) p else twist r p) = 0 := by
      refine cls_of_both ?_ ?_
      all_goals rcases hc with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> simp [h, turn, twist, raise, e1, e2]
    rw [hz, add_zero, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [incl_proj_cls, if_pos ((core_turn r hp.notMem hj).2 hc)]
  · rw [map_add, map_sum, Finset.sum_eq_zero fun j hj =>
      proj_cls_of_not_core r n (fun h => hc ((core_turn r hp.notMem hj).1 h)), zero_add,
      proj_cls_of_not_core r n]
    by_cases h : up r ∈ p.gens <;> simp [h, Core, turn, twist, raise]

variable (mulA : α → α → α →₀ ZMod 2) (dA : α → α →₀ ZMod 2)

/-- The quotient is a module over the algebra of the slice. -/
theorem module_relation (hf : ∀ a, Adm r n (f a))
    (hmul : ∀ a b, mapDomain f (mulA a b) = (mul n (f a) (f b)).elim 0 fun u => single u 1)
    (hd : ∀ a, mapDomain f (dA a) =
      ∑ j ∈ (f a).gens, (deriv n j (f a)).elim 0 fun u => single u 1) (as : List α) :
    splitSum (fun u v => moduleOp r n f v ∘ₗ moduleOp r n f u) as +
      extend (moduleOp r n f) (barD mulA dA as) = 0 := by
  classical
  refine Finsupp.lhom_ext fun k c => ?_
  rw [show single k c = c • single k 1 by simp, map_smul, LinearMap.zero_apply]
  suffices (splitSum (fun u v => moduleOp r n f v ∘ₗ moduleOp r n f u) as +
      extend (moduleOp r n f) (barD mulA dA as)) (single k 1) = 0 by rw [this, smul_zero]
  obtain ⟨p, hp, hl, hk⟩ := k
  have heval : ∀ v : α →₀ ZMod 2,
      (extend (moduleOp r n f) (mapDomain (fun x => [x]) v)) (single ⟨p, hp, hl, hk⟩ 1) =
        spread (fun u => act r n p u) (mapDomain f v) := by
    intro v
    induction v using Finsupp.induction_linear <;>
      simp_all [extend, mapDomain_add, spread, moduleOp]
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c', rest⟩⟩⟩
  · simp [splitSum, moduleOp, barD, dList, pList, spread_bdry_bdry hp hl]
  · have hturn : ∀ j ∈ (f a).gens, spread (fun u => act r n p u)
        ((deriv n j (f a)).elim 0 fun u => single u 1) = act r n p (turn j (f a)) := fun j hj => by
      unfold SlicePure.deriv keep
      rw [if_pos hj]
      split_ifs with hv
      · rw [Option.elim_none, map_zero, act]
        split_ifs with hh
        · exact (cls_of_lost
            (lost_comp_of_vanishes hp.pure ((hf a).turn j).pure hh.1 _ hv)).symm
        · rfl
      · rw [Option.elim_some, spread_single]; rfl
    simp only [splitSum, moduleOp, barD, dList, pList, mapDomain_zero, add_zero,
      LinearMap.add_apply, LinearMap.comp_apply, spread_single]
    rw [heval, hd, map_sum, Finset.sum_congr rfl hturn, bdry_act hp hl (hf a)]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]
  · have hz : extend (moduleOp r n f) (dList dA [a, b]) = 0 := by
      simp [dList, extend, Finsupp.linearCombination_mapDomain, Function.comp_def, moduleOp,
        ← mapDomain_comp]
      simp [Finsupp.linearCombination_apply]
    simp only [splitSum, moduleOp, barD, map_add, hz, zero_add, pList, mapDomain_zero,
      add_zero, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_comp,
      LinearMap.comp_zero, spread_single]
    rw [heval, hmul, act_act hp hl (hf a) (hf b).pure]
    cases mul n (f a) (f b) <;> simp [ZModModule.add_self]
  · have hbar : extend (moduleOp r n f) (barD mulA dA (a :: b :: c' :: rest)) = 0 := by
      simp [barD, dList, pList, extend, Finsupp.linearCombination_mapDomain, Function.comp_def,
        moduleOp, mapDomain_add, ← mapDomain_comp]
      simp [Finsupp.linearCombination_apply]
    simp [splitSum, moduleOp, hbar]

/-- The transferred operations satisfy the relation of a module. -/
theorem transfer_relation (hf : ∀ a, Adm r n (f a))
    (hmul : ∀ a b, mapDomain f (mulA a b) = (mul n (f a) (f b)).elim 0 fun u => single u 1)
    (hd : ∀ a, mapDomain f (dA a) =
      ∑ j ∈ (f a).gens, (deriv n j (f a)).elim 0 fun u => single u 1) (as : List α) :
    let op := transfer (moduleOp r n f) (incl r n) (proj r n) (homMap r n) (coreDiff r n)
    splitSum (fun u v => op v ∘ₗ op u) as + extend op (barD mulA dA as) = 0 := by
  classical
  have hP : ∀ k : Kept r n, incl r n (proj r n (single k 1)) = if Core r k.1 then single k 1 else 0 :=
    fun k => by rw [← cls_kept k, incl_proj_cls]
  have hι : ∀ v, moduleOp r n f [] (incl r n v) = incl r n (coreDiff r n v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single u c =>
      rw [show single u c = c • single u 1 by simp, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [coreDiff, moduleOp, incl, LinearMap.comp_apply, spread_single]
      exact ((bdry_core r n u.1).1 u.2).symm
  have hp : ∀ v, proj r n (moduleOp r n f [] v) = coreDiff r n (proj r n v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single k c =>
      rw [show single k c = c • single k 1 by simp, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [coreDiff, moduleOp, LinearMap.comp_apply, spread_single, hP]
      split_ifs with hc
      · simp
      · simp [(bdry_core r n k).2 hc]
  refine relation_transfer mulA dA _ _ _ _ _ (module_relation r n f mulA dA hf hmul hd)
    (LinearMap.ext hι) (LinearMap.ext hp) ?_ ?_ as
  · refine Finsupp.lhom_ext fun k c => ?_
    rw [show single k c = c • single k 1 by simp, map_smul, map_smul]
    congr 1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, moduleOp, homMap,
      spread_single, hP]
    exact homotopy_relation k
  · refine Finsupp.lhom_ext fun u c => ?_
    rw [show single u c = c • single u 1 by simp, map_smul, LinearMap.zero_apply]
    have h1 : coreDiff r n (coreDiff r n (single u 1)) =
        proj r n (moduleOp r n f [] (incl r n (coreDiff r n (single u 1)))) := rfl
    rw [LinearMap.comp_apply, h1, ← hι]
    simp only [moduleOp, incl, spread_single, spread_bdry_bdry u.1.2.1 u.1.2.2.1, map_zero,
      smul_zero]

end BorderedKnot.MinimumQuotient
