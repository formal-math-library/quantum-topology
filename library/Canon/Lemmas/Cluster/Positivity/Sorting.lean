/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Elementary
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Prod.Lex

/-!
# Sorting products of elementary automorphisms by slope

A slope on a set of degrees in rank two is a quotient `κ v / w v` whose differences are a positive
multiple of the pairing.  If every pair of elementary maps in the wrong order can be replaced,
up to the weight `N`, by the swapped pair with maps of intermediate slope and at least the total
weight between them, then every product can be sorted: the numbers of wrong pairs of each weight
decrease in the lexicographic order.

## Main definitions

* `Cluster.Positivity.Slope`.

## Main statements

* `Cluster.Positivity.Slope.exists_sorted`;
* `Cluster.Positivity.Slope.prodMap_eq_of_perm`.
-/

namespace Cluster.Positivity

open Finset

variable {σ V : Type*} [AddCommGroup V]

/-- A slope `κ v / w v` on the degrees of `carrier`, governed by the pairing. -/
structure Slope (S : SkewForm σ V) where
  /-- The degrees that are compared. -/
  carrier : AddSubmonoid (σ →₀ ℕ)
  /-- The numerator of the slope. -/
  height : (σ →₀ ℕ) →+ ℚ
  /-- The weight of a degree, the denominator of the slope. -/
  weight : (σ →₀ ℕ) →+ ℕ
  /-- The weight is positive. -/
  weight_pos : ∀ v, v ≠ 0 → 0 < weight v
  /-- The factor between differences of slopes and pairings. -/
  factor : ℚ
  /-- The factor is positive. -/
  factor_pos : 0 < factor
  /-- Differences of slopes are the pairings. -/
  height_mul_sub : ∀ a ∈ carrier, ∀ b ∈ carrier,
    height a * weight b - height b * weight a = factor * S.normal b (S.expo a)

namespace Slope

variable {S : SkewForm σ V} (Z : Slope S)

/-- The slope of `a` is at most that of `b`. -/
def LE (a b : σ →₀ ℕ) : Prop := Z.height a * Z.weight b ≤ Z.height b * Z.weight a

/-- A list in the order of increasing slope. -/
def Sorted (l : List ((σ →₀ ℕ) × ℚ)) : Prop := l.Pairwise fun e e' => Z.LE e.1 e'.1

/-- The degrees of weight at most `N`. -/
def level (N : ℕ) : Set (σ →₀ ℕ) := {v | Z.weight v ≤ N}

/-- The degrees of bounded weight form a lower set. -/
theorem isLowerSet_level (N : ℕ) : IsLowerSet (Z.level N) := fun a b hba (ha : Z.weight a ≤ N) => by
  obtain ⟨c, rfl⟩ := exists_add_of_le hba
  exact le_trans (by simp) ha

/-- A slope is comparable to every other. -/
theorem le_total (a b : σ →₀ ℕ) : Z.LE a b ∨ Z.LE b a := _root_.le_total _ _

/-- The comparison of slopes is transitive. -/
theorem le_trans' {a b c : σ →₀ ℕ} (hb : b ≠ 0) (hab : Z.LE a b) (hbc : Z.LE b c) : Z.LE a c := by
  have hw : (0 : ℚ) < Z.weight b := Nat.cast_pos.2 (Z.weight_pos b hb)
  have ha : (0 : ℚ) ≤ Z.weight a := Nat.cast_nonneg _
  have hc : (0 : ℚ) ≤ Z.weight c := Nat.cast_nonneg _
  unfold LE at hab hbc ⊢
  refine le_of_mul_le_mul_left ?_ hw
  nlinarith [mul_le_mul_of_nonneg_right hab hc, mul_le_mul_of_nonneg_left hbc ha]

/-- A wrong pair pairs positively. -/
theorem normal_expo_pos {a b : σ →₀ ℕ} (ha : a ∈ Z.carrier) (hb : b ∈ Z.carrier)
    (h : ¬ Z.LE a b) : 0 < S.normal b (S.expo a) := by
  have e := Z.height_mul_sub a ha b hb
  unfold LE at h
  exact (mul_pos_iff_of_pos_left Z.factor_pos).1 (by linarith [not_le.1 h])

/-- Degrees of equal slope pair to zero. -/
theorem normal_expo_eq_zero {a b : σ →₀ ℕ} (ha : a ∈ Z.carrier) (hb : b ∈ Z.carrier)
    (hab : Z.LE a b) (hba : Z.LE b a) : S.normal b (S.expo a) = 0 := by
  have e := Z.height_mul_sub a ha b hb
  rw [le_antisymm hab hba, sub_self] at e
  exact (mul_eq_zero.1 e.symm).resolve_left Z.factor_pos.ne'

/-- Sorted arrangements of the same maps have the same product. -/
theorem prodMap_eq_of_perm {l l' : List ((σ →₀ ℕ) × ℚ)} (hmem : ∀ e ∈ l, e.1 ∈ Z.carrier)
    (hperm : l.Perm l') (hl : Z.Sorted l) (hl' : Z.Sorted l') :
    S.prodMap l = S.prodMap l' := by
  induction l generalizing l' with
  | nil => rw [List.nil_perm.1 hperm]
  | cons a t ih =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hat, ht⟩ := List.pairwise_cons.1 hl
    have hperm' : t.Perm (pre ++ post) :=
      List.Perm.cons_inv (hperm.trans List.perm_middle)
    have hsorted : Z.Sorted (pre ++ post) :=
      List.Pairwise.sublist ((List.Sublist.refl pre).append (List.sublist_cons_self a post)) hl'
    have hcomm : ∀ x ∈ pre, S.elem a * S.elem x = S.elem x * S.elem a := by
      intro x hx
      refine S.elem_comm_of_pairing_eq_zero a x ?_
      have hxl : x ∈ t := hperm'.symm.subset (List.mem_append_left _ hx)
      exact Z.normal_expo_eq_zero (hmem x (List.mem_cons_of_mem a hxl)) (hmem a List.mem_cons_self)
        ((List.pairwise_append.1 hl').2.2 x hx a List.mem_cons_self) (hat x hxl)
    have hmove : ∀ p : List ((σ →₀ ℕ) × ℚ), (∀ x ∈ p, S.elem a * S.elem x = S.elem x * S.elem a) →
        S.elem a * S.prodMap p = S.prodMap p * S.elem a := by
      intro p hp
      induction p with
      | nil => simp [SkewForm.prodMap_nil]
      | cons x p ihp =>
        rw [SkewForm.prodMap_cons, ← mul_assoc, hp x List.mem_cons_self, mul_assoc,
          ihp fun y hy => hp y (List.mem_cons_of_mem x hy), mul_assoc]
    rw [SkewForm.prodMap_cons, ih (fun e he => hmem e (List.mem_cons_of_mem a he)) hperm' ht hsorted,
      SkewForm.prodMap_append, ← mul_assoc, hmove pre hcomm, SkewForm.prodMap_append,
      SkewForm.prodMap_cons, mul_assoc]

/-- The number of wrong pairs of a weight between a member and a list. -/
noncomputable def wrongWith (N d : ℕ) (a : (σ →₀ ℕ) × ℚ) (l : List ((σ →₀ ℕ) × ℚ)) : ℕ :=
  open Classical in
  l.countP fun b => ¬ Z.LE a.1 b.1 ∧ min (Z.weight a.1 + Z.weight b.1) (N + 1) = d

/-- The number of wrong pairs of a weight from one list to a later one. -/
noncomputable def wrongAcross (N d : ℕ) (l l' : List ((σ →₀ ℕ) × ℚ)) : ℕ :=
  (l.map fun a => Z.wrongWith N d a l').sum

/-- The number of wrong pairs of a weight in a list. -/
noncomputable def wrong (N d : ℕ) : List ((σ →₀ ℕ) × ℚ) → ℕ
  | [] => 0
  | a :: l => Z.wrongWith N d a l + wrong N d l

/-- The wrong pairs between a member and a concatenation. -/
theorem wrongWith_append (N d : ℕ) (a : (σ →₀ ℕ) × ℚ) (l l' : List ((σ →₀ ℕ) × ℚ)) :
    Z.wrongWith N d a (l ++ l') = Z.wrongWith N d a l + Z.wrongWith N d a l' := by
  simp [wrongWith, List.countP_append]

/-- The wrong pairs to a concatenation. -/
theorem wrongAcross_append_right (N d : ℕ) (l l₁ l₂ : List ((σ →₀ ℕ) × ℚ)) :
    Z.wrongAcross N d l (l₁ ++ l₂) = Z.wrongAcross N d l l₁ + Z.wrongAcross N d l l₂ := by
  induction l with
  | nil => simp [wrongAcross]
  | cons a l ih =>
    simp only [wrongAcross, List.map_cons, List.sum_cons, wrongWith_append] at ih ⊢
    omega

/-- The wrong pairs from a concatenation. -/
theorem wrongAcross_append_left (N d : ℕ) (l₁ l₂ l : List ((σ →₀ ℕ) × ℚ)) :
    Z.wrongAcross N d (l₁ ++ l₂) l = Z.wrongAcross N d l₁ l + Z.wrongAcross N d l₂ l := by
  simp [wrongAcross]

/-- The wrong pairs in a concatenation. -/
theorem wrong_append (N d : ℕ) (l l' : List ((σ →₀ ℕ) × ℚ)) :
    Z.wrong N d (l ++ l') = Z.wrong N d l + Z.wrong N d l' + Z.wrongAcross N d l l' := by
  induction l with
  | nil => simp [wrong, wrongAcross]
  | cons a l ih =>
    simp only [List.cons_append, wrong, wrongWith_append, ih, wrongAcross, List.map_cons,
      List.sum_cons]
    omega

/-- A sorted list has no wrong pair. -/
theorem wrong_eq_zero {N d : ℕ} {l : List ((σ →₀ ℕ) × ℚ)} (hl : Z.Sorted l) :
    Z.wrong N d l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    rw [wrong, ih hl, add_zero, wrongWith, List.countP_eq_zero]
    intro b hb
    simp [ha b hb]

/-- An unsorted list has an adjacent wrong pair. -/
theorem exists_wrong_pair {l : List ((σ →₀ ℕ) × ℚ)} (hne : ∀ e ∈ l, e.1 ≠ 0)
    (hl : ¬ Z.Sorted l) : ∃ pre a b post, l = pre ++ a :: b :: post ∧ ¬ Z.LE a.1 b.1 := by
  induction l with
  | nil => exact absurd List.Pairwise.nil hl
  | cons a l ih =>
    by_cases ht : Z.Sorted l
    · cases l with
      | nil => exact absurd (List.pairwise_singleton _ _) hl
      | cons b l =>
        refine ⟨[], a, b, l, rfl, fun hab => hl (List.pairwise_cons.2 ⟨fun x hx => ?_, ht⟩)⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hab
        · exact Z.le_trans' (hne b (by simp)) hab ((List.pairwise_cons.1 ht).1 x hx')
    · obtain ⟨pre, x, y, post, rfl, h⟩ := ih (fun e he => hne e (List.mem_cons_of_mem a he)) ht
      exact ⟨a :: pre, x, y, post, rfl, h⟩

/-- Products can be sorted up to the weight `N` when every wrong pair can be rewritten. -/
theorem exists_sorted (N : ℕ) (P : (σ →₀ ℕ) × ℚ → Prop)
    (hP : ∀ e, P e → e.1 ∈ Z.carrier ∧ e.1 ≠ 0)
    (hpair : ∀ a b, P a → P b → ¬ Z.LE a.1 b.1 → Z.weight a.1 + Z.weight b.1 ≤ N →
      ∃ mids, (∀ e ∈ mids, P e ∧ Z.weight a.1 + Z.weight b.1 ≤ Z.weight e.1 ∧ Z.LE b.1 e.1 ∧
        Z.LE e.1 a.1) ∧ Z.Sorted mids ∧
        MonomialMap.Agree (Z.level N) (S.prodMap [a, b]) (S.prodMap (b :: mids ++ [a])))
    (l : List ((σ →₀ ℕ) × ℚ)) (hl : ∀ e ∈ l, P e) :
    ∃ l', (∀ e ∈ l', P e) ∧ Z.Sorted l' ∧
      MonomialMap.Agree (Z.level N) (S.prodMap l) (S.prodMap l') := by
  classical
  have hwf : WellFounded (InvImage (Pi.Lex (· < ·) fun {_ : Fin (N + 2)} => (· < ·))
      fun l : List ((σ →₀ ℕ) × ℚ) => fun d : Fin (N + 2) => Z.wrong N d l) :=
    InvImage.wf _ (Pi.Lex.wellFounded _ fun _ => wellFounded_lt)
  induction l using hwf.induction with
  | _ l ih =>
    by_cases hs : Z.Sorted l
    · exact ⟨l, hl, hs, MonomialMap.Agree.refl _⟩
    obtain ⟨pre, a, b, post, rfl, hab⟩ := Z.exists_wrong_pair (fun e he => (hP e (hl e he)).2) hs
    have hPa : P a := hl a (by simp)
    have hPb : P b := hl b (by simp)
    have hba : Z.LE b.1 a.1 := (Z.le_total _ _).resolve_left hab
    obtain ⟨mids, hmem, hsorted, hagree⟩ : ∃ mids, (∀ e ∈ mids, P e ∧
        Z.weight a.1 + Z.weight b.1 ≤ Z.weight e.1 ∧ Z.LE b.1 e.1 ∧ Z.LE e.1 a.1 ∧
          Z.weight a.1 + Z.weight b.1 ≤ N) ∧ Z.Sorted mids ∧
        MonomialMap.Agree (Z.level N) (S.prodMap [a, b]) (S.prodMap (b :: mids ++ [a])) := by
      by_cases hw : Z.weight a.1 + Z.weight b.1 ≤ N
      · obtain ⟨mids, h1, h2, h3⟩ := hpair a b hPa hPb hab hw
        exact ⟨mids, fun e he => ⟨(h1 e he).1, (h1 e he).2.1, (h1 e he).2.2.1, (h1 e he).2.2.2,
          hw⟩, h2, h3⟩
      · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
        simp only [List.nil_append, List.cons_append, SkewForm.prodMap_cons,
          SkewForm.prodMap_nil, mul_one]
        exact S.agree_elem_comm (Z.isLowerSet_level N) a b fun h => hw (by
          have h' : Z.weight (a.1 + b.1) ≤ N := h
          rwa [map_add] at h')
    set new := pre ++ ((b :: mids ++ [a]) ++ post) with hnew
    have hlnew : ∀ e ∈ new, P e := by
      intro e he
      simp only [hnew, List.cons_append, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with he | rfl | (he | rfl) | he
      · exact hl e (by simp [he])
      · exact hPb
      · exact (hmem e he).1
      · exact hPa
      · exact hl e (by simp [he])
    set d₀ : Fin (N + 2) := ⟨min (Z.weight a.1 + Z.weight b.1) (N + 1), by omega⟩ with hd₀
    have hpos : ∀ e ∈ pre ++ post, 0 < Z.weight e.1 := fun e he => by
      refine Z.weight_pos _ (hP e (hl e ?_)).2
      simp only [List.mem_append, List.mem_cons] at he ⊢
      tauto
    have key : ∀ d : ℕ, d ≤ min (Z.weight a.1 + Z.weight b.1) (N + 1) →
        Z.wrong N d new + (if d = min (Z.weight a.1 + Z.weight b.1) (N + 1) then 1 else 0) =
          Z.wrong N d (pre ++ a :: b :: post) := by
      intro d hd
      have hfar : ∀ x m : (σ →₀ ℕ) × ℚ, x ∈ pre ++ post → m ∈ mids →
          min (Z.weight x.1 + Z.weight m.1) (N + 1) ≠ d ∧
            min (Z.weight m.1 + Z.weight x.1) (N + 1) ≠ d := by
        intro x m hx hm
        obtain ⟨-, h1, -, -, h2⟩ := hmem m hm
        have := hpos x hx
        omega
      have hm1 : Z.wrongAcross N d pre mids = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [wrongWith, List.countP_eq_zero]
        intro m hm
        simp [(hfar y m (List.mem_append_left _ hy) hm).1]
      have hm2 : Z.wrongAcross N d mids post = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        rw [wrongWith, List.countP_eq_zero]
        intro y hy
        simp [(hfar y m (List.mem_append_right _ hy) hm).2]
      have hX : Z.wrong N d (b :: mids ++ [a]) = 0 := by
        refine Z.wrong_eq_zero ?_
        simp only [List.cons_append, Sorted, List.pairwise_cons, List.pairwise_append,
          List.mem_append, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          List.Pairwise.nil, and_true, forall_eq]
        refine ⟨?_, hsorted, trivial, fun x hx => (hmem x hx).2.2.2.1⟩
        rintro x (hx | rfl)
        · exact (hmem x hx).2.2.1
        · exact hba
      have hab' : Z.wrong N d [a, b] =
          if d = min (Z.weight a.1 + Z.weight b.1) (N + 1) then 1 else 0 := by
        simp only [wrong, wrongWith, List.countP_cons, List.countP_nil, hab, not_false_eq_true,
          true_and, decide_eq_true_eq, eq_comm (a := d)]
        simp
      have e1 : new = pre ++ (([b] ++ mids ++ [a]) ++ post) := by simp [hnew]
      have e2 : pre ++ a :: b :: post = pre ++ (([a] ++ [b]) ++ post) := by simp
      have e3 : [b] ++ mids ++ [a] = b :: mids ++ [a] := by simp
      have e4 : [a] ++ [b] = [a, b] := rfl
      rw [e1, e2, Z.wrong_append N d pre, Z.wrong_append N d ([b] ++ mids ++ [a]),
        Z.wrong_append N d pre, Z.wrong_append N d ([a] ++ [b])]
      rw [show Z.wrong N d ([b] ++ mids ++ [a]) = 0 from e3 ▸ hX,
        show Z.wrong N d ([a] ++ [b]) = _ from e4 ▸ hab']
      simp only [wrongAcross_append_left, wrongAcross_append_right, hm1, hm2]
      omega
    have hlex : Pi.Lex (· < ·) (fun {_ : Fin (N + 2)} => (· < ·))
        (fun d : Fin (N + 2) => Z.wrong N d new)
        (fun d : Fin (N + 2) => Z.wrong N d (pre ++ a :: b :: post)) := by
      refine ⟨d₀, fun j hj => ?_, ?_⟩
      · have hj' : (j : ℕ) < min (Z.weight a.1 + Z.weight b.1) (N + 1) := hj
        have := key j hj'.le
        rwa [if_neg hj'.ne, add_zero] at this
      · have := key d₀ le_rfl
        rw [if_pos rfl] at this
        show Z.wrong N d₀ new < Z.wrong N d₀ (pre ++ a :: b :: post)
        omega
    obtain ⟨l', h1, h2, h3⟩ := ih new hlex hlnew
    refine ⟨l', h1, h2, MonomialMap.Agree.trans ?_ h3⟩
    rw [show pre ++ a :: b :: post = pre ++ ([a, b] ++ post) by simp, hnew,
      SkewForm.prodMap_append, SkewForm.prodMap_append, SkewForm.prodMap_append,
      SkewForm.prodMap_append]
    exact (MonomialMap.Agree.refl _).mul (Z.isLowerSet_level N)
      (hagree.mul (Z.isLowerSet_level N) (MonomialMap.Agree.refl _))

end Slope

end Cluster.Positivity
