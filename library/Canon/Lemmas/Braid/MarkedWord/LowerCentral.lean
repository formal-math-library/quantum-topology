/-
Alternating sums over marked braid words and the lower central series of the pure braid group.
-/
import Canon.Lemmas.Braid.MarkedWord.KnotWord
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.VassilievAugmentation
import Mathlib.GroupTheory.Nilpotent

/-!
# Marked braid words, singular braids and the lower central series

A function of braids whose alternating sums over the marked braid words with more than `d` marks
and trivial permutation vanish does not change when a pure braid is multiplied by an element of
the `d`-th term of the lower central series of the pure braid group
(`Braid.MarkedWord.eq_of_altSum_eq_zero`; Mathlib numbers the series from `0`, so this is the
subgroup `Γ_(d+1)`).

The proof has three steps.

* Dimension subgroups (`GroupAlgebra.lowerCentralSeries_le_dimSubgroup`): for an element `c` of
  the `d`-th term of the lower central series of a group, `c - 1` lies in the `(d + 1)`-st power
  of the augmentation ideal of the group algebra.
* Marked words and singular braids (`Braid.MarkedWord.exists_markedWord`): every singular braid
  is the singular braid of a marked word, one mark for each double point, and its
  desingularization is the alternating sum of the braids of the marked word.  Hence a function
  whose alternating sums vanish is a Vassiliev invariant of pure braids
  (`Braid.MarkedWord.isVassilievOn_one_of_altSum_eq_zero`).
* Vassiliev invariants of pure braids of order at most `d` are the functions whose linear
  extension kills the `(d + 1)`-st power of the augmentation ideal
  (`Braid.isVassilievOn_one_iff_augPow`).
-/

open MonoidAlgebra

open scoped commutatorElement

namespace GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The `m`-th dimension subgroup of a group `G` over `k`: the elements `g` for which `g - 1`
lies in the `m`-th power of the augmentation ideal of the group algebra `k[G]`. -/
noncomputable def dimSubgroup (m : ℕ) : Subgroup G where
  carrier := {g | single g (1 : k) - 1 ∈ augPow k G m}
  one_mem' := by
    change single (1 : G) (1 : k) - 1 ∈ augPow k G m
    rw [← one_def, sub_self]
    exact zero_mem _
  mul_mem' := by
    intro g h hg hh
    change single (g * h) (1 : k) - 1 ∈ augPow k G m
    have e : single (g * h) (1 : k) - 1 =
        single g (1 : k) * (single h (1 : k) - 1) + (single g (1 : k) - 1) := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]
      abel
    rw [e]
    exact add_mem (mul_mem_augPow_left _ hh) hg
  inv_mem' := by
    intro g hg
    change single g⁻¹ (1 : k) - 1 ∈ augPow k G m
    have e : single g⁻¹ (1 : k) - 1 = -(single g⁻¹ (1 : k) * (single g (1 : k) - 1)) := by
      rw [mul_sub, single_mul_single, inv_mul_cancel, mul_one, mul_one, one_def]
      abel
    rw [e]
    exact neg_mem (mul_mem_augPow_left _ hg)

variable {k G}

/-- Membership in a dimension subgroup. -/
theorem mem_dimSubgroup {m : ℕ} {g : G} :
    g ∈ dimSubgroup k G m ↔ single g (1 : k) - 1 ∈ augPow k G m :=
  Iff.rfl

/-- In the group algebra, `[g, h] - 1 = ((g - 1) (h - 1) - (h - 1) (g - 1)) g⁻¹ h⁻¹`. -/
theorem single_commutator_sub_one (g h : G) :
    single ⁅g, h⁆ (1 : k) - 1 =
      ((single g (1 : k) - 1) * (single h (1 : k) - 1) -
        (single h (1 : k) - 1) * (single g (1 : k) - 1)) * single (g⁻¹ * h⁻¹) (1 : k) := by
  have e : (single g (1 : k) - 1) * (single h (1 : k) - 1) -
      (single h (1 : k) - 1) * (single g (1 : k) - 1) =
      single (g * h) (1 : k) - single (h * g) (1 : k) := by
    simp only [sub_mul, mul_sub, single_mul_single, mul_one, one_mul]
    abel
  have h1 : g * h * (g⁻¹ * h⁻¹) = ⁅g, h⁆ := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, mul_assoc]
  have h2 : h * g * (g⁻¹ * h⁻¹) = 1 := by group
  rw [e, sub_mul, single_mul_single, single_mul_single, mul_one, h1, h2, one_def]

/-- The `d`-th term of the lower central series of a group (numbered from `0`) lies in the
`(d + 1)`-st dimension subgroup. -/
theorem lowerCentralSeries_le_dimSubgroup (d : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries d ≤ dimSubgroup k G (d + 1) := by
  induction d with
  | zero =>
    intro g _
    rw [mem_dimSubgroup, augPow_one]
    exact single_sub_one_mem g
  | succ d ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g hg h _
    have hh : single h (1 : k) - 1 ∈ augPow k G 1 := by
      rw [augPow_one]
      exact single_sub_one_mem h
    have hg' : single g (1 : k) - 1 ∈ augPow k G (d + 1) := ih hg
    rw [mem_dimSubgroup, single_commutator_sub_one]
    refine mul_mem_augPow_right (sub_mem ?_ ?_) _
    · exact mul_mem_augPow_add hg' hh
    · have h3 := mul_mem_augPow_add hh hg'
      rwa [Nat.add_comm 1 (d + 1)] at h3

/-- For an element `c` of the `d`-th term of the lower central series of a group (numbered from
`0`), the element `c - 1` of the group algebra lies in the `(d + 1)`-st power of the augmentation
ideal. -/
theorem single_sub_one_mem_augPow_of_mem_lowerCentralSeries {d : ℕ} {c : G}
    (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries d) :
    single c (1 : k) - 1 ∈ augPow k G (d + 1) :=
  lowerCentralSeries_le_dimSubgroup d hc

end GroupAlgebra

namespace Braid

namespace MarkedWord

open SingularBraidMonoid BraidGroup

variable {n k : ℕ}

/-! ### Marked words letter by letter -/

/-- The marked word of a braid word: every letter keeps its sign and no letter has a mark. -/
def signed (u : List (Fin (n - 1) × Bool)) : MarkedWord n k :=
  u.map fun l => (l.1, Sum.inl l.2)

/-- The marked word in which the mark `j` is renumbered `j + 1`, so that the mark `0` is free. -/
def shift (w : MarkedWord n k) : MarkedWord n (k + 1) :=
  w.map fun l => (l.1, Sum.map id Fin.succ l.2)

/-- The braid words of a marked word that begins with a braid word. -/
theorem resolve_signed_append (u : List (Fin (n - 1) × Bool)) (w : MarkedWord n k)
    (ε : Fin k → Bool) : (signed u ++ w).resolve ε = u ++ w.resolve ε := by
  have h : (signed u : MarkedWord n k).resolve ε = u := by
    simp only [signed, resolve, List.map_map]
    exact (List.map_congr_left fun l _ => rfl).trans (List.map_id u)
  rw [resolve, List.map_append]
  exact congrArg (· ++ w.resolve ε) h

/-- The braid words of a marked word with renumbered marks. -/
theorem resolve_shift (w : MarkedWord n k) (ε : Fin (k + 1) → Bool) :
    (shift w).resolve ε = w.resolve (ε ∘ Fin.succ) := by
  simp only [shift, resolve, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  rcases l with ⟨i, x | j⟩ <;> rfl

/-- The braid words of a marked word that begins with a letter with the new mark `0`. -/
theorem resolve_cons_inr_shift (i : Fin (n - 1)) (w : MarkedWord n k) (b : Bool)
    (ε : Fin k → Bool) :
    resolve ((i, Sum.inr 0) :: shift w) (Fin.cons b ε : Fin (k + 1) → Bool) =
      (i, b) :: resolve w ε := by
  rw [resolve_cons_inr, resolve_shift, Fin.cons_zero]
  have h : (Fin.cons b ε : Fin (k + 1) → Bool) ∘ Fin.succ = ε := by
    funext j
    simp
  rw [h]

/-- The empty word without marks. -/
theorem isMarked_nil : IsMarked ([] : MarkedWord n 0) :=
  fun j => j.elim0

/-- A braid word in front of a marked word. -/
theorem IsMarked.signed_append {w : MarkedWord n k} (hw : w.IsMarked)
    (u : List (Fin (n - 1) × Bool)) : IsMarked (signed u ++ w) := by
  rw [isMarked_iff_forall_countP] at hw ⊢
  intro j
  have h0 : (signed u : MarkedWord n k).countP (fun l => decide (l.2 = Sum.inr j)) = 0 := by
    rw [List.countP_eq_zero]
    intro l hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    simp
  rw [List.countP_append, h0, zero_add]
  exact hw j

/-- A letter with the new mark `0` in front of a marked word with renumbered marks. -/
theorem IsMarked.cons_inr_shift {w : MarkedWord n k} (hw : w.IsMarked) (i : Fin (n - 1)) :
    IsMarked ((i, Sum.inr 0) :: shift w) := by
  rw [isMarked_iff_forall_countP] at hw ⊢
  intro j
  rw [List.countP_cons, shift, List.countP_map]
  refine Fin.cases ?_ (fun j' => ?_) j
  · have h0 : w.countP ((fun l : Fin (n - 1) × (Bool ⊕ Fin (k + 1)) =>
        decide (l.2 = Sum.inr 0)) ∘ fun l => (l.1, Sum.map id Fin.succ l.2)) = 0 := by
      rw [List.countP_eq_zero]
      intro l _
      rcases l with ⟨i', x | j''⟩ <;> simp [Fin.succ_ne_zero]
    rw [h0]
    simp
  · have h1 : w.countP ((fun l : Fin (n - 1) × (Bool ⊕ Fin (k + 1)) =>
        decide (l.2 = Sum.inr j'.succ)) ∘ fun l => (l.1, Sum.map id Fin.succ l.2)) =
        w.countP fun l => decide (l.2 = Sum.inr j') := by
      refine List.countP_congr fun l _ => ?_
      rcases l with ⟨i', x | j''⟩ <;> simp
    rw [h1, hw j']
    simp [(Fin.succ_ne_zero j').symm]

variable {A : Type*} [AddCommGroup A]

/-- The alternating sum over a marked word that begins with a braid word. -/
theorem altSum_signed_append (f : List (Fin (n - 1) × Bool) → A)
    (u : List (Fin (n - 1) × Bool)) (w : MarkedWord n k) :
    altSum f (signed u ++ w) = altSum (fun v => f (u ++ v)) w := by
  unfold altSum
  exact Finset.sum_congr rfl fun ε _ => by rw [resolve_signed_append]

/-- The number of negative signs of a choice of signs with one more sign in front. -/
theorem card_filter_cons (b : Bool) (ε : Fin k → Bool) :
    (Finset.univ.filter fun j : Fin (k + 1) =>
        (Fin.cons b ε : Fin (k + 1) → Bool) j = false).card =
      (Finset.univ.filter fun j : Fin k => ε j = false).card + if b = false then 1 else 0 := by
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> rfl

/-- The alternating sum over a marked word that begins with a letter with the new mark `0` is
the difference of the alternating sums for the two signs of that letter. -/
theorem altSum_cons_inr_shift (f : List (Fin (n - 1) × Bool) → A) (i : Fin (n - 1))
    (w : MarkedWord n k) :
    altSum f ((i, Sum.inr 0) :: shift w) =
      altSum (fun v => f ((i, true) :: v)) w - altSum (fun v => f ((i, false) :: v)) w := by
  unfold altSum
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    change (-1 : ℤ) ^ (Finset.univ.filter fun j : Fin (k + 1) =>
        (Fin.cons true ε : Fin (k + 1) → Bool) j = false).card •
      f (resolve ((i, Sum.inr 0) :: shift w) (Fin.cons true ε : Fin (k + 1) → Bool)) = _
    rw [card_filter_cons, resolve_cons_inr_shift]
    simp
  · refine Finset.sum_congr rfl fun ε _ => ?_
    change (-1 : ℤ) ^ (Finset.univ.filter fun j : Fin (k + 1) =>
        (Fin.cons false ε : Fin (k + 1) → Bool) j = false).card •
      f (resolve ((i, Sum.inr 0) :: shift w) (Fin.cons false ε : Fin (k + 1) → Bool)) = _
    rw [card_filter_cons, resolve_cons_inr_shift]
    simp [pow_succ]

/-! ### The marked word of a singular braid -/

/-- The braid of a concatenation of braid words. -/
theorem mk_mk_append (u v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (u ++ v)) =
      BraidGroup.mk n (FreeGroup.mk u) * BraidGroup.mk n (FreeGroup.mk v) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- Every singular braid is the singular braid of a marked word with one mark for each double
point: the word in which every marked letter is a generator represents the braid in which every
double point is a positive crossing, and the desingularization of the singular braid is the
alternating sum of the braids of the marked word. -/
theorem exists_markedWord (x : SingularBraidMonoid n) :
    ∃ (k : ℕ) (w : MarkedWord n k), k = x.doublePoints ∧ w.IsMarked ∧
      BraidGroup.mk n (FreeGroup.mk w.top) = SingularBraidMonoid.resolve n 1 x ∧
      desingularize ℤ n x =
        w.altSum fun u => single (BraidGroup.mk n (FreeGroup.mk u)) (1 : ℤ) := by
  induction x using SingularBraidMonoid.induction_on with
  | one =>
    refine ⟨0, [], doublePoints_one.symm, isMarked_nil, ?_, ?_⟩
    · rw [map_one]
      exact mk_mk_nil
    · rw [map_one]
      simp [altSum, resolve, mk_mk_nil, one_def]
  | braid b x ih =>
    obtain ⟨k, w, hk, hw, htop, hdes⟩ := ih
    obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective n b
    obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = y := ⟨y.toWord, FreeGroup.mk_toWord⟩
    refine ⟨k, signed u ++ w, ?_, hw.signed_append u, ?_, ?_⟩
    · rw [doublePoints_mul, doublePoints_ofBraid, zero_add, hk]
    · rw [top, resolve_signed_append, mk_mk_append, map_mul, resolve_ofBraid]
      exact congrArg _ htop
    · rw [map_mul, desingularize_ofBraid, hdes, altSum_signed_append]
      rw [← AddMonoidHom.coe_mulLeft, ← altSum_map]
      refine altSum_congr fun ε => ?_
      rw [AddMonoidHom.coe_mulLeft, single_mul_single, mul_one, mk_mk_append]
  | tau i x ih =>
    obtain ⟨k, w, hk, hw, htop, hdes⟩ := ih
    refine ⟨k + 1, (i, Sum.inr 0) :: shift w, ?_, hw.cons_inr_shift i, ?_, ?_⟩
    · rw [doublePoints_mul, doublePoints_τ, hk, add_comm]
    · have h1 : top ((i, Sum.inr 0) :: shift w) = (i, true) :: top w := by
        rw [top, resolve_cons_inr, resolve_shift]
        rfl
      rw [h1, mk_mk_cons_true, map_mul, resolve_τ, zpow_one, htop]
    · rw [map_mul, desingularize_τ, hdes, altSum_cons_inr_shift, sub_mul]
      congr 1
      · rw [← AddMonoidHom.coe_mulLeft, ← altSum_map]
        refine altSum_congr fun ε => ?_
        rw [AddMonoidHom.coe_mulLeft, single_mul_single, mul_one, mk_mk_cons_true]
      · rw [← AddMonoidHom.coe_mulLeft, ← altSum_map]
        refine altSum_congr fun ε => ?_
        rw [AddMonoidHom.coe_mulLeft, single_mul_single, mul_one, mk_mk_cons_false]

/-- A function of braids whose alternating sums over the marked braid words with more than `d`
marks and trivial permutation vanish is a Vassiliev invariant of order at most `d` of pure
braids. -/
theorem isVassilievOn_one_of_altSum_eq_zero {d : ℕ} (f : BraidGroup n → A)
    (hf : ∀ (k : ℕ) (w : MarkedWord n k), w.IsMarked → w.perm = 1 → d < k →
      w.altSum (fun u => f (BraidGroup.mk n (FreeGroup.mk u))) = 0) :
    IsVassilievOn (1 : Equiv.Perm (Fin n)) d f := by
  intro x hx hd
  obtain ⟨k, w, hk, hw, htop, hdes⟩ := exists_markedWord x
  have hperm : w.perm = 1 := by
    have h1 : BraidGroup.toPerm n (SingularBraidMonoid.resolve n 1 x) =
        SingularBraidMonoid.toPerm n x := rfl
    rw [perm, strandPerm_eq_toPerm_inv, htop, h1, hx, inv_one]
  have h2 := altSum_map (GroupAlgebra.linExt f).toAddMonoidHom
    (fun u => single (BraidGroup.mk n (FreeGroup.mk u)) (1 : ℤ)) w
  rw [skeinExtension_eq_linExt, hdes]
  change (GroupAlgebra.linExt f).toAddMonoidHom _ = 0
  rw [← h2]
  have h3 : (fun u => (GroupAlgebra.linExt f).toAddMonoidHom
      (single (BraidGroup.mk n (FreeGroup.mk u)) (1 : ℤ))) =
      fun u => f (BraidGroup.mk n (FreeGroup.mk u)) := by
    funext u
    change GroupAlgebra.linExt f _ = _
    rw [GroupAlgebra.linExt_single, one_smul]
  rw [h3]
  exact hf k w hw hperm (hk ▸ hd)

/-- A function of braids whose alternating sums over the marked braid words with more than `d`
marks and trivial permutation vanish takes the same value on a pure braid `b` and on its product
`c * b` with an element `c` of the `d`-th term of the lower central series of the pure braid
group (numbered from `0` as in Mathlib: the subgroup `Γ_(d+1)` of the pure braid group). -/
theorem eq_of_altSum_eq_zero {d : ℕ} (f : BraidGroup n → A)
    (hf : ∀ (k : ℕ) (w : MarkedWord n k), w.IsMarked → w.perm = 1 → d < k →
      w.altSum (fun u => f (BraidGroup.mk n (FreeGroup.mk u))) = 0)
    {c b : BraidGroup n} (hc : c ∈ (PureBraidGroup n).lowerCentralSeries d)
    (hb : b ∈ PureBraidGroup n) : f (c * b) = f b := by
  have hV := (isVassilievOn_one_iff_augPow d f).1 (isVassilievOn_one_of_altSum_eq_zero f hf)
  rw [← Subgroup.top_subtype_lowerCentralSeries] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  have hy : (single c' (1 : ℤ) - 1) * single (⟨b, hb⟩ : ↥(PureBraidGroup n)) (1 : ℤ) ∈
      GroupAlgebra.augPow ℤ ↥(PureBraidGroup n) (d + 1) :=
    GroupAlgebra.mul_mem_augPow_right
      (GroupAlgebra.single_sub_one_mem_augPow_of_mem_lowerCentralSeries hc') _
  have h := hV _ hy
  rw [map_mul, map_sub, map_one, GroupAlgebra.subgroupIncl_single,
    GroupAlgebra.subgroupIncl_single, sub_mul, one_mul, single_mul_single, mul_one, map_sub,
    GroupAlgebra.linExt_single, GroupAlgebra.linExt_single, one_smul, one_smul, sub_eq_zero] at h
  exact h

end MarkedWord

end Braid
