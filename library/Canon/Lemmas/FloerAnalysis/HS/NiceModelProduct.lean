/-
The nice pants model times thin pairs of translates.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelCore
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# The nice model with thin pairs

Besides the pants the handleslide model has, for every further circle, a small translate meeting
it in a top and a bottom point with two thin bigons from top to bottom.  Counted mod two these
cancel, so the differential of the nice model is that of the core on the first factor, and a
functional that kills every column of the matrix of the core kills its boundaries.

## Main results

* `FloerAnalysis.NiceModel.natCast_card_isIndexOne`: the parities with thin pairs.
* `FloerAnalysis.NiceModel.functional_comp_eq_zero`: functionals that kill the boundaries.
-/

open Finsupp

namespace FloerAnalysis

namespace NiceModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two thin bigons of a pair of translates, as coefficients, form a domain from `u` to `v`,
`true` being the top point. -/
def IsThinDomain (u v : Bool) (a : ℤ × ℤ) : Prop :=
  a.1 + a.2 = (if u then 1 else 0) - (if v then 1 else 0)

/-- Four times the index of a domain of a pair of thin bigons. -/
def thinIndex (a : ℤ × ℤ) : ℤ := 4 * (a.1 + a.2)

/-- A non-negative domain of index one of the core times thin pairs, from `x` to `y`. -/
def IsIndexOne (x y : Gen × (ι → Bool)) (c : Coeff × (ι → ℤ × ℤ)) : Prop :=
  IsCoreDomain x.1 y.1 c.1 ∧ IsNonneg c.1 ∧
    (∀ l, IsThinDomain (x.2 l) (y.2 l) (c.2 l) ∧ 0 ≤ (c.2 l).1 ∧ 0 ≤ (c.2 l).2) ∧
    indexFour x.1 y.1 c.1 + ∑ l, thinIndex (c.2 l) = 4

omit [Fintype ι] [DecidableEq ι] in
/-- A thin domain without coefficients joins a point to itself. -/
theorem eq_of_isThinDomain_zero {u v : Bool} (h : IsThinDomain u v 0) : u = v := by
  unfold IsThinDomain at h
  cases u <;> cases v <;> simp_all

set_option maxRecDepth 100000 in
/-- The zero domain has index zero. -/
theorem indexFour_zero (x : Gen) : indexFour x x ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0 := by
  revert x; decide +kernel

/-- A non-negative domain of index one is one of the core, the thin pairs being constant, or one
of the two bigons of one thin pair, the core being constant. -/
theorem isIndexOne_iff (x y : Gen × (ι → Bool)) (c : Coeff × (ι → ℤ × ℤ)) :
    IsIndexOne x y c ↔
      (x.2 = y.2 ∧ c.1 ∈ indexOne x.1 y.1 ∧ c.2 = 0) ∨
        (x.1 = y.1 ∧ c.1 = ⟨0, 0, 0, 0, 0, 0, 0⟩ ∧
          ∃ l, x.2 l = true ∧ y.2 l = false ∧ (∀ m ≠ l, x.2 m = y.2 m) ∧
            ∃ s : Bool, c.2 = Pi.single l (if s then (1, 0) else (0, 1))) := by
  constructor
  · rintro ⟨hd, hn, ht, hi⟩
    have hnn : ∀ l, 0 ≤ thinIndex (c.2 l) := fun l => by
      unfold thinIndex; linarith [(ht l).2.1, (ht l).2.2]
    rcases index_pos hd hn with ⟨hc0, hxy⟩ | hpos
    · right
      rw [hc0, hxy, indexFour_zero, zero_add] at hi
      refine ⟨hxy, hc0, ?_⟩
      obtain ⟨l, hl⟩ : ∃ l, 0 < thinIndex (c.2 l) := by
        by_contra hcon
        push Not at hcon
        have : ∑ l, thinIndex (c.2 l) ≤ 0 := Finset.sum_nonpos fun l _ => hcon l
        omega
      have hsum : thinIndex (c.2 l) + ∑ m ∈ Finset.univ.erase l, thinIndex (c.2 m) = 4 := by
        rw [Finset.add_sum_erase _ (fun m => thinIndex (c.2 m)) (Finset.mem_univ l)]
        exact hi
      have hrest : 0 ≤ ∑ m ∈ Finset.univ.erase l, thinIndex (c.2 m) :=
        Finset.sum_nonneg fun m _ => hnn m
      obtain ⟨hl1, hla, hlb⟩ := ht l
      have h4 : thinIndex (c.2 l) = 4 := by unfold thinIndex at *; omega
      have hz : ∀ m ≠ l, c.2 m = 0 := fun m hm => by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn m).1
          (show ∑ m ∈ Finset.univ.erase l, thinIndex (c.2 m) = 0 by omega) m (by simp [hm])
        obtain ⟨-, ha, hb⟩ := ht m
        unfold thinIndex at h0
        ext <;> simp <;> omega
      unfold thinIndex at h4
      unfold IsThinDomain at hl1
      obtain ⟨hxl, hyl⟩ : x.2 l = true ∧ y.2 l = false := by
        cases hx : x.2 l <;> cases hy : y.2 l <;> simp [hx, hy] at hl1 ⊢ <;> omega
      refine ⟨l, hxl, hyl, fun m hm => eq_of_isThinDomain_zero (hz m hm ▸ (ht m).1), ?_⟩
      refine ⟨decide ((c.2 l).1 = 1), funext fun m => ?_⟩
      rcases eq_or_ne m l with rfl | hm
      · rw [Pi.single_eq_same]
        by_cases h1 : (c.2 m).1 = 1
        · simp [h1]; ext <;> simp <;> omega
        · simp [h1]; ext <;> simp <;> omega
      · rw [Pi.single_eq_of_ne hm, hz m hm]
    · left
      have hs : 0 ≤ ∑ l, thinIndex (c.2 l) := Finset.sum_nonneg fun l _ => hnn l
      have hz : ∀ l, c.2 l = 0 := fun l => by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn m).1
          (show ∑ l, thinIndex (c.2 l) = 0 by omega) l (Finset.mem_univ l)
        obtain ⟨-, ha, hb⟩ := ht l
        unfold thinIndex at h0
        ext <;> simp <;> omega
      refine ⟨funext fun l => eq_of_isThinDomain_zero (hz l ▸ (ht l).1),
        mem_indexOne.2 ⟨hd, hn, by omega⟩, funext hz⟩
  · rintro (⟨hxy, hc, h2⟩ | ⟨hxy, hc, l, hxl, hyl, hrest, s, h2⟩)
    · obtain ⟨hd, hn, hi⟩ := mem_indexOne.1 hc
      refine ⟨hd, hn, fun l => ?_, ?_⟩
      · simp [h2, hxy, IsThinDomain]
      · simp [h2, thinIndex, hi]
    · refine ⟨?_, ?_, fun m => ?_, ?_⟩
      · rw [hc, hxy]; simp [IsCoreDomain]
      · rw [hc]; decide
      · rcases eq_or_ne m l with rfl | hm
        · cases s <;> simp [h2, IsThinDomain, hxl, hyl]
        · simp [h2, Pi.single_eq_of_ne hm, IsThinDomain, hrest m hm]
      · rw [hc, hxy, indexFour_zero, zero_add, Finset.sum_eq_single l]
        · cases s <;> simp [h2, thinIndex]
        · intro m _ hm
          simp [h2, Pi.single_eq_of_ne hm, thinIndex]
        · simp

/-- **Parities with thin pairs.**  The index one domains are finitely many, and their number is,
mod two, the entry of the core if the thin coordinates agree, and zero otherwise. -/
theorem natCast_card_isIndexOne (x y : Gen × (ι → Bool)) :
    {c : Coeff × (ι → ℤ × ℤ) | IsIndexOne x y c}.Finite ∧
      (Nat.card {c : Coeff × (ι → ℤ × ℤ) // IsIndexOne x y c} : ZMod 2) =
        if x.2 = y.2 then matrix x.1 y.1 else 0 := by
  classical
  set A : Finset (Coeff × (ι → ℤ × ℤ)) :=
    if x.2 = y.2 then (indexOne x.1 y.1).image (fun c => (c, 0)) else ∅ with hA
  set L : Finset ι := Finset.univ.filter fun l =>
    x.1 = y.1 ∧ x.2 l = true ∧ y.2 l = false ∧ ∀ m ≠ l, x.2 m = y.2 m with hL
  set B : Finset (Coeff × (ι → ℤ × ℤ)) := (L ×ˢ (Finset.univ : Finset Bool)).image fun p =>
    (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single p.1 (if p.2 then ((1 : ℤ), (0 : ℤ)) else (0, 1))) with hB
  have hset : {c : Coeff × (ι → ℤ × ℤ) | IsIndexOne x y c} = ↑(A ∪ B) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      isIndexOne_iff, hA, hB, hL]
    constructor
    · rintro (⟨h, hc, h2⟩ | ⟨h, hc, l, a, b, e, s, h2⟩)
      · left
        rw [if_pos h, Finset.mem_image]
        exact ⟨c.1, hc, Prod.ext rfl h2.symm⟩
      · right
        rw [Finset.mem_image]
        exact ⟨(l, s), by simp [h, a, b]; exact e, Prod.ext hc.symm h2.symm⟩
    · rintro (h | h)
      · split_ifs at h with hxy
        · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 h
          exact Or.inl ⟨hxy, hc', rfl⟩
        · simp at h
      · obtain ⟨⟨l, s⟩, hl, rfl⟩ := Finset.mem_image.1 h
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hl
        exact Or.inr ⟨hl.1, rfl, l, hl.2.1, hl.2.2.1, hl.2.2.2, s, rfl⟩
  refine ⟨hset ▸ (A ∪ B).finite_toSet, ?_⟩
  have hcard : Nat.card {c : Coeff × (ι → ℤ × ℤ) // IsIndexOne x y c} = (A ∪ B).card := by
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
  rw [hcard, Finset.card_union_of_disjoint]
  swap
  · rw [Finset.disjoint_left]
    intro c hcA hcB
    obtain ⟨⟨l, s⟩, -, rfl⟩ := Finset.mem_image.1 hcB
    by_cases hxy : x.2 = y.2
    · rw [hA, if_pos hxy] at hcA
      obtain ⟨c', -, hc'⟩ := Finset.mem_image.1 hcA
      have := congrFun (congrArg Prod.snd hc') l
      cases s <;> simp [Prod.ext_iff] at this
    · rw [hA, if_neg hxy] at hcA
      exact Finset.notMem_empty _ hcA
  have hBcard : B.card = L.card * 2 := by
    rw [hB, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
      Fintype.card_bool]
    rintro ⟨l, s⟩ ⟨m, t⟩ h
    have h' := congrArg Prod.snd h
    dsimp only at h'
    have hlm : l = m := by
      by_contra hne
      have := congrFun h' l
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      cases s <;> simp [Prod.ext_iff] at this
    subst hlm
    have := congrFun h' l
    simp only [Pi.single_eq_same] at this
    cases s <;> cases t <;> simp [Prod.ext_iff] at this ⊢
  rw [Nat.cast_add, hBcard, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, mul_zero,
    add_zero]
  simp only [hA]
  split_ifs with h
  · rw [matrix, Finset.card_image_of_injective]
    exact fun a b hab => (Prod.ext_iff.1 hab).1
  · simp

section Cycles

variable {D : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Gen × (ι → Bool) →₀ ZMod 2)}
  (hD : ∀ x y, D (single x 1) y = if x.2 = y.2 then matrix x.1 y.1 else 0)
include hD

omit [DecidableEq ι] in
/-- A linear functional on generators that kills every column of the matrix kills the image. -/
theorem functional_comp_eq_zero (s : Finset Gen) (t : ι → Bool)
    (hs : ∀ g, ∑ h ∈ s, matrix g h = 0) (v : Gen × (ι → Bool) →₀ ZMod 2) :
    ∑ h ∈ s, D v (h, t) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | single x c =>
    have e : single x c = c • single x (1 : ZMod 2) := by simp
    rw [e, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hD]
    by_cases hx : x.2 = t
    · simp [hx, hs]
    · simp [hx]

end Cycles

end NiceModel

end FloerAnalysis
