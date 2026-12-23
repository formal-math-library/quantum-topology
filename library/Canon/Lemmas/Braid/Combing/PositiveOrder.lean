import Canon.Lemmas.Braid.Combing.LexOrder
import Canon.Lemmas.Braid.DeleteStrand
import Canon.Lemmas.Braid.LabelledExponent
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.WellFounded
import Mathlib.Order.PiLex

/-!
# Positive pure braids are well ordered

Along the combing order, every non-empty set of positive pure braids has a least element.  By
induction on the number of strands one may fix the braid that is left when the last strand is
forgotten, which is again positive.  The exponents of the factor of the last strand count
crossings of a positive word, so they are natural numbers; they decide the Magnus comparison at
the degree one, and one may fix them as well.  Then the exponent sum is fixed, and only finitely
many positive braids have a given exponent sum.

## Main results

* `Braid.exists_least_combedLT_of_positive`: the least element.
-/

namespace Braid

open BraidGroup Combing FreeAlgebra
open PureBraidGroup (strandHom)

variable {m : ℕ}

/-- The exponent of the letter `i` in an element of a free group, read off the linear term of its
Magnus expansion. -/
noncomputable def letterExp (i : Fin m) : FreeGroup (Fin m) →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (wordCoeff ℤ [i] ((FreeGroup.magnus ℤ (Fin m) u).val - 1))
  map_one' := by simp [wordCoeff]
  map_mul' u v := by
    rw [← ofAdd_add, wordCoeff, wordCoeff, wordCoeff, List.length_singleton,
      FreeGroup.component_one_magnus_sub_one_mul, map_add, Finsupp.add_apply]

/-- The exponent of a letter in a letter. -/
theorem letterExp_of (i k : Fin m) :
    letterExp i (FreeGroup.of k) = Multiplicative.ofAdd (if k = i then 1 else 0) := by
  have h : GradedCompletion.component (gradedPart ℤ (Fin m)) 1
      ((FreeGroup.magnus ℤ (Fin m) (FreeGroup.of k)).val - 1) = ι ℤ k := by
    rw [map_sub, FreeGroup.component_magnus_of, if_neg one_ne_zero, if_pos rfl,
      GradedCompletion.component_one, if_neg one_ne_zero, sub_zero]
  change Multiplicative.ofAdd ((basisFreeMonoid ℤ (Fin m)).repr (GradedCompletion.component
    (gradedPart ℤ (Fin m)) [i].length _) (FreeMonoid.ofList [i])) = _
  rw [List.length_singleton, h, ← mul_one (ι ℤ k)]
  by_cases hki : k = i
  · rw [if_pos hki, hki, repr_ι_mul_cons, repr_one_nil]
  · rw [if_neg hki, repr_ι_mul_of_ne ℤ k [i] (fun u hu => hki (List.cons.inj hu).1.symm)]

/-- A first letter whose exponents differ decides the comparison of Magnus expansions. -/
theorem magnusOrd_of_letterExp_lt {u v : FreeGroup (Fin m)} (i : Fin m)
    (hlt : Multiplicative.toAdd (letterExp i u) < Multiplicative.toAdd (letterExp i v))
    (heq : ∀ j < i, letterExp j u = letterExp j v) : magnusOrd m u v := by
  have key : ∀ (j : Fin m) w, Multiplicative.toAdd (letterExp j w) =
      wordCoeff ℤ [j] (FreeGroup.magnus ℤ (Fin m) w).val := by
    intro j w
    change wordCoeff ℤ [j] _ = _
    simp [wordCoeff]
  refine ⟨[i], fun w hw => ?_, by rw [← key, ← key]; exact hlt⟩
  rcases hw with hw | ⟨hw, hw2⟩
  · obtain rfl : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    rw [wordCoeff, wordCoeff, List.length_nil, FreeGroup.component_zero_magnus,
      FreeGroup.component_zero_magnus]
  · obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hw
    rw [← key, ← key, heq j ((List.cons_lt_cons_iff.mp hw2).resolve_right fun h => lt_irrefl _ h.2)]

/-- The weight that counts the crossings in which the strand `i` is left of the strand `l`. -/
def pairCount {N : ℕ} (i l : Fin N) (x y : Fin N) : ℤ := if x = i ∧ y = l then 1 else 0

/-- A generator acts on labellings with a counter by its step. -/
theorem unop_weightHom_gen {ι : Type*} {N : ℕ} (φ : ι → ι → ℤ) {k : ℕ} (h : k < N - 1) :
    (weightHom φ N (gen N k)).unop = weightStep φ ⟨k, h⟩ := by
  rw [gen_of_lt h, weightHom, BraidGroup.lift_σ, MulOpposite.unop_op]

/-- A braid carries the labels along its permutation. -/
theorem unop_weightHom_fst {ι : Type*} {N : ℕ} (φ : ι → ι → ℤ) (β : BraidGroup N)
    (lab : Fin N → ι) (z : ℤ) :
    ((weightHom φ N β).unop (lab, z)).1 = lab ∘ toPerm N β := by
  have hgen : ∀ k, (hk : k < N - 1) → toPerm N (gen N k) = adjSwap N ⟨k, hk⟩ := fun k hk => by
    rw [gen_of_lt hk, toPerm, BraidGroup.lift_σ]
  induction β using gen_induction generalizing lab z with
  | one => simp
  | mul_gen g k hk ih =>
    obtain ⟨lab', z', e⟩ : ∃ lab' z', (weightHom φ N g).unop (lab, z) = (lab', z') := ⟨_, _, rfl⟩
    have h1 := ih lab z
    rw [e] at h1
    simp only at h1
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, e, unop_weightHom_gen φ hk, map_mul,
      hgen k hk, weightStep_apply]
    subst h1
    rfl
  | mul_gen_inv g k hk ih =>
    obtain ⟨lab', z', e⟩ : ∃ lab' z', (weightHom φ N g).unop (lab, z) = (lab', z') := ⟨_, _, rfl⟩
    have h1 := ih lab z
    rw [e] at h1
    simp only at h1
    rw [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, Equiv.Perm.mul_apply, e,
      unop_weightHom_gen φ hk, map_mul, map_inv, hgen k hk, weightStep_inv_apply,
      adjSwap, Equiv.swap_inv]
    subst h1
    rfl

/-- The weight of `A_{k, k+d+1}` is that of the two crossings of its two strands. -/
theorem unop_weightHom_pureGen {ι : Type*} {N : ℕ} (φ : ι → ι → ℤ) (k d : ℕ)
    (h : k + d + 1 < N) (lab : Fin N → ι) (z : ℤ) :
    (weightHom φ N (pureGen (gen N) k d)).unop (lab, z) =
      (lab, z + (φ (lab ⟨k, by omega⟩) (lab ⟨k + d + 1, h⟩) +
        φ (lab ⟨k + d + 1, h⟩) (lab ⟨k, by omega⟩))) := by
  induction d generalizing lab z with
  | zero =>
    have hk : k < N - 1 := by omega
    rw [pureGen_zero, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply,
      unop_weightHom_gen φ hk, weightStep_apply, weightStep_apply]
    refine Prod.ext (funext fun x => congrArg lab (Equiv.swap_apply_self _ _ x)) ?_
    simp only [Function.comp_apply, adjSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  | succ d ih =>
    have hk : k + d + 1 < N - 1 := by omega
    have hl : adjSwap N ⟨k + d + 1, hk⟩ ⟨k + d + 1, by omega⟩ = ⟨k + (d + 1) + 1, h⟩ :=
      Equiv.swap_apply_left _ _
    have hk' : adjSwap N ⟨k + d + 1, hk⟩ ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)
        (by simp only [ne_eq, Fin.ext_iff]; omega)
    rw [pureGen_succ, map_mul, map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_mul,
      MulOpposite.unop_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      unop_weightHom_gen φ hk, weightStep_apply, ih (by omega), Equiv.Perm.inv_eq_iff_eq,
      weightStep_apply]
    refine Prod.ext rfl ?_
    simp only [Function.comp_apply, hl, hk']
    ring

/-- A braid on fewer strands has no crossing with the strand that was added. -/
theorem unop_weightHom_inclSucc (i : Fin m) (r : BraidGroup m) (lab : Fin (m + 1) → Fin (m + 1))
    (hlab : ∀ a : Fin m, lab a.castSucc ≠ Fin.last m) (z : ℤ) :
    ((weightHom (pairCount i.castSucc (Fin.last m)) (m + 1)
      (BraidGroup.inclSucc m r)).unop (lab, z)).2 = z := by
  induction r using gen_induction generalizing lab z with
  | one => simp
  | mul_gen g k hk ih =>
    obtain ⟨lab', z', e⟩ : ∃ lab' z', (weightHom (pairCount i.castSucc (Fin.last m)) (m + 1)
      (BraidGroup.inclSucc m g)).unop (lab, z) = (lab', z') := ⟨_, _, rfl⟩
    have h1 := unop_weightHom_fst (pairCount i.castSucc (Fin.last m))
      (BraidGroup.inclSucc m g) lab z
    have h2 := ih lab hlab z
    rw [e] at h1 h2
    simp only at h1 h2
    rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, e, inclSucc_gen hk,
      unop_weightHom_gen _ (show k < m + 1 - 1 by omega), weightStep_apply, h2]
    have hne : lab' ⟨k + 1, by omega⟩ ≠ Fin.last m := by
      rw [h1, Function.comp_apply, show (⟨k + 1, by omega⟩ : Fin (m + 1)) =
        (⟨k + 1, by omega⟩ : Fin m).castSucc from rfl, Combing.toPerm_inclSucc_castSucc]
      exact hlab _
    simp [pairCount, hne]
  | mul_gen_inv g k hk ih =>
    obtain ⟨lab', z', e⟩ : ∃ lab' z', (weightHom (pairCount i.castSucc (Fin.last m)) (m + 1)
      (BraidGroup.inclSucc m g)).unop (lab, z) = (lab', z') := ⟨_, _, rfl⟩
    have h1 := unop_weightHom_fst (pairCount i.castSucc (Fin.last m))
      (BraidGroup.inclSucc m g) lab z
    have h2 := ih lab hlab z
    rw [e] at h1 h2
    simp only at h1 h2
    rw [map_mul, map_mul, map_inv, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv,
      Equiv.Perm.mul_apply, e, inclSucc_gen hk,
      unop_weightHom_gen _ (show k < m + 1 - 1 by omega), weightStep_inv_apply, h2]
    have hne : lab' ⟨k, by omega⟩ ≠ Fin.last m := by
      rw [h1, Function.comp_apply, show (⟨k, by omega⟩ : Fin (m + 1)) =
        (⟨k, by omega⟩ : Fin m).castSucc from rfl, Combing.toPerm_inclSucc_castSucc]
      exact hlab _
    simp [pairCount, hne]

/-- The weight of a braid of the free subgroup of the last strand is an exponent of its word. -/
theorem unop_weightHom_freeToBraid (i : Fin m) (u : FreeGroup (Fin m)) (z : ℤ) :
    (weightHom (pairCount i.castSucc (Fin.last m)) (m + 1) (freeToBraid m u)).unop (id, z) =
      (id, z + Multiplicative.toAdd (letterExp i u)) := by
  induction u using FreeGroup.induction_on generalizing z with
  | C1 => simp
  | of k =>
    have hk := k.isLt
    have e : (⟨k.val + (m - k.val - 1) + 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [freeToBraid_of, unop_weightHom_pureGen _ k.val (m - k.val - 1) (by omega), letterExp_of,
      toAdd_ofAdd, e]
    simp [pairCount, Fin.ext_iff, hk.ne, Nat.ne_of_gt i.isLt]
  | inv_of k ih =>
    rw [map_inv, map_inv, map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, ih, toAdd_inv,
      add_assoc, neg_add_cancel, add_zero]
  | mul g h hg hh =>
    rw [map_mul, map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hg, hh, toAdd_mul,
      add_assoc]

/-- A positive braid does not lower a counter with non-negative weights. -/
theorem le_unop_weightHom_of_positive {ι : Type*} {N : ℕ} {φ : ι → ι → ℤ}
    (hφ : ∀ x y, 0 ≤ φ x y) {β : BraidGroup N} (hβ : β ∈ positiveSubmonoid N)
    (lab : Fin N → ι) (z : ℤ) : z ≤ ((weightHom φ N β).unop (lab, z)).2 := by
  rw [positiveSubmonoid] at hβ
  induction hβ using Submonoid.closure_induction generalizing lab z with
  | mem b hb =>
    obtain ⟨k, rfl⟩ := hb
    rw [← gen_of_lt k.isLt, unop_weightHom_gen φ k.isLt, weightStep_apply]
    exact le_add_of_nonneg_right (hφ _ _)
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    exact (ha lab z).trans (hb _ _)

/-- The exponents of the factor of the last strand of a positive pure braid are non-negative. -/
theorem letterExp_nonneg_of_positive {r : ↥(PureBraidGroup m)} {u : FreeGroup (Fin m)}
    (h : ((PureBraidGroup.inclSucc m r * strandHom (m + 1) (Fin.last m) u :
      ↥(PureBraidGroup (m + 1))) : BraidGroup (m + 1)) ∈ positiveSubmonoid (m + 1)) (i : Fin m) :
    0 ≤ Multiplicative.toAdd (letterExp i u) := by
  have hle := le_unop_weightHom_of_positive (φ := pairCount i.castSucc (Fin.last m))
    (fun x y => by unfold pairCount; split_ifs <;> omega) h id 0
  have h1 := unop_weightHom_fst (pairCount i.castSucc (Fin.last m))
    (BraidGroup.inclSucc m (r : BraidGroup m)) id 0
  have h2 := unop_weightHom_inclSucc i (r : BraidGroup m) id
    (fun a => (Fin.castSucc_lt_last a).ne) 0
  have hp : toPerm (m + 1) (BraidGroup.inclSucc m (r : BraidGroup m)) = 1 :=
    PureBraidGroup.mem_iff.1 ((PureBraidGroup.inclSucc m r).2)
  rw [hp] at h1
  have h3 : (weightHom (pairCount i.castSucc (Fin.last m)) (m + 1)
      (BraidGroup.inclSucc m (r : BraidGroup m))).unop (id, 0) = (id, 0) := Prod.ext h1 h2
  rw [Subgroup.coe_mul, PureBraidGroup.strandHom_last, map_mul, MulOpposite.unop_mul,
    Equiv.Perm.mul_apply, show ((PureBraidGroup.inclSucc m r : ↥(PureBraidGroup (m + 1))) :
      BraidGroup (m + 1)) = BraidGroup.inclSucc m (r : BraidGroup m) from rfl, h3,
    unop_weightHom_freeToBraid, zero_add] at hle
  exact hle

/-- The exponent sum of a braid of the free subgroup of the last strand. -/
theorem exponentSum_freeToBraid (u : FreeGroup (Fin m)) :
    exponentSum (m + 1) (freeToBraid m u) = ∏ i, letterExp i u ^ 2 := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    have hk := k.isLt
    rw [freeToBraid_of_eq_A, PureBraidGroup.exponentSum_A (Fin.castSucc_lt_last k).ne,
      Finset.prod_eq_single k]
    · rw [letterExp_of, if_pos rfl, ← ofAdd_nsmul]
      rfl
    · intro i _ hne
      rw [letterExp_of, if_neg (Ne.symm hne), ofAdd_zero, one_pow]
    · simp
  | inv_of k ih => simp only [map_inv, ih, inv_pow, Finset.prod_inv_distrib]
  | mul g h hg hh => simp only [map_mul, hg, hh, mul_pow, Finset.prod_mul_distrib]

/-- Only finitely many positive braids have a given exponent sum. -/
theorem finite_positive_exponentSum (N : ℕ) (L : ℤ) :
    {β : BraidGroup N | β ∈ positiveSubmonoid N ∧
      Multiplicative.toAdd (exponentSum N β) = L}.Finite := by
  refine ((List.finite_length_eq (Fin (N - 1)) L.toNat).image
    fun l => (l.map σ).prod).subset ?_
  rintro β ⟨hβ, hL⟩
  obtain ⟨l', rfl⟩ : ∃ l : List (Fin (N - 1)), (l.map σ).prod = β := by
    clear hL
    rw [positiveSubmonoid] at hβ
    induction hβ using Submonoid.closure_induction with
    | mem b hb =>
      obtain ⟨k, rfl⟩ := hb
      exact ⟨[k], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨la, rfl⟩ := ha
      obtain ⟨lb, rfl⟩ := hb
      exact ⟨la ++ lb, by simp⟩
  refine ⟨l', ?_, rfl⟩
  have h : ∀ l : List (Fin (N - 1)),
      Multiplicative.toAdd (exponentSum N (l.map σ).prod) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, toAdd_exponentSum_mul, toAdd_exponentSum_σ, ih,
        List.length_cons]
      push_cast
      ring
  rw [h] at hL
  simp only [Set.mem_ofPred_eq, ← hL, Int.toNat_natCast]

/-- **Every non-empty set of positive pure braids has a least element** for the combing order. -/
theorem exists_least_combedLT_of_positive (m : ℕ) (S : Set ↥(PureBraidGroup m)) (hne : S.Nonempty)
    (hS : ∀ β ∈ S, (β : BraidGroup m) ∈ positiveSubmonoid m) :
    ∃ β ∈ S, ∀ β' ∈ S, β' ≠ β → CombedLT magnusOrd β β' := by
  induction m with
  | zero =>
    obtain ⟨β, hβ⟩ := hne
    refine ⟨β, hβ, fun β' _ hne' => ?_⟩
    have : Subsingleton (BraidGroup 0) := subsingleton_of_le_one (by omega)
    exact absurd (Subsingleton.elim β' β) hne'
  | succ m ih =>
    have hsplit : ∀ β : ↥(PureBraidGroup (m + 1)), ∃ (r : ↥(PureBraidGroup m))
        (u : FreeGroup (Fin m)),
        PureBraidGroup.inclSucc m r * strandHom (m + 1) (Fin.last m) u = β :=
      exists_inclSucc_mul_strandHom
    choose rOf uOf hru using hsplit
    have hr : ∀ β, rOf β = (combing m β).right := fun β => by
      conv_rhs => rw [← hru β, combing_inclSucc_mul_strandHom]
    obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, hr₀⟩ := ih (rOf '' S) (hne.image _) (by
      rintro _ ⟨β, hβ, rfl⟩
      rw [hr]
      exact combing_right_mem_positiveSubmonoid (hS β hβ))
    let exps : ↥(PureBraidGroup (m + 1)) → Lex (Fin m → ℕ) := fun β =>
      toLex fun i => (Multiplicative.toAdd (letterExp i (uOf β))).toNat
    obtain ⟨_, ⟨β₂, ⟨hβ₂, hr₂⟩, rfl⟩, hd₀⟩ := wellFounded_lt.has_min
      (exps '' {β ∈ S | rOf β = rOf β₁}) ⟨_, β₁, ⟨hβ₁, rfl⟩, rfl⟩
    let T : Set ↥(PureBraidGroup (m + 1)) :=
      {β ∈ S | rOf β = rOf β₁ ∧ exps β = exps β₂}
    have hnn : ∀ β ∈ S, ∀ i, 0 ≤ Multiplicative.toAdd (letterExp i (uOf β)) := fun β hβ i =>
      letterExp_nonneg_of_positive (r := rOf β) (by rw [hru]; exact hS β hβ) i
    have hexp : ∀ β ∈ T, ∀ i, letterExp i (uOf β) = letterExp i (uOf β₂) := by
      rintro β ⟨hβ, -, he⟩ i
      have h1 : (Multiplicative.toAdd (letterExp i (uOf β))).toNat =
          (Multiplicative.toAdd (letterExp i (uOf β₂))).toNat := congrFun (toLex.injective he) i
      refine Multiplicative.toAdd.injective ?_
      rw [← Int.toNat_of_nonneg (hnn β hβ i), ← Int.toNat_of_nonneg (hnn β₂ hβ₂ i), h1]
    have hfin : T.Finite := by
      refine Set.Finite.of_finite_image ((finite_positive_exponentSum (m + 1)
        (Multiplicative.toAdd (exponentSum (m + 1) (β₂ : BraidGroup (m + 1))))).subset ?_)
        Subtype.val_injective.injOn
      rintro _ ⟨β, hβT, rfl⟩
      refine ⟨hS β hβT.1, congrArg _ ?_⟩
      rw [← hru β, ← hru β₂, hβT.2.1, hr₂, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul,
        PureBraidGroup.strandHom_last, PureBraidGroup.strandHom_last, exponentSum_freeToBraid,
        exponentSum_freeToBraid]
      exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [hexp β hβT i])
    have := isStrictTotalOrder_combedLT (m := m + 1) isStrictTotalOrder_magnusOrd
    have hwf : T.WellFoundedOn (CombedLT magnusOrd) := hfin.wellFoundedOn
    obtain ⟨⟨β, hβT'⟩, -, hmin⟩ := WellFounded.has_min hwf Set.univ
      ⟨⟨β₂, hβ₂, hr₂, rfl⟩, trivial⟩
    refine ⟨β, hβT'.1, fun β' hβ' hne' => ?_⟩
    rw [← hru β, ← hru β', combedLT_inclSucc_mul_iff, hβT'.2.1]
    by_cases hrr : rOf β' = rOf β₁
    · refine Or.inr ⟨hrr.symm, ?_⟩
      by_cases hee : exps β' = exps β₂
      · have hnot : ¬CombedLT magnusOrd β' β := hmin
          ⟨β', ⟨hβ', hrr, hee⟩⟩ trivial
        rw [← hru β, ← hru β', combedLT_inclSucc_mul_iff, hβT'.2.1, hrr] at hnot
        have := isStrictTotalOrder_magnusOrd m
        rcases trichotomous_of (magnusOrd m) (uOf β) (uOf β') with h | h | h
        · exact h
        · exact absurd (by rw [← hru β, ← hru β', hβT'.2.1, hrr, h]) hne'
        · exact absurd (Or.inr ⟨rfl, h⟩) hnot
      · have hlt : exps β₂ < exps β' := lt_of_le_of_ne
          (not_lt.mp (hd₀ _ ⟨β', ⟨hβ', hrr⟩, rfl⟩)) (Ne.symm hee)
        obtain ⟨i, hieq, hilt⟩ := hlt
        refine magnusOrd_of_letterExp_lt i ?_ fun j hj => ?_
        · rw [hexp β hβT' i, ← Int.toNat_of_nonneg (hnn β₂ hβ₂ i),
            ← Int.toNat_of_nonneg (hnn β' hβ' i)]
          exact_mod_cast hilt
        · refine Multiplicative.toAdd.injective ?_
          rw [hexp β hβT' j, ← Int.toNat_of_nonneg (hnn β₂ hβ₂ j),
            ← Int.toNat_of_nonneg (hnn β' hβ' j)]
          exact_mod_cast hieq j hj
    · exact Or.inl (hr₀ _ ⟨β', hβ', rfl⟩ hrr)

end Braid
