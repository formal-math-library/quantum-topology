import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Simplicial modules on strict chains of a linear order

For a simplicial module `X` and a linear order `O` without largest element, the complex of finite
strict chains of `O` with coefficients in `X` (diagonal faces) has the homology of the alternating
face complex of `X`. The proof moves the vertices of a cycle one at a time onto fixed points
`t 0 > t 1 > ...` above its support, by the degeneracies of `X`.

## Main results

* `Blob.StrictChains.exists_cycle_augment_sub`: surjectivity in homology.
* `Blob.StrictChains.exists_boundary_of_augment`: injectivity in homology.
-/

open Finsupp

namespace Blob.StrictChains

/-- Face and degeneracy maps of a simplicial module, with the identities used below. -/
structure FaceData (k : Type*) [CommRing k] (X : ℕ → Type*) [∀ n, AddCommGroup (X n)]
    [∀ n, Module k (X n)] where
  /-- The faces. -/
  d : ∀ n, Fin (n + 2) → X (n + 1) →ₗ[k] X n
  /-- The degeneracies. -/
  s : ∀ n, Fin (n + 1) → X n →ₗ[k] X (n + 1)
  d_d : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ x : X (n + 2),
    d n i (d (n + 1) j.succ x) = d n j (d (n + 1) i.castSucc x)
  d_s_self : ∀ n (i : Fin (n + 1)) (x : X n), d n i.castSucc (s n i x) = x
  d_s_succ : ∀ n (i : Fin (n + 1)) (x : X n), d n i.succ (s n i x) = x
  d_s_of_le : ∀ n (i : Fin (n + 2)) (j : Fin (n + 1)), i ≤ j.castSucc → ∀ x : X (n + 1),
    d (n + 1) i.castSucc (s (n + 1) j.succ x) = s n j (d n i x)
  d_s_of_lt : ∀ n (i : Fin (n + 2)) (j : Fin (n + 1)), j.castSucc < i → ∀ x : X (n + 1),
    d (n + 1) i.succ (s (n + 1) j.castSucc x) = s n j (d n i x)

variable {k : Type*} [CommRing k] {O : Type*} {X : ℕ → Type*} [∀ n, AddCommGroup (X n)]
  [∀ n, Module k (X n)] (S : FaceData k X)

/-- The alternating sum of the faces of `X`. -/
def faceSum (n : ℕ) : X (n + 1) →ₗ[k] X n := ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • S.d n i

/-- Tuples of `n + 1` points with coefficients in `X n`. -/
abbrev Chains (O : Type*) (X : ℕ → Type*) [∀ n, AddCommGroup (X n)] (n : ℕ) :=
  (Fin (n + 1) → O) →₀ X n

/-- The differential of the complex of tuples. -/
noncomputable def bd (n : ℕ) : Chains O X (n + 1) →ₗ[k] Chains O X n :=
  lsum k fun v => ∑ i : Fin (n + 2),
    (-1 : k) ^ (i : ℕ) • (lsingle (v ∘ i.succAbove)).comp (S.d n i)

/-- The map forgetting the points. -/
noncomputable def augment (n : ℕ) : Chains O X n →ₗ[k] X n := lsum k fun _ => LinearMap.id

@[simp]
theorem bd_single (n : ℕ) (v : Fin (n + 2) → O) (x : X (n + 1)) :
    bd S n (single v x) =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • single (v ∘ i.succAbove) (S.d n i x) := by
  rw [bd, lsum_single]
  simp

@[simp]
theorem augment_single (n : ℕ) (v : Fin (n + 1) → O) (x : X n) :
    augment (k := k) n (single v x) = x := by
  rw [augment, lsum_single, LinearMap.id_apply]

theorem augment_bd (n : ℕ) (z : Chains O X (n + 1)) :
    augment (k := k) n (bd S n z) = faceSum S n (augment (k := k) (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v x => simp [faceSum]

/-- The differential of the complex of tuples squares to zero. -/
theorem bd_bd (n : ℕ) (z : Chains O X (n + 2)) : bd S n (bd S (n + 1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v x =>
    let F : Fin (n + 2) × Fin (n + 3) → Chains O X n := fun p =>
      ((-1 : k) ^ (p.2 : ℕ) * (-1 : k) ^ (p.1 : ℕ)) •
        single ((v ∘ p.2.succAbove) ∘ p.1.succAbove) (S.d n p.1 (S.d (n + 1) p.2 x))
    have hF : bd S n (bd S (n + 1) (single v x)) = ∑ p, F p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [F, bd_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [hF, ← Finset.sum_add_sum_compl
      {p : Fin (n + 2) × Fin (n + 3) | (p.2 : ℕ) ≤ p.1}, ← eq_neg_iff_add_eq_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨(p.2 : ℕ),
      lt_of_le_of_lt (Finset.mem_filter.1 hp).2 p.1.isLt⟩, p.1.succ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      omega
    · intro p _ q _ h
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro p hp
      simp only [Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨p.2 - 1, by omega⟩, p.1.castSucc), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        omega
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp; omega
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hj : (⟨(j : ℕ), lt_of_le_of_lt hp i.isLt⟩ : Fin (n + 2)).castSucc = j := rfl
      have hd := S.d_d n ⟨(j : ℕ), lt_of_le_of_lt hp i.isLt⟩ i (Fin.le_def.2 hp) x
      rw [hj] at hd
      have hv : (v ∘ j.succAbove) ∘ i.succAbove =
          (v ∘ i.succ.succAbove) ∘ Fin.succAbove ⟨(j : ℕ), lt_of_le_of_lt hp i.isLt⟩ := by
        funext l
        simp only [Function.comp_apply]
        refine congrArg v (Fin.ext ?_)
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> simp_all <;> omega
      simp only [F, hd, hv, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_mul, neg_smul, neg_neg]
      rw [mul_comm]

/-- Insert the point `t` in front of vertex `a` and double that vertex of the
coefficient, with the sign of the position. -/
noncomputable def move (n : ℕ) (a : Fin (n + 1)) (t : O) :
    Chains O X n →ₗ[k] Chains O X (n + 1) :=
  lsum k fun v => (-1 : k) ^ (a : ℕ) • (lsingle (a.castSucc.insertNth t v)).comp (S.s n a)

@[simp]
theorem move_single (n : ℕ) (a : Fin (n + 1)) (t : O) (v : Fin (n + 1) → O) (x : X n) :
    move S n a t (single v x) =
      (-1 : k) ^ (a : ℕ) • single (a.castSucc.insertNth t v) (S.s n a x) := by
  rw [move, lsum_single]
  simp

/-- The effect of moving vertex `a` to `t`. -/
noncomputable def replace (n : ℕ) (a : Fin (n + 1)) (t : O) :
    Chains O X (n + 1) →ₗ[k] Chains O X (n + 1) :=
  lsum k fun v => (lsingle (Function.update v a.castSucc t)).comp
    (LinearMap.id - (S.s n a).comp (S.d n a.castSucc))

@[simp]
theorem replace_single (n : ℕ) (a : Fin (n + 1)) (t : O) (v : Fin (n + 2) → O) (x : X (n + 1)) :
    replace S n a t (single v x) =
      single (Function.update v a.castSucc t) (x - S.s n a (S.d n a.castSucc x)) := by
  rw [replace, lsum_single]
  simp

theorem insertNth_comp_succAbove_succ (n : ℕ) (a : Fin (n + 1)) (t : O) (v : Fin (n + 1) → O) :
    (a.castSucc.insertNth t v : Fin (n + 2) → O) ∘ a.succ.succAbove = Function.update v a t := by
  funext l
  rcases lt_trichotomy l a with h | h | h
  · have e : a.succ.succAbove l = a.castSucc.succAbove l := by
      rw [Fin.succAbove_of_castSucc_lt _ _
          ((Fin.castSucc_lt_castSucc_iff.2 h).trans (Fin.castSucc_lt_succ)),
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
    simp [Function.comp_apply, e, h.ne]
  · subst h
    simp [Function.comp_apply]
  · have e : a.succ.succAbove l = a.castSucc.succAbove l := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le)]
    simp [Function.comp_apply, e, h.ne']

theorem insertNth_comp_succAbove_of_lt (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1)) (t : O)
    (v : Fin (n + 2) → O) (h : a.castSucc < i) :
    (a.castSucc.castSucc.insertNth t v : Fin (n + 3) → O) ∘ i.succ.succAbove =
      a.castSucc.insertNth t (v ∘ i.succAbove) := by
  refine (Fin.eq_insertNth_iff).2 ⟨?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at h ⊢; omega)]
    simp
  · funext l
    simp only [Fin.removeNth_apply, Function.comp_apply]
    have e : i.succ.succAbove (a.castSucc.succAbove l) =
        a.castSucc.castSucc.succAbove (i.succAbove l) := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h ⊢
      split_ifs <;> simp_all <;> omega
    rw [e, Fin.insertNth_apply_succAbove]

/-- `move` is a homotopy from the identity to `replace` on chains whose coefficients are
killed by the faces before `a`. -/
theorem bd_move_add (n : ℕ) (a : Fin (n + 1)) (t : O) (v : Fin (n + 2) → O) (x : X (n + 1))
    (hx : ∀ i : Fin (n + 2), i < a.castSucc → S.d n i x = 0) :
    bd S (n + 1) (move S (n + 1) a.castSucc t (single v x)) +
        move S n a t (bd S n (single v x)) =
      single v x - replace S n a t (single v x) := by
  set c := (-1 : k) ^ (a : ℕ) with hc
  have hcc : c * c = 1 := by rw [hc, ← mul_pow]; simp
  let A : Fin (n + 3) → Chains O X (n + 1) := fun i => (c * (-1 : k) ^ (i : ℕ)) •
    single ((a.castSucc.castSucc.insertNth t v : Fin (n + 3) → O) ∘ i.succAbove)
      (S.d (n + 1) i (S.s (n + 1) a.castSucc x))
  let B : Fin (n + 2) → Chains O X (n + 1) := fun i => ((-1 : k) ^ (i : ℕ) * c) •
    single (a.castSucc.insertNth t (v ∘ i.succAbove)) (S.s n a (S.d n i x))
  have hA : bd S (n + 1) (move S (n + 1) a.castSucc t (single v x)) = ∑ i, A i := by
    simp only [A, c, move_single, map_smul, bd_single, Finset.smul_sum, smul_smul, Fin.val_castSucc]
  have hB : move S n a t (bd S n (single v x)) = ∑ i, B i := by
    simp only [B, c, bd_single, map_sum, map_smul, move_single, smul_smul]
  have hA0 : ∀ i : Fin (n + 2), i < a.castSucc → A i.castSucc = 0 := by
    intro i hi
    have ha : 0 < (a : ℕ) := by simp [Fin.lt_def] at hi; omega
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), b.succ = a.castSucc :=
      ⟨⟨(a : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hib : i ≤ b.castSucc := by
      simp [Fin.le_def, Fin.lt_def, Fin.ext_iff] at hi hb ⊢; omega
    simp only [A]
    rw [← hb, S.d_s_of_le n i b hib x, hx i hi]
    simp
  have hB0 : ∀ i : Fin (n + 2), i < a.castSucc → B i = 0 := fun i hi => by simp [B, hx i hi]
  have hAB : ∀ i : Fin (n + 2), a.castSucc < i → A i.succ + B i = 0 := by
    intro i hi
    simp only [A, B]
    rw [S.d_s_of_lt n i a hi x, insertNth_comp_succAbove_of_lt n i a t v hi, ← add_smul,
      Fin.val_succ, pow_succ]
    rw [show c * ((-1 : k) ^ (i : ℕ) * -1) + (-1 : k) ^ (i : ℕ) * c = 0 by ring, zero_smul]
  have hA1 : A a.castSucc.castSucc = single v x := by
    simp only [A, Fin.val_castSucc]
    rw [S.d_s_self (n + 1) a.castSucc x, ← hc, hcc, one_smul]
    congr 1
    funext l
    simp
  have hA2 : A a.castSucc.succ = -single (Function.update v a.castSucc t) x := by
    simp only [A, Fin.val_succ, Fin.val_castSucc]
    rw [S.d_s_succ (n + 1) a.castSucc x, insertNth_comp_succAbove_succ, pow_succ, ← hc,
      mul_neg, mul_one, mul_neg, hcc, neg_smul, one_smul]
  have hB1 : B a.castSucc =
      single (Function.update v a.castSucc t) (S.s n a (S.d n a.castSucc x)) := by
    simp only [B, Fin.val_castSucc]
    rw [← hc, hcc, one_smul]
    congr 1
    refine (Fin.insertNth_eq_iff).2 ⟨by simp, ?_⟩
    funext l
    simp [Fin.removeNth_apply]
  have hsum : ∑ i, A i + ∑ i, B i =
      A a.castSucc.castSucc + A a.castSucc.succ + B a.castSucc := by
    rw [Fin.sum_univ_succAbove A a.castSucc.castSucc, add_assoc, ← Finset.sum_add_distrib,
      Fintype.sum_eq_single a.castSucc, Fin.succAbove_castSucc_self]
    · exact (add_assoc _ _ _).symm
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h), hA0 i h, hB0 i h,
        add_zero]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le), hAB i h]
  rw [hA, hB, hsum, hA1, hA2, hB1, replace_single, Finsupp.single_sub]
  abel

/-- The last moving step replaces the last vertex without changing the coefficient. -/
theorem bd_move_last (n : ℕ) (t : O) (v : Fin (n + 1) → O) (x : X n)
    (hx : ∀ i : Fin (n + 2), (i : ℕ) < n → S.d n i (S.s n (Fin.last n) x) = 0) :
    bd S n (move S n (Fin.last n) t (single v x)) =
      single v x - single (Function.update v (Fin.last n) t) x := by
  have hcc : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by rw [← mul_pow]; simp
  simp only [move_single, map_smul, bd_single, Fin.sum_univ_castSucc, Fin.val_last,
    Fin.val_castSucc]
  rw [Finset.sum_eq_zero fun i _ => by
    rw [hx i.castSucc.castSucc (by simp), Finsupp.single_zero, smul_zero]]
  rw [← Fin.succ_last n, S.d_s_self, S.d_s_succ, insertNth_comp_succAbove_succ,
    Fin.insertNth_comp_succAbove, zero_add, smul_add, smul_smul, smul_smul, pow_succ, ← mul_assoc, hcc,
    one_smul, one_mul, neg_one_smul, sub_eq_add_neg]

/-- The coefficient change made by moving vertex `a`. -/
def step (n : ℕ) (a : Fin (n + 1)) : X (n + 1) →ₗ[k] X (n + 1) :=
  LinearMap.id - (S.s n a).comp (S.d n a.castSucc)

/-- The first `m` coefficient changes, one after the other. -/
def normalizeTo (n : ℕ) : ℕ → (X (n + 1) →ₗ[k] X (n + 1))
  | 0 => LinearMap.id
  | m + 1 => if h : m < n + 1 then (step S n ⟨m, h⟩).comp (normalizeTo n m) else normalizeTo n m

theorem augment_replace (n : ℕ) (a : Fin (n + 1)) (t : O) (z : Chains O X (n + 1)) :
    augment (k := k) (n + 1) (replace S n a t z) =
      step S n a (augment (k := k) (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single v x => simp [step]

theorem d_step (n : ℕ) (a : Fin (n + 1)) (x : X (n + 1))
    (hx : ∀ i : Fin (n + 2), (i : ℕ) < a → S.d n i x = 0) (i : Fin (n + 2))
    (hi : (i : ℕ) < a + 1) : S.d n i (step S n a x) = 0 := by
  simp only [step, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
  rcases Nat.lt_or_ge (i : ℕ) a with h | h
  · rw [hx i h, zero_sub, neg_eq_zero]
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), b.succ = a :=
        ⟨⟨(a : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hb
      simp only [Fin.val_succ] at h
      have hib : (⟨(i : ℕ), by omega⟩ : Fin (n + 2)) ≤ b.castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc]; omega
      have hic : (⟨(i : ℕ), by omega⟩ : Fin (n + 2)).castSucc = i := rfl
      have e := S.d_s_of_le n ⟨(i : ℕ), by omega⟩ b hib (S.d (n + 1) b.succ.castSucc x)
      have e' := S.d_d n ⟨(i : ℕ), by omega⟩ b.castSucc hib x
      rw [hic] at e e'
      rw [Fin.succ_castSucc] at e'
      rw [e, e', hx i (by simpa using h)]
      simp
  · have : i = a.castSucc := Fin.ext (by simp; omega)
    subst this
    simp [S.d_s_self]

theorem d_normalizeTo (n : ℕ) (x : X (n + 1)) : ∀ m ≤ n + 1, ∀ i : Fin (n + 2), (i : ℕ) < m →
    S.d n i (normalizeTo S n m x) = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
    rw [normalizeTo, dif_pos (by omega), LinearMap.comp_apply]
    exact d_step S n ⟨m, by omega⟩ _ (d_normalizeTo n x m (by omega)) i hi

theorem mem_support_replace (n : ℕ) (a : Fin (n + 1)) (t : O) (z : Chains O X (n + 1))
    {w : Fin (n + 2) → O} (hw : replace S n a t z w ≠ 0) :
    ∃ v, z v ≠ 0 ∧ w = Function.update v a.castSucc t := by
  by_contra hc
  push Not at hc
  refine hw ?_
  conv_lhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, replace_single, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun v hv => Finsupp.single_eq_of_ne
    fun e => hc v (Finsupp.mem_support_iff.1 hv) e

theorem d_replace (n : ℕ) (a : Fin (n + 1)) (t : O) (z : Chains O X (n + 1))
    (hz : ∀ v, ∀ i : Fin (n + 2), (i : ℕ) < a → S.d n i (z v) = 0) (w : Fin (n + 2) → O)
    (i : Fin (n + 2)) (hi : (i : ℕ) < a + 1) : S.d n i (replace S n a t z w) = 0 := by
  classical
  conv_lhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, replace_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs
  · exact d_step S n a (z v) (hz v) i hi
  · simp

theorem mem_support_move (n : ℕ) (a : Fin (n + 1)) (t : O) (z : Chains O X n)
    {w : Fin (n + 2) → O} (hw : move S n a t z w ≠ 0) :
    ∃ v, z v ≠ 0 ∧ w = a.castSucc.insertNth t v := by
  by_contra hc
  push Not at hc
  refine hw ?_
  conv_lhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum, move_single, Finsupp.finsetSum_apply,
    Finsupp.smul_single]
  exact Finset.sum_eq_zero fun v hv => Finsupp.single_eq_of_ne
    fun e => hc v (Finsupp.mem_support_iff.1 hv) e

variable {A : ∀ j, Set (Fin (j + 1) → O)} {M : Set O} {t : ℕ → O}

/-- A cycle of tuples with all vertices in `M` is homologous, through admissible tuples, to the
tuple `t 0, t 1, ...` with the normalised image as coefficient. -/
theorem exists_sub_single (n : ℕ)
    (hface : ∀ (v : Fin (n + 3) → O) i, v ∈ A (n + 2) → v ∘ Fin.succAbove i ∈ A (n + 1))
    (hins : ∀ (a : Fin (n + 2)) (v : Fin (n + 2) → O), v ∈ A (n + 1) →
      (∀ i, i < a → v i = t i) → (∀ i, a ≤ i → v i ∈ M) →
      a.castSucc.insertNth (t a) v ∈ A (n + 2))
    (z : Chains O X (n + 1)) (hz : bd S n z = 0)
    (hzA : ∀ v, z v ≠ 0 → v ∈ A (n + 1) ∧ ∀ i, v i ∈ M) :
    ∃ u : Chains O X (n + 2), (∀ w, u w ≠ 0 → w ∈ A (n + 2)) ∧
      z - single (fun i : Fin (n + 2) => t i)
        (normalizeTo S n (n + 1) (augment (k := k) (n + 1) z)) = bd S (n + 1) u := by
  classical
  suffices H : ∀ m ≤ n + 1, ∃ (u : Chains O X (n + 2)) (z' : Chains O X (n + 1)),
      (∀ w, u w ≠ 0 → w ∈ A (n + 2)) ∧ z - z' = bd S (n + 1) u ∧ bd S n z' = 0 ∧
      augment (k := k) (n + 1) z' = normalizeTo S n m (augment (k := k) (n + 1) z) ∧
      (∀ v, z' v ≠ 0 → v ∈ A (n + 1) ∧ (∀ i : Fin (n + 2), (i : ℕ) < m → v i = t i) ∧
        ∀ i : Fin (n + 2), m ≤ (i : ℕ) → v i ∈ M) ∧
      ∀ v, ∀ i : Fin (n + 2), (i : ℕ) < m → S.d n i (z' v) = 0 by
    obtain ⟨u, z', hu, he, -, haug, hsupp, hd⟩ := H (n + 1) le_rfl
    set T : Fin (n + 2) → O := fun i => t i with hT
    set q : O := t (n + 1) with hq
    have key : bd S (n + 1) (move S (n + 1) (Fin.last (n + 1)) q z') =
        z' - single T (augment (k := k) (n + 1) z') := by
      conv_lhs => rw [← z'.sum_single]
      conv_rhs => rw [← z'.sum_single]
      simp only [Finsupp.sum, map_sum, augment_single, Finsupp.single_finsetSum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [bd_move_last S (n + 1) q v]
      · congr 2
        funext i
        refine Fin.lastCases (by simp [T, q]) (fun i => ?_) i
        rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
        exact (hsupp v (Finsupp.mem_support_iff.1 hv)).2.1 _ (by simp)
      · intro i hi
        obtain ⟨l, hl, rfl⟩ : ∃ l : Fin (n + 2), (l : ℕ) ≤ n ∧ l.castSucc = i :=
          ⟨⟨i, by omega⟩, Nat.lt_succ_iff.1 hi, rfl⟩
        rw [← Fin.succ_last n, S.d_s_of_le n l (Fin.last n) (by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega),
          hd v l (by omega), map_zero]
    refine ⟨u + move S (n + 1) (Fin.last (n + 1)) q z', fun w hw => ?_, ?_⟩
    · by_cases h : u w = 0
      · obtain ⟨v, hv, rfl⟩ := mem_support_move S _ _ _ _ (by simpa [h] using hw)
        obtain ⟨h1, h2, h3⟩ := hsupp v hv
        refine hins (Fin.last (n + 1)) v h1 (fun i hi => h2 i ?_) (fun i hi => h3 i ?_)
        · simpa [Fin.lt_def] using hi
        · simpa [Fin.le_def] using hi
      · exact hu w h
    · rw [map_add, key, ← he, haug]
      abel
  intro m hm
  induction m with
  | zero =>
    exact ⟨0, z, fun w hw => absurd rfl hw, by simp, hz, by simp [normalizeTo],
      fun v hv => ⟨(hzA v hv).1, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i _ => (hzA v hv).2 i⟩, fun v i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨u, z', hu, he, hz', haug, hsupp, hd⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨m, by omega⟩
    have key : bd S (n + 1) (move S (n + 1) a.castSucc (t m) z') =
        z' - replace S n a (t m) z' := by
      rw [← add_zero (bd S (n + 1) _), ← map_zero (move S n a (t m)), ← hz']
      conv_lhs => rw [← z'.sum_single]
      conv_rhs => rw [← z'.sum_single]
      simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => bd_move_add S n a (t m) v (z' v)
        fun i hi => hd v i (by simpa [Fin.lt_def, a] using hi)
    have hmem : ∀ v, z' v ≠ 0 → a.castSucc.castSucc.insertNth (t m) v ∈ A (n + 2) := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hsupp v hv
      exact hins a.castSucc v h1 (fun i hi => h2 i (by simpa [Fin.lt_def, a] using hi))
        fun i hi => h3 i (by simpa [Fin.le_def, a] using hi)
    refine ⟨u + move S (n + 1) a.castSucc (t m) z', replace S n a (t m) z', fun w hw => ?_,
      by rw [map_add, key, ← he]; abel, ?_, ?_, fun w hw => ?_, fun w i hi => ?_⟩
    · by_cases h : u w = 0
      · obtain ⟨v, hv, rfl⟩ := mem_support_move S _ _ _ _ (by simpa [h] using hw)
        exact hmem v hv
      · exact hu w h
    · have := congrArg (bd S n) key
      rwa [bd_bd, map_sub, hz', zero_sub, eq_comm, neg_eq_zero] at this
    · rw [augment_replace, haug, normalizeTo, dif_pos (by omega), LinearMap.comp_apply]
    · obtain ⟨v, hv, rfl⟩ := mem_support_replace S _ _ _ _ hw
      obtain ⟨-, h2, h3⟩ := hsupp v hv
      refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [← insertNth_comp_succAbove_succ]
        exact hface _ _ (hmem v hv)
      · rcases Nat.lt_or_ge (i : ℕ) m with h | h
        · rw [Function.update_of_ne (by simp [Fin.ext_iff, a]; omega)]
          exact h2 i h
        · obtain rfl : i = a.castSucc := Fin.ext (by simp [a]; omega)
          simp [a]
      · rw [Function.update_of_ne (by simp [Fin.ext_iff, a]; omega)]
        exact h3 i (by omega)
    · exact d_replace S n a (t m) z' (fun v i hi => hd v i hi) w i hi

/-- In positive degree a cycle of `X` is homologous to its normalisation, all of whose faces
vanish. -/
theorem exists_faceSum_eq_sub_normalizeTo (n : ℕ) (x : X (n + 1)) (hx : faceSum S n x = 0) :
    (∃ y, faceSum S (n + 1) y = x - normalizeTo S n (n + 1) x) ∧
      ∀ i, S.d n i (normalizeTo S n (n + 1) x) = 0 := by
  let v : Fin (n + 2) → PUnit.{1} := fun _ => .unit
  have hz : bd S n (single v x) = 0 := by
    have : bd S n (single v x) = single (fun _ => PUnit.unit) (faceSum S n x) := by
      rw [bd_single, faceSum, LinearMap.sum_apply, Finsupp.single_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_single]; rfl
    rw [this, hx, Finsupp.single_zero]
  obtain ⟨u, -, hu⟩ := exists_sub_single S (A := fun _ => Set.univ) (M := Set.univ)
    (t := fun _ => PUnit.unit) n (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (single v x) hz
    (fun _ _ => ⟨trivial, fun _ => trivial⟩)
  have he := congrArg (augment (k := k) (n + 1)) hu
  rw [map_sub, augment_single, augment_single, augment_bd] at he
  refine ⟨⟨_, he.symm⟩, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · have h2 : faceSum S n (faceSum S (n + 1) (augment (k := k) (n + 2) u)) = 0 := by
      rw [← augment_bd, ← augment_bd, bd_bd, map_zero]
    rw [← he, map_sub, hx, zero_sub, neg_eq_zero, faceSum, LinearMap.sum_apply,
      Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_, zero_add] at h2
    · rw [LinearMap.smul_apply, Fin.val_last, IsUnit.smul_eq_zero] at h2
      · exact h2
      · exact (isUnit_one.neg).pow _
    · rw [LinearMap.smul_apply,
        d_normalizeTo S n x (n + 1) le_rfl j.castSucc (by simp), smul_zero]
  · exact d_normalizeTo S n x (n + 1) le_rfl j.castSucc (by simp)

section LinearOrder

variable [LinearOrder O]

/-- Chains supported on strictly decreasing tuples. -/
def IsStrict (n : ℕ) (z : Chains O X n) : Prop := ∀ v, z v ≠ 0 → StrictAnti v

theorem isStrict_single {n : ℕ} {v : Fin (n + 1) → O} (hv : StrictAnti v) (x : X n) :
    IsStrict n (single v x) := fun w hw => by
  by_contra h
  exact hw (Finsupp.single_eq_of_ne fun e => h (e ▸ hv))

theorem IsStrict.add {n : ℕ} {z z' : Chains O X n} (h : IsStrict n z) (h' : IsStrict n z') :
    IsStrict n (z + z') := fun v hv => by
  by_cases e : z v = 0
  · exact h' v (by simpa [e] using hv)
  · exact h v e

theorem IsStrict.sub {n : ℕ} {z z' : Chains O X n} (h : IsStrict n z) (h' : IsStrict n z') :
    IsStrict n (z - z') := fun v hv => by
  by_cases e : z v = 0
  · exact h' v (by simpa [e] using hv)
  · exact h v e

theorem strictAnti_insertNth {n : ℕ} {M : Set O} {t : ℕ → O}
    (ht : ∀ i j, i < j → j ≤ n → t j < t i) (hM : ∀ i ≤ n, ∀ m ∈ M, m < t i) (a : Fin (n + 1))
    (v : Fin (n + 1) → O) (hv : StrictAnti v) (hpre : ∀ i, i < a → v i = t i)
    (hpost : ∀ i, a ≤ i → v i ∈ M) : StrictAnti (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) := by
  intro p q hpq
  refine a.castSucc.succAboveCases (α := fun p => p < q →
    (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) q <
      (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) p) ?_ ?_ p hpq
  · refine a.castSucc.succAboveCases (α := fun q => a.castSucc < q →
      (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) q <
        (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) a.castSucc) (fun h => absurd h (lt_irrefl _))
      (fun j hj => ?_) q
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff] at hj
    exact hM a (Nat.lt_succ_iff.1 a.isLt) _ (hpost j hj)
  · intro i
    refine a.castSucc.succAboveCases (α := fun q => a.castSucc.succAbove i < q →
      (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) q <
        (a.castSucc.insertNth (t a) v : Fin (n + 2) → O) (a.castSucc.succAbove i)) ?_ ?_ q
    · intro hi
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [Fin.succAbove_lt_iff_castSucc_lt, Fin.castSucc_lt_castSucc_iff] at hi
      rw [hpre i hi]
      exact ht i a hi (Nat.lt_succ_iff.1 a.isLt)
    · intro j hij
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      exact hv ((Fin.strictMono_succAbove _).lt_iff_lt.1 hij)

/-- A strict cycle with vertices in `M` is homologous through strict chains to its normalised
image on points above `M`. -/
theorem exists_sub_single_of_strict (n : ℕ) (z : Chains O X (n + 1)) (hz : bd S n z = 0)
    (hzs : IsStrict (n + 1) z) (M : Set O) (hzM : ∀ v, z v ≠ 0 → ∀ i, v i ∈ M) (t : ℕ → O)
    (ht : ∀ i j, i < j → j ≤ n + 1 → t j < t i) (hM : ∀ i ≤ n + 1, ∀ m ∈ M, m < t i) :
    ∃ u : Chains O X (n + 2), IsStrict (n + 2) u ∧ z - single (fun i : Fin (n + 2) => t i)
      (normalizeTo S n (n + 1) (augment (k := k) (n + 1) z)) = bd S (n + 1) u :=
  exists_sub_single S (A := fun _ => {v | StrictAnti v}) n
    (fun _ i hv => hv.comp_strictMono (Fin.strictMono_succAbove i))
    (fun a v hv hpre hpost => strictAnti_insertNth ht hM a v hv hpre hpost) z hz
    (fun v hv => ⟨hzs v hv, hzM v hv⟩)

variable [Nonempty O] [NoMaxOrder O]

/-- Arbitrarily long decreasing sequences lie above every finite set. -/
theorem exists_antitone_above (M : Finset O) (N : ℕ) :
    ∃ t : ℕ → O, (∀ i j, i < j → j ≤ N → t j < t i) ∧ ∀ i ≤ N, ∀ m ∈ M, m < t i := by
  obtain ⟨b, hb⟩ := M.finite_toSet.bddAbove
  obtain ⟨c, hc⟩ := exists_gt b
  obtain ⟨f, hf, hf0⟩ := Nat.exists_strictMono' c
  refine ⟨fun i => f (N - i), fun i j hij hj => hf (by omega), fun i _ m hm => ?_⟩
  exact (hb hm).trans_lt (hc.trans_le (hf0 ▸ hf.monotone (Nat.zero_le _)))

/-- Surjectivity in homology of the map forgetting the points, in positive degree. -/
theorem exists_cycle_augment_sub (n : ℕ) (x : X (n + 1)) (hx : faceSum S n x = 0) :
    ∃ z : Chains O X (n + 1), IsStrict (n + 1) z ∧ bd S n z = 0 ∧
      ∃ y, faceSum S (n + 1) y = x - augment (k := k) (n + 1) z := by
  obtain ⟨hy, hd⟩ := exists_faceSum_eq_sub_normalizeTo S n x hx
  obtain ⟨t, ht, -⟩ := exists_antitone_above (∅ : Finset O) (n + 1)
  refine ⟨single (fun i : Fin (n + 2) => t i) (normalizeTo S n (n + 1) x),
    isStrict_single (fun i j hij => ht i j hij (Nat.lt_succ_iff.1 j.isLt)) _, by simp [hd], ?_⟩
  simpa using hy

/-- Injectivity in homology of the map forgetting the points, in positive degree. -/
theorem exists_boundary_of_augment (n : ℕ) (z : Chains O X (n + 1)) (hzs : IsStrict (n + 1) z)
    (hz : bd S n z = 0) (y : X (n + 2))
    (hy : augment (k := k) (n + 1) z = faceSum S (n + 1) y) :
    ∃ u : Chains O X (n + 2), IsStrict (n + 2) u ∧ bd S (n + 1) u = z := by
  classical
  let M := z.support.biUnion fun v => Finset.univ.image v
  obtain ⟨t', ht', -⟩ := exists_antitone_above M (n + 2)
  let T : Fin (n + 3) → O := fun i => t' i
  have hT : StrictAnti T := fun i j hij => ht' i j hij (Nat.lt_succ_iff.1 j.isLt)
  let M' := M ∪ Finset.univ.image T
  obtain ⟨t, ht, hM⟩ := exists_antitone_above M' (n + 1)
  have hzM : ∀ v, z v ≠ 0 → ∀ i, v i ∈ (M' : Set O) := fun v hv i => by
    simp only [M', M, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl ⟨v, Finsupp.mem_support_iff.2 hv, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  obtain ⟨u, hu, he⟩ := exists_sub_single_of_strict S n z hz hzs M' hzM t ht hM
  set w := bd S (n + 1) (single T y) with hw
  have hwT : ∀ v, w v ≠ 0 → ∃ i : Fin (n + 3), v = T ∘ i.succAbove := by
    intro v hv
    by_contra h
    push Not at h
    refine hv ?_
    simp only [hw, bd_single, Finsupp.finsetSum_apply, Finsupp.smul_single]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (h i)
  obtain ⟨u', hu', he'⟩ := exists_sub_single_of_strict S n w (bd_bd S n _)
    (fun v hv => by
      obtain ⟨i, rfl⟩ := hwT v hv
      exact hT.comp_strictMono (Fin.strictMono_succAbove i))
    M' (fun v hv i => by
      obtain ⟨l, rfl⟩ := hwT v hv
      simp only [M', Finset.mem_coe, Finset.mem_union]
      exact Or.inr (Finset.mem_image_of_mem T (Finset.mem_univ _))) t ht hM
  refine ⟨u - u' + single T y, (hu.sub hu').add (isStrict_single hT y), ?_⟩
  rw [hy] at he
  rw [hw, augment_bd, augment_single, ← hw] at he'
  rw [map_add, map_sub, ← he, ← he', ← hw]
  abel

omit [NoMaxOrder O] in
/-- In degree zero the map forgetting the points is surjective on strict chains. -/
theorem exists_augment_eq (x : X 0) : ∃ z : Chains O X 0, IsStrict 0 z ∧
    augment (k := k) 0 z = x :=
  ⟨single (fun _ => Classical.arbitrary O) x,
    isStrict_single (fun i j hij => absurd hij (by simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]))
      x, augment_single _ _ _⟩

/-- Injectivity in homology of the map forgetting the points, in degree zero. -/
theorem exists_boundary_of_augment_zero (z : Chains O X 0) (y : X 1)
    (hy : augment (k := k) 0 z = faceSum S 0 y) :
    ∃ u : Chains O X 1, IsStrict 1 u ∧ bd S 0 u = z := by
  classical
  let M := z.support.biUnion fun v => Finset.univ.image v
  obtain ⟨t', ht', -⟩ := exists_antitone_above M 1
  let T : Fin 2 → O := fun i => t' i
  have hT : StrictAnti T := fun i j hij => ht' i j hij (Nat.lt_succ_iff.1 j.isLt)
  obtain ⟨t, -, hM⟩ := exists_antitone_above (M ∪ Finset.univ.image T) 0
  let q := t 0
  let w := z - bd S 0 (single T y)
  have hw : ∀ v, w v ≠ 0 → v 0 < q := by
    intro v hv
    refine hM 0 le_rfl _ (Finset.mem_union.2 ?_)
    by_cases h : z v = 0
    · right
      by_contra hc
      refine hv ?_
      simp only [w, Finsupp.sub_apply, h, zero_sub, neg_eq_zero, bd_single,
        Finsupp.finsetSum_apply, Finsupp.smul_single]
      exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => hc (by
        rw [e]; exact Finset.mem_image_of_mem T (Finset.mem_univ _))
    · exact Or.inl (Finset.mem_biUnion.2
        ⟨v, Finsupp.mem_support_iff.2 h, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩)
  refine ⟨single T y + move S 0 (Fin.last 0) q w,
    (isStrict_single hT y).add fun v hv => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_support_move S _ _ _ _ hv
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      have h : (i : ℕ) < j := hij
      exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    simpa using hw p hp
  · have key : bd S 0 (move S 0 (Fin.last 0) q w) =
        w - single (fun _ => q) (augment (k := k) 0 w) := by
      conv_lhs => rw [← w.sum_single]
      conv_rhs => rw [← w.sum_single]
      simp only [Finsupp.sum, map_sum, augment_single, Finsupp.single_finsetSum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [bd_move_last S 0 q v _ fun i hi => absurd hi (Nat.not_lt_zero _)]
      congr 2
      funext i
      simp [Fin.fin_one_eq_zero i]
    have hw0 : augment (k := k) 0 w = 0 := by simp [w, hy, faceSum]
    rw [map_add, key, hw0, Finsupp.single_zero, sub_zero, add_sub_cancel]

end LinearOrder

end Blob.StrictChains
