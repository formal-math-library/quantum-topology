/-
Sums over the orders in which the variables of exchanged currents are removed.
-/
import Canon.Lemmas.Cluster.ResidueRank.Symmetrisation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Exchange sums

Removing the variables of a word of exchanged currents in the order of a permutation `σ` gives the
product of the exchange factors `g a b` over the pairs `a < b` with `a` removed first. When
`h a b * g a b = -h b a`, this times `∏ h a b` is a signed product of the `h`, so the sum over all
orders is an alternation.

## Main results

* `Cluster.ResidueRank.prod_mul_exchangeFactor`: one order of removal.
* `Cluster.ResidueRank.sum_exchangeFactor_succ`: the recursion on the variable removed first.
* `Cluster.ResidueRank.prod_mul_sum_exchange`: the sum over the orders in the blocks.
-/

noncomputable section

open Finset

namespace Cluster.ResidueRank

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The product of `g (σ i) (σ j)` over the pairs `i < j` with `σ i < σ j`. -/
def exchangeFactor (g : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) : A :=
  ∏ i, ∏ j ∈ Finset.Ioi i, if σ i < σ j then g (σ i) (σ j) else 1

/-- A product over pairs of a symmetric function does not change under a permutation. -/
theorem prod_Ioi_comp_of_symmetric (σ : Equiv.Perm (Fin n)) {f : Fin n → Fin n → A}
    (hf : ∀ i j, f i j = f j i) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f (σ i) (σ j) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  set s : Fin n → Fin n → A :=
    fun i j => if i < j then f i j else if j < i then -f i j else 0
  have hs : ∀ i j, s i j = -s j i := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [s, h, h.not_gt, hf i j]
    · simp [s]
    · simp [s, h, h.not_gt, hf i j]
  have h := σ.prod_Ioi_comp_eq_sign_mul_prod hs
  have h1 : ∏ i, ∏ j ∈ Finset.Ioi i, s i j = ∏ i, ∏ j ∈ Finset.Ioi i, f i j :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => if_pos (mem_Ioi.1 hj)
  have h2 : ∏ i, ∏ j ∈ Finset.Ioi i, s (σ i) (σ j) =
      ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, ∏ j ∈ Finset.Ioi i, f (σ i) (σ j) := by
    rw [σ.sign_eq_prod_prod_Ioi]
    simp only [Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (σ.injective.ne (mem_Ioi.1 hj).ne) with h | h
    · simp [s, h]
    · simp [s, h, h.not_gt]
  rw [h1, h2] at h
  exact ((Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom A)).mul_left_cancel h

/-- **One order of removal**: the exchange factors times `∏ h` are a signed product of the
`h`. -/
theorem prod_mul_exchangeFactor (h g : Fin n → Fin n → A)
    (hg : ∀ a b, a < b → h a b * g a b = -h b a) (σ : Equiv.Perm (Fin n)) :
    (∏ a, ∏ b ∈ Finset.Ioi a, h a b) * exchangeFactor g σ =
      (∏ a : Fin n, ∏ _b ∈ Finset.Ioi a, (-1 : A)) * ((Equiv.Perm.sign σ : ℤ) : A) *
        ∏ i, ∏ j ∈ Finset.Ioi i, h (σ j) (σ i) := by
  set f : Fin n → Fin n → A := fun a b => h (min a b) (max a b)
  have h1 : ∏ a, ∏ b ∈ Finset.Ioi a, h a b = ∏ i, ∏ j ∈ Finset.Ioi i, f (σ i) (σ j) := by
    rw [prod_Ioi_comp_of_symmetric σ fun i j => by simp [f, min_comm, max_comm]]
    refine prod_congr rfl fun a _ => prod_congr rfl fun b hb => ?_
    simp [f, min_eq_left (mem_Ioi.1 hb).le, max_eq_right (mem_Ioi.1 hb).le]
  rw [h1, σ.sign_eq_prod_prod_Ioi, exchangeFactor]
  simp only [Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (σ.injective.ne (mem_Ioi.1 hj).ne) with h2 | h2
  · simp [f, h2, h2.le, hg _ _ h2]
  · simp [f, h2.le, h2.not_gt]

/-- The permutation that sends `0` to `a` and follows `τ` on the other variables. -/
def removeFirst (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  p.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.2)

/-- The first value of `removeFirst`. -/
theorem removeFirst_zero (p : Fin (n + 1) × Equiv.Perm (Fin n)) : removeFirst p 0 = p.1 := by
  simp [removeFirst, Fin.cycleRange_symm_zero]

/-- The other values of `removeFirst`. -/
theorem removeFirst_succ (p : Fin (n + 1) × Equiv.Perm (Fin n)) (i : Fin n) :
    removeFirst p i.succ = p.1.succAbove (p.2 i) := by
  simp [removeFirst, Fin.cycleRange_symm_succ]

/-- Every order is given by the first variable and the order of the others. -/
theorem removeFirst_bijective : Function.Bijective (removeFirst (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p p' h => ?_, ?_⟩
  · obtain ⟨a, τ⟩ := p
    obtain ⟨a', τ'⟩ := p'
    obtain rfl : a = a' := by
      simpa [removeFirst_zero] using DFunLike.congr_fun h 0
    obtain rfl : τ = τ' := Equiv.ext fun i => Fin.succAbove_right_injective (p := a) <| by
      simpa [removeFirst_succ] using DFunLike.congr_fun h i.succ
    rfl
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The exchange factors split at the first variable. -/
theorem exchangeFactor_removeFirst (g : Fin (n + 1) → Fin (n + 1) → A) (a : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    exchangeFactor g (removeFirst (a, τ)) =
      (∏ b ∈ Finset.Ioi a, g a b) *
        exchangeFactor (fun i j => g (a.succAbove i) (a.succAbove j)) τ := by
  rw [exchangeFactor, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  congr 1
  · simp only [removeFirst_zero, removeFirst_succ]
    rw [Equiv.prod_comp τ fun x => if a < a.succAbove x then g a (a.succAbove x) else 1,
      show Finset.Ioi a = Finset.univ.filter (a < ·) by ext; simp, Finset.prod_filter,
      Fin.prod_univ_succAbove _ a, if_neg (lt_irrefl a), one_mul]
  · refine prod_congr rfl fun i _ => ?_
    rw [Fin.prod_Ioi_succ]
    refine prod_congr rfl fun j _ => ?_
    simp only [removeFirst_succ, (Fin.strictMono_succAbove a).lt_iff_lt]

/-- **The recursion**: a sum over the orders is a sum over the variable removed first. -/
theorem sum_exchangeFactor_succ {M : Type*} [AddCommMonoid M] (g : Fin (n + 1) → Fin (n + 1) → A)
    (P : Equiv.Perm (Fin (n + 1)) → A → M) :
    ∑ σ, P σ (exchangeFactor g σ) = ∑ a, ∑ τ, P (removeFirst (a, τ))
      ((∏ b ∈ Finset.Ioi a, g a b) *
        exchangeFactor (fun i j => g (a.succAbove i) (a.succAbove j)) τ) := by
  rw [← Fintype.sum_bijective removeFirst removeFirst_bijective _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  simp only [exchangeFactor_removeFirst]

section Blocks

open MvPolynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {β : ι → ℕ}

/-- **The sum over the orders in the blocks**: times `∏ h` it is an alternation. -/
theorem prod_mul_sum_exchange (h g : ∀ k, Fin (β k) → Fin (β k) → MvPolynomial (Var β) K)
    (hh : ∀ (e : ∀ k, Equiv.Perm (Fin (β k))) k a b,
      rename (Equiv.sigmaCongrRight e) (h k a b) = h k (e k a) (e k b))
    (hg : ∀ k a b, a < b → h k a b * g k a b = -h k b a) (F : MvPolynomial (Var β) K) :
    (∏ k, ∏ a, ∏ b ∈ Finset.Ioi a, h k a b) * ∑ e : ∀ k, Equiv.Perm (Fin (β k)),
        rename (Equiv.sigmaCongrRight e) F * ∏ k, exchangeFactor (g k) (e k) =
      (∏ k, ∏ a : Fin (β k), ∏ _b ∈ Finset.Ioi a, (-1 : MvPolynomial (Var β) K)) *
        alternation K β ((∏ k, ∏ i, ∏ j ∈ Finset.Ioi i, h k j i) * F) := by
  rw [alternation_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [map_mul, map_prod, smul_eq_C_mul, mul_left_comm, ← prod_mul_distrib,
    prod_congr rfl fun k _ => prod_mul_exchangeFactor (h k) (g k) (hg k) (e k), prod_mul_distrib,
    prod_mul_distrib, blockSign, map_prod]
  simp only [map_prod, hh, map_intCast]
  ring

end Blocks

end Cluster.ResidueRank

end
