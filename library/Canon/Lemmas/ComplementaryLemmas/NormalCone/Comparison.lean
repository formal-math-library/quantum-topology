/-
Linear maps respect filtrations whose graded pieces have separated eigenvalues.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Comparison of good filtrations

Let `M` and `N` be modules over a ring `D` with decreasing filtrations `U` and `W`, compatible with
subsets `V i` of `D`.  If `U` is good, then a linear map `M → N` shifts the filtrations by a bounded
amount.  If moreover an element `θ` of `D` has eigenvalues in `j + Ω` on the pieces of degree `j`,
where no two elements of `Ω` differ by a nonzero integer, then the map respects the filtrations.

## Main results

* `ComplementaryLemmas.exists_map_mem_sub`: a linear map shifts the filtrations by a bounded amount.
* `ComplementaryLemmas.map_mem_of_map_mem_sub`: a linear map respects the filtrations.
-/

open Polynomial

namespace ComplementaryLemmas

variable {D M N : Type*} [Ring D] [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
  {U : ℤ → AddSubgroup M} {W : ℤ → AddSubgroup N} (f : M →ₗ[D] N)

/-- **A linear map shifts good filtrations by a bounded amount.** -/
theorem exists_map_mem_sub (V : ℤ → Set D) (hU : Antitone U) (hW : Antitone W)
    (hWN : ∀ n, ∃ j, n ∈ W j)
    (hVW : ∀ i j, ∀ P ∈ V i, ∀ n ∈ W j, P • n ∈ W (i + j))
    (hfg : ∀ j, ∃ s : Finset M,
      U j = AddSubgroup.closure {x | ∃ P ∈ V 0, ∃ m ∈ s, P • m = x})
    (hsucc : ∃ j₀ : ℤ, ∀ j ≥ j₀,
      U (j + 1) = AddSubgroup.closure {x | ∃ P ∈ V 1, ∃ m ∈ U j, P • m = x})
    (hpred : ∃ j₀ : ℤ, ∀ j ≤ j₀,
      U (j - 1) = AddSubgroup.closure {x | ∃ P ∈ V (-1), ∃ m ∈ U j, P • m = x}) :
    ∃ c : ℕ, ∀ j, ∀ m ∈ U j, f m ∈ W (j - c) := by
  obtain ⟨b, hsucc⟩ := hsucc
  obtain ⟨a, hpred⟩ := hpred
  obtain ⟨e, he⟩ : ∃ e, ∀ m ∈ U (min a b), f m ∈ W e := by
    obtain ⟨s, hs⟩ := hfg (min a b)
    obtain ⟨e, he⟩ : ∃ e, ∀ m ∈ s, f m ∈ W e := by
      choose g hg using hWN
      obtain ⟨e, he⟩ := (s.image fun m => g (f m)).bddBelow
      exact ⟨e, fun m hm =>
        hW (he (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun m => g (f m)) hm))) (hg _)⟩
    refine ⟨e, fun m hm => ?_⟩
    rw [hs] at hm
    refine (AddSubgroup.closure_le ((W e).comap f.toAddMonoidHom)).2 ?_ hm
    rintro _ ⟨P, hP, m, hm, rfl⟩
    have := hVW 0 e P hP _ (he m hm)
    rwa [zero_add, ← map_smul] at this
  have step {i j : ℤ} {c : ℕ} {m : M} (h : ∀ m ∈ U j, f m ∈ W (j - c))
      (hm : m ∈ AddSubgroup.closure {x | ∃ P ∈ V i, ∃ m ∈ U j, P • m = x}) :
      f m ∈ W (i + j - c) := by
    refine (AddSubgroup.closure_le ((W (i + j - c)).comap f.toAddMonoidHom)).2 ?_ hm
    rintro _ ⟨P, hP, m, hm, rfl⟩
    have := hVW i _ P hP _ (h m hm)
    rwa [← add_sub_assoc, ← map_smul] at this
  refine ⟨(max a b - e).toNat, fun j => ?_⟩
  have mid (j : ℤ) (h1 : min a b ≤ j) (h2 : j ≤ max a b) :
      ∀ m ∈ U j, f m ∈ W (j - (max a b - e).toNat) :=
    fun m hm => hW (by omega) (he m (hU h1 hm))
  rcases le_total j (max a b) with h2 | h2
  · rcases le_total (min a b) j with h1 | h1
    · exact mid j h1 h2
    · induction j, h1 using Int.leInductionDown with
      | base => exact mid _ le_rfl (by omega)
      | pred j hj ih =>
        intro m hm
        rw [hpred j (by omega)] at hm
        rw [show j - 1 = -1 + j by omega]
        exact step (ih (by omega)) hm
  · induction j, h2 using Int.leInduction with
    | base => exact mid _ (by omega) le_rfl
    | succ j hj ih =>
      intro m hm
      rw [hsucc j (by omega)] at hm
      rw [show j + 1 = 1 + j by omega]
      exact step ih hm

/-- **A linear map respects filtrations with separated eigenvalues.** -/
theorem map_mem_of_map_mem_sub {k : Type*} [Field k] [CharZero k] [Algebra k D] {θ : D} {Ω : Set k}
    (hΩ : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ n : ℤ, a - b = n → a = b)
    (hθ : ∀ j, ∀ n ∈ W j, θ • n ∈ W j) (hk : ∀ (r : k) (j), ∀ n ∈ W j, algebraMap k D r • n ∈ W j)
    (hbU : ∀ j : ℤ, ∃ l : List k, (∀ a ∈ l, a ∈ Ω) ∧
      ∀ m ∈ U j, (l.map fun a => θ - algebraMap k D ((j : k) + a)).prod • m ∈ U (j + 1))
    (hbW : ∀ j : ℤ, ∃ l : List k, (∀ a ∈ l, a ∈ Ω) ∧
      ∀ m ∈ W j, (l.map fun a => θ - algebraMap k D ((j : k) + a)).prod • m ∈ W (j + 1))
    (c : ℕ) (hc : ∀ j, ∀ m ∈ U j, f m ∈ W (j - c)) : ∀ j, ∀ m ∈ U j, f m ∈ W j := by
  have hpoly (p : k[X]) (j : ℤ) (n : N) (hn : n ∈ W j) : aeval θ p • n ∈ W j := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_smul]; exact add_mem hp hq
    | monomial i r =>
      rw [aeval_monomial, mul_smul]
      refine hk r j _ ?_
      induction i with
      | zero => rwa [pow_zero, one_smul]
      | succ i ih => rw [pow_succ', mul_smul]; exact hθ j _ ih
  have hprod (l : List k) (j : ℤ) : (l.map fun a => θ - algebraMap k D ((j : k) + a)).prod =
      aeval θ (l.map fun a => X - C ((j : k) + a)).prod := by
    rw [map_list_prod, List.map_map]
    congr 2
    funext a
    simp
  induction c with
  | zero => simpa using hc
  | succ c ih =>
    refine ih fun j m hm => ?_
    obtain ⟨l, hl, hlU⟩ := hbU j
    obtain ⟨l', hl', hlW⟩ := hbW (j - (c + 1 : ℕ))
    have hcop : IsCoprime (l.map fun a => X - C ((j : k) + a)).prod
        (l'.map fun a => X - C (((j - (c + 1 : ℕ) : ℤ) : k) + a)).prod := by
      refine List.prod_induction (fun p => IsCoprime p _) (fun _ _ => IsCoprime.mul_left)
        isCoprime_one_left fun p hp => ?_
      refine List.prod_induction (fun q => IsCoprime p q) (fun _ _ => IsCoprime.mul_right)
        isCoprime_one_right fun q hq => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      refine isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit fun h => ?_)
      push_cast at h
      have hab := hΩ b (hl' b hb) a (hl a ha) (c + 1 : ℕ) (by push_cast; linear_combination -h)
      rw [hab] at h
      have : ((c + 1 : ℕ) : k) = 0 := by push_cast; linear_combination h
      exact Nat.cast_ne_zero.2 c.succ_ne_zero this
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := hc (j + 1) _ (hlU m hm)
    have h2 := hlW _ (hc j m hm)
    rw [hprod, map_smul, show j + 1 - ((c + 1 : ℕ) : ℤ) = j - c by push_cast; ring] at h1
    rw [hprod, show j - ((c + 1 : ℕ) : ℤ) + 1 = j - c by push_cast; ring] at h2
    have h := add_mem (hpoly u _ _ h1) (hpoly v _ _ h2)
    rwa [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ← add_smul, ← map_add, huv, map_one,
      one_smul] at h

end ComplementaryLemmas
