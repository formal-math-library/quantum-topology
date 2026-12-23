/-
Independence of multisymmetric power sums in a group algebra.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Independence of multisymmetric power sums

In the group algebra of `N` copies of a commutative monoid the products of at most `N` power sums
`p x = ∑ i, [x at i]` of non-zero elements `x` are linearly independent.

## Main results

* `AddMonoidAlgebra.linearIndependent_prod_powerSum`
-/

noncomputable section

open Finset

namespace AddMonoidAlgebra

variable {k G : Type*} [CommRing k] [AddCommMonoid G] {N : ℕ}

/-- The power sum of `x` in `N` copies of `G`. -/
def powerSum (k : Type*) [CommRing k] (N : ℕ) (x : G) : AddMonoidAlgebra k (Fin N → G) :=
  ∑ i, single (Pi.single i x) 1

/-- A product of power sums, expanded. -/
theorem prod_powerSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → G) :
    ∏ j, powerSum k N (x j) = ∑ f : ι → Fin N, single (∑ j, Pi.single (f j) (x j)) 1 := by
  simp only [powerSum, Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun f => ?_
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [one_def]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, single_mul_single, mul_one]

/-- If `e` has the values `y` at distinct places and `0` elsewhere, a placement of `x` that sums to
`e` uses every place, so needs as many entries, and with no more it is a bijection of them. -/
theorem exists_bijective_of_sum_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (g : κ ↪ Fin N) (x : ι → G) (y : κ → G) (hy : ∀ i, y i ≠ 0)
    (hc : Fintype.card ι ≤ Fintype.card κ) (f : ι → Fin N)
    (h : (∑ j, Pi.single (f j) (x j) : Fin N → G) = ∑ i, Pi.single (g i) (y i)) :
    ∃ σ : ι ≃ κ, ∀ j, x j = y (σ j) := by
  have hev : ∀ i, ∑ j, (Pi.single (f j) (x j) : Fin N → G) (g i) = y i := fun i => by
    rw [← Finset.sum_apply, h, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      exact Pi.single_eq_of_ne (fun he => hi' (g.injective he).symm) _
    · simp
  have hex : ∀ i, ∃ j, f j = g i := fun i => by
    by_contra hne
    push Not at hne
    exact hy i ((hev i).symm.trans (Finset.sum_eq_zero fun j _ =>
      Pi.single_eq_of_ne (hne j).symm _))
  choose τ hτ using hex
  have hinj : Function.Injective τ := fun a b hab => g.injective (by rw [← hτ a, ← hτ b, hab])
  have hb : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).2
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective τ hinj) hc⟩
  refine ⟨(Equiv.ofBijective τ hb).symm, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := hb.2 j
  rw [Equiv.ofBijective_symm_apply_apply, ← hev i, Finset.sum_eq_single (τ i)]
  · rw [hτ, Pi.single_eq_same]
  · intro j _ hj
    obtain ⟨i', rfl⟩ := hb.2 j
    rw [hτ]
    exact Pi.single_eq_of_ne (fun he => hj (congrArg τ (g.injective he).symm)) _
  · simp

variable [IsDomain k] [CharZero k]

/-- **Products of at most `N` power sums of non-zero elements are linearly independent.** -/
theorem linearIndependent_prod_powerSum :
    LinearIndependent k fun m : {m : Multiset G // Multiset.card m ≤ N ∧ 0 ∉ m} =>
      (m.1.map (powerSum k N)).prod := by
  classical
  rw [linearIndependent_iff']
  intro s a hsum m hm
  by_contra hne
  obtain ⟨m₀, hm₀, hmax⟩ := (s.filter fun m => a m ≠ 0).exists_max_image
    (fun m => Multiset.card m.1) ⟨m, mem_filter.2 ⟨hm, hne⟩⟩
  obtain ⟨hm₀s, ha₀⟩ := mem_filter.1 hm₀
  have hexp : ∀ m : {m : Multiset G // Multiset.card m ≤ N ∧ 0 ∉ m},
      (m.1.map (powerSum k N)).prod =
        ∑ f : m.1.ToType → Fin N, single (∑ j : m.1.ToType, Pi.single (f j) (j : G)) (1 : k) := by
    intro m
    rw [← prod_powerSum_eq, Finset.prod_eq_multiset_prod, ← Multiset.map_univ]
  obtain ⟨g⟩ : Nonempty (m₀.1.ToType ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using m₀.2.1)
  set e : Fin N → G := ∑ i : m₀.1.ToType, Pi.single (g i) (i : G)
  have hcoe : ∀ m : {m : Multiset G // Multiset.card m ≤ N ∧ 0 ∉ m},
      ((m.1.map (powerSum k N)).prod).coeff e =
        ((univ.filter fun f : m.1.ToType → Fin N =>
          ∑ j : m.1.ToType, Pi.single (f j) (j : G) = e).card : k) := by
    intro m
    rw [hexp, coeff_sum, Finsupp.finsetSum_apply, Finset.natCast_card_filter]
    simp [Finsupp.single_apply]
  have h0 := congrArg (fun z => AddMonoidAlgebra.coeff z e) hsum
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    hcoe, coeff_zero, Finsupp.zero_apply] at h0
  rw [Finset.sum_eq_single_of_mem m₀ hm₀s] at h0
  · rcases mul_eq_zero.1 h0 with h | h
    · exact ha₀ h
    · exact Finset.card_ne_zero.2 ⟨fun i => g i, by simp [e]⟩ (Nat.cast_eq_zero.1 h)
  · intro m hms hmm
    by_cases ham : a m = 0
    · simp [ham]
    refine mul_eq_zero_of_right _ ?_
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    obtain ⟨σ, hσ⟩ := exists_bijective_of_sum_single g (fun j : m.1.ToType => (j : G))
      (fun i : m₀.1.ToType => (i : G)) (fun i (h : (i : G) = 0) =>
        m₀.2.2 (h.subst (motive := fun z => z ∈ m₀.1) Multiset.coe_mem))
      (by simpa using hmax m (mem_filter.2 ⟨hms, ham⟩)) f hf
    refine hmm (Subtype.ext ?_)
    calc m.1 = univ.val.map fun j : m.1.ToType => (j : G) := (Multiset.map_univ_coe _).symm
      _ = univ.val.map fun j : m.1.ToType => ((σ j : m₀.1.ToType) : G) :=
        Multiset.map_congr rfl fun j _ => hσ j
      _ = (univ.val.map σ).map fun i : m₀.1.ToType => (i : G) :=
        (Multiset.map_map _ _ _).symm
      _ = m₀.1 := by rw [Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

end AddMonoidAlgebra
