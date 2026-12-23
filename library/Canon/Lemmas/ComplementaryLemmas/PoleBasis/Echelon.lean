/-
Reduced bases of spaces of polynomials.
-/
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Reduced bases of spaces of polynomials

A space of polynomials has one basis element of each degree that occurs in it, monic and without
the terms of the lower degrees that occur.

## Main results

* `ComplementaryLemmas.PoleBasis.exists_basis`: the reduced basis.
* `ComplementaryLemmas.PoleBasis.natDegree_mem`: its degrees are the degrees that occur.
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.PoleBasis

variable {k : Type*} [Field k] (W : Submodule k k[X])

/-- The degrees of the nonzero polynomials of a space. -/
def degrees : Set ℕ := {n | ∃ p ∈ W, p ≠ 0 ∧ p.natDegree = n}

variable {W}

/-- A polynomial of the space without terms of these degrees is zero. -/
theorem eq_zero_of_coeff_eq_zero {p : k[X]} (hp : p ∈ W) (h : ∀ m ∈ degrees W, p.coeff m = 0) :
    p = 0 := by
  by_contra h0
  exact leadingCoeff_ne_zero.2 h0 (h _ ⟨p, hp, h0, rfl⟩)

open Classical in
/-- In each degree there is a monic polynomial without terms of the lower degrees. -/
theorem exists_reduced {n : ℕ} (hn : n ∈ degrees W) : ∃ p ∈ W, p.Monic ∧ p.natDegree = n ∧
    ∀ m ∈ degrees W, m < n → p.coeff m = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose! f hfW hfm hfd hfc using ih
    obtain ⟨q, hq, hq0, rfl⟩ := hn
    obtain ⟨g, hgW, hgm, hgd⟩ : ∃ g ∈ W, g.Monic ∧ g.natDegree = q.natDegree := by
      refine ⟨q.leadingCoeff⁻¹ • q, W.smul_mem _ hq, ?_, ?_⟩
      · rw [smul_eq_C_mul, mul_comm]
        exact monic_mul_leadingCoeff_inv hq0
      · rw [smul_eq_C_mul, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hq0))]
    set s := (Finset.range q.natDegree).filter (· ∈ degrees W)
    have hs : ∀ m ∈ s, m < q.natDegree ∧ m ∈ degrees W := fun m hm =>
      ⟨Finset.mem_range.1 (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩
    have hcoeff : ∀ m ∈ s, ∀ j, m < j → (f m).coeff j = 0 := fun m hm j hj =>
      coeff_eq_zero_of_natDegree_lt ((hfd m (hs m hm).1 (hs m hm).2).trans_lt hj)
    set r := ∑ m ∈ s, g.coeff m • f m with hr
    have hrd : r.degree < g.degree := by
      rw [degree_eq_natDegree hgm.ne_zero, hgd, degree_lt_iff_coeff_zero]
      intro j hj
      rw [hr, finsetSum_coeff]
      exact Finset.sum_eq_zero fun m hm => by
        rw [coeff_smul, hcoeff m hm j ((hs m hm).1.trans_le hj), smul_zero]
    refine ⟨g - r, W.sub_mem hgW (W.sum_mem fun m hm =>
      W.smul_mem _ (hfW m (hs m hm).1 (hs m hm).2)), hgm.sub_of_left hrd, ?_, fun j hj hjn => ?_⟩
    · rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hrd), hgd]
    · have hjs : j ∈ s := Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn, hj⟩
      rw [coeff_sub, hr, finsetSum_coeff, Finset.sum_eq_single_of_mem j hjs fun m hm hmj => ?_]
      · have h1 := (hfm j hjn hj).coeff_natDegree
        rw [hfd j hjn hj] at h1
        rw [coeff_smul, h1, smul_eq_mul, mul_one, sub_self]
      · rw [coeff_smul]
        rcases hmj.lt_or_gt with h | h
        · rw [hcoeff m hm j h, smul_zero]
        · rw [hfc m (hs m hm).1 (hs m hm).2 j hj h, smul_zero]

open Classical in
/-- The reduced basis: in each degree that occurs, a monic polynomial without terms of the lower
degrees that occur. -/
theorem exists_basis (W : Submodule k k[X]) : ∃ b : Module.Basis (degrees W) k W, ∀ n,
    (b n : k[X]).Monic ∧ (b n : k[X]).natDegree = n ∧
      ∀ m ∈ degrees W, m < n → (b n : k[X]).coeff m = 0 := by
  choose f hfW hfm hfd hfc using fun n : degrees W => exists_reduced n.2
  have hδ : ∀ m n : degrees W, (f m).coeff n = if m = n then 1 else 0 := fun m n => by
    rcases lt_trichotomy (m : ℕ) n with h | h | h
    · rw [if_neg fun h' => h.ne (congrArg _ h'),
        coeff_eq_zero_of_natDegree_lt ((hfd m).trans_lt h)]
    · rw [if_pos (Subtype.ext h), ← h]
      have h1 := (hfm m).coeff_natDegree
      rwa [hfd m] at h1
    · rw [if_neg fun h' => h.ne (congrArg _ h'.symm), hfc m n n.2 h]
  let v (n : degrees W) : W := ⟨f n, hfW n⟩
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (fun p : W => (p : k[X]).coeff i) hc
    simpa [v, finsetSum_coeff, hδ, hi] using h1
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := fun p _ => by
    set s : Finset (degrees W) := (p : k[X]).support.subtype (· ∈ degrees W)
    have h1 : p = ∑ m ∈ s, (p : k[X]).coeff m • v m := by
      refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_coeff_eq_zero (W := W) (SetLike.coe_mem _)
        fun m hm => ?_))
      have h2 : (∑ n ∈ s, (p : k[X]).coeff n • f n).coeff m = (p : k[X]).coeff m := by
        have h3 : ∀ n : degrees W, (f n).coeff m = if n = ⟨m, hm⟩ then 1 else 0 :=
          fun n => hδ n ⟨m, hm⟩
        rw [finsetSum_coeff]
        simp only [coeff_smul, h3, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', s,
          Finset.mem_subtype, mem_support_iff]
        split_ifs with h4 <;> simp_all
      simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Submodule.coe_smul, coeff_sub, v, h2,
        sub_self]
    rw [h1]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  exact ⟨.mk hli hsp, fun n => by rw [Module.Basis.mk_apply]; exact ⟨hfm n, hfd n, hfc n⟩⟩

/-- If a basis goes to polynomials of different degrees, then these are the degrees that occur. -/
theorem natDegree_mem {s : Set ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    (b : Module.Basis s k V) (T : V →ₗ[k] k[X]) (hT : ∀ n, T (b n) ≠ 0 ∧ (T (b n)).natDegree = n)
    {v : V} (hv : v ≠ 0) : (T v).natDegree ∈ s := by
  have hs : (b.repr v).support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hv)
  set m := (b.repr v).support.max' hs with hm
  have h1 : T v = ∑ n ∈ (b.repr v).support, b.repr v n • T (b n) := by
    conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    simp
  have h2 : (T v).natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) ?_
    · rw [h1, finsetSum_coeff]
      exact Finset.sum_eq_zero fun n hn => by
        rw [coeff_smul, coeff_eq_zero_of_natDegree_lt ((hT n).2.trans_lt
          (lt_of_le_of_lt (Subtype.coe_le_coe.2 (Finset.le_max' _ n hn)) hj)), smul_zero]
    · rw [h1, finsetSum_coeff,
        Finset.sum_eq_single_of_mem m (Finset.max'_mem _ hs) fun n hn hnm => ?_]
      · have h3 := leadingCoeff_ne_zero.2 (hT m).1
        rw [leadingCoeff, (hT m).2] at h3
        exact mul_ne_zero (Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs)) h3
      · rw [coeff_smul, coeff_eq_zero_of_natDegree_lt ((hT n).2.trans_lt (Subtype.coe_lt_coe.2
          (lt_of_le_of_ne (Finset.le_max' _ n hn) hnm))), smul_zero]
  exact h2 ▸ m.2

end ComplementaryLemmas.PoleBasis
