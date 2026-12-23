/-
Subgroups of a free abelian group of countable rank, and split surjections onto one.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.Disjoint

/-!
# Subgroups of a countable free abelian group

A subgroup of the free abelian group on the natural numbers is free: for every `n` that occurs as
the largest index of one of its elements, choose such an element whose top coefficient generates
all top coefficients at `n`.  So a subgroup that is not finitely generated is free of countably
infinite rank, and a surjection onto such a group splits.

## Main results

* `Submodule.exists_basis_of_natFinsupp`: the basis by top coefficients.
* `AddMonoidHom.nonempty_addEquiv_natFinsupp`: a group that is not finitely generated and embeds
  into a countable free abelian group is free of countably infinite rank.
* `AddMonoidHom.isCompl_closure_ker`: elements that go to a basis span a complement of the kernel.
-/

open Finsupp

namespace Submodule

/-- The elements with support up to `n`, evaluated at `n`: the ideal of top coefficients. -/
private noncomputable def topCoeff (S : Submodule ℤ (ℕ →₀ ℤ)) (n : ℕ) : Submodule ℤ ℤ :=
  (S ⊓ Finsupp.supported ℤ ℤ (Set.Iic n)).map (Finsupp.lapply n)

/-- **Subgroups of the free abelian group on `ℕ` are free**: a set of indices gives a basis. -/
theorem exists_basis_of_natFinsupp (S : Submodule ℤ (ℕ →₀ ℤ)) :
    ∃ J : Set ℕ, Nonempty (Module.Basis J ℤ S) := by
  classical
  set d : ℕ → ℤ := fun n => IsPrincipal.generator (topCoeff S n) with hd
  set J : Set ℕ := {n | d n ≠ 0} with hJ
  have hb : ∀ n, ∃ x ∈ S, (∀ m, n < m → x m = 0) ∧ x n = d n := fun n => by
    obtain ⟨x, ⟨hxS, hx⟩, hxn⟩ := IsPrincipal.generator_mem (topCoeff S n)
    refine ⟨x, hxS, fun m hm => ?_, hxn⟩
    by_contra h
    exact (not_le.2 hm) (hx (Finsupp.mem_support_iff.2 h))
  choose b hbS hbTop hbEq using hb
  set v : J → S := fun j => ⟨b j, hbS j⟩ with hv
  have hspan : ∀ n (x : ℕ →₀ ℤ) (hx : x ∈ S), (∀ m, n ≤ m → x m = 0) →
      (⟨x, hx⟩ : S) ∈ span ℤ (Set.range v) := by
    intro n
    induction n with
    | zero =>
      intro x hx h0
      have : (⟨x, hx⟩ : S) = 0 := Subtype.ext (Finsupp.ext fun m => h0 m (Nat.zero_le m))
      rw [this]
      exact zero_mem _
    | succ n ih =>
      intro x hx h0
      have hmem : x n ∈ topCoeff S n := ⟨x, ⟨hx, fun m hm => Set.mem_Iic.2 <| by
        by_contra hle
        exact Finsupp.mem_support_iff.1 hm (h0 m (by omega))⟩, rfl⟩
      obtain ⟨k, hk⟩ := (IsPrincipal.mem_iff_eq_smul_generator _).1 hmem
      by_cases hn : d n = 0
      · refine ih x hx fun m hm => ?_
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rw [hk, show IsPrincipal.generator (topCoeff S n) = 0 from hn, smul_zero]
        · exact h0 m hlt
      · have hy : x - k • b n ∈ S := sub_mem hx (S.smul_mem k (hbS n))
        have h1 := ih _ hy fun m hm => by
          rcases eq_or_lt_of_le hm with rfl | hlt
          · simp [hk, hbEq, hd]
          · simp [h0 m hlt, hbTop n m hlt]
        have hsplit : (⟨x, hx⟩ : S) = ⟨x - k • b n, hy⟩ + k • v ⟨n, hn⟩ :=
          Subtype.ext (by simp [hv])
        rw [hsplit]
        exact add_mem h1 (smul_mem _ k (subset_span (Set.mem_range_self _)))
  have hli : LinearIndependent ℤ v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hne
    have hnon : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
    obtain ⟨j, hj, hmax⟩ :=
      Finset.exists_max_image (s.filter fun j => g j ≠ 0) (fun j : J => (j : ℕ)) hnon
    obtain ⟨hjs, hgj⟩ := Finset.mem_filter.1 hj
    have h0 := congrArg (fun x : S => (x : ℕ →₀ ℤ) j) hsum
    simp only [coe_sum, coe_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Finsupp.zero_apply] at h0
    rw [Finset.sum_eq_single j (fun l hl hlj => ?_) (fun h => absurd hjs h)] at h0
    · rw [show ((v j : S) : ℕ →₀ ℤ) j = d j from hbEq j] at h0
      exact (mul_eq_zero.1 h0).elim hgj j.2
    · by_cases hgl : g l = 0
      · rw [hgl, zero_mul]
      · have hlt : (l : ℕ) < j := lt_of_le_of_ne (hmax l (Finset.mem_filter.2 ⟨hl, hgl⟩))
          fun h => hlj (Subtype.ext h)
        rw [show ((v l : S) : ℕ →₀ ℤ) j = 0 from hbTop l j hlt, mul_zero]
  refine ⟨J, ⟨Module.Basis.mk hli ?_⟩⟩
  rintro ⟨x, hx⟩ -
  refine hspan (x.support.sup id + 1) x hx fun m hm => ?_
  by_contra h
  have hle : m ≤ x.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
  omega

end Submodule

namespace AddMonoidHom

/-- An abelian group that is not finitely generated and embeds into a free abelian group on a
countable set is free of countably infinite rank. -/
theorem nonempty_addEquiv_natFinsupp {H ι : Type*} [AddCommGroup H] [Countable ι]
    (j : H →+ (ι →₀ ℤ)) (hj : Function.Injective j) (hH : ¬ AddGroup.FG H) :
    Nonempty (H ≃+ (ℕ →₀ ℤ)) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set k : H →+ (ℕ →₀ ℤ) := (Finsupp.mapDomain.addMonoidHom e).comp j
  have hk : Function.Injective k := (Finsupp.mapDomain_injective he).comp hj
  obtain ⟨J, ⟨B⟩⟩ := Submodule.exists_basis_of_natFinsupp k.range.toIntSubmodule
  set E : H ≃+ (J →₀ ℤ) := (AddMonoidHom.ofInjective hk).trans B.repr.toAddEquiv
  have : Infinite J := by
    refine not_finite_iff_infinite.1 fun hJ => hH ?_
    have : Fintype J := Fintype.ofFinite J
    have : AddGroup.FG (J →₀ ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
    exact AddGroup.fg_of_surjective (f := E.symm.toAddMonoidHom) E.symm.surjective
  obtain ⟨u⟩ := nonempty_equiv_of_countable (α := J) (β := ℕ)
  exact ⟨E.trans (Finsupp.domCongr u)⟩

/-- Elements that go to the standard basis generate a complement of the kernel, mapped bijectively
onto the free group. -/
theorem isCompl_closure_ker {T ι : Type*} [AddCommGroup T] (φ : T →+ (ι →₀ ℤ)) (x : ι → T)
    (hx : ∀ i, φ (x i) = Finsupp.single i 1) :
    IsCompl (AddSubgroup.closure (Set.range x)) φ.ker ∧
      Function.Bijective (φ.comp (AddSubgroup.closure (Set.range x)).subtype) := by
  set A := AddSubgroup.closure (Set.range x)
  set s : (ι →₀ ℤ) →+ T := (Finsupp.linearCombination ℤ x).toAddMonoidHom
  have hs : φ.comp s = AddMonoidHom.id _ :=
    Finsupp.addHom_ext fun i n => by simp [s, hx]
  have hsA : ∀ y, s y ∈ A := fun y => by
    simp only [s, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply, Finsupp.sum]
    exact sum_mem fun i _ => A.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have hfix : ∀ a ∈ A, s (φ a) = a := fun a ha => by
    induction ha using AddSubgroup.closure_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; simp [s, hx]
    | zero => simp
    | add v w _ _ hv hw => simp [hv, hw]
    | neg v _ hv => simp [hv]
  have hφs : ∀ y, φ (s y) = y := DFunLike.congr_fun hs
  refine ⟨⟨?_, ?_⟩, fun a b hab => Subtype.ext ?_, fun y => ⟨⟨s y, hsA y⟩, hφs y⟩⟩
  · rw [disjoint_iff]
    refine le_antisymm (fun a ⟨ha, hk⟩ => ?_) bot_le
    rw [AddSubgroup.mem_bot, ← hfix a ha, φ.mem_ker.1 hk, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro t _
    rw [← sub_add_cancel t (s (φ t)), add_comm]
    refine AddSubgroup.add_mem_sup (hsA _) ?_
    rw [φ.mem_ker, map_sub, hφs, sub_self]
  · rw [← hfix a a.2, ← hfix b b.2]
    exact congrArg s hab

end AddMonoidHom
