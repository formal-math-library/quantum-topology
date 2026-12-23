/-
Cyclic quotients of prime power order of modules on which `T - 1` is surjective are finite.
-/
import Canon.Lemmas.Alexander.FiniteCyclicCover
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Finiteness for prime power cyclic coverings

If `T - 1` is surjective on a finitely generated `ℤ[T;T⁻¹]`-module `A` and `n = p ^ r`, then
`A / (T ^ n - 1) A` is finite: it is finitely generated over `ℤ` and, as `(T - 1) ^ n` is
`T ^ n - 1` modulo `p`, it is `p`-divisible.  This is the algebra behind the fact that cyclic
branched covers of prime power order are rational homology spheres.

* `CassonGordon.finite_quotient_T_pow_sub_one`: the finiteness.
* `CassonGordon.finite_of_finite_quotient_zmultiples`: a quotient of a group of rank one by an
  element of non-zero degree is finite.
-/

open LaurentPolynomial

namespace CassonGordon

/-- Multiples of a divisible finitely generated abelian group: if `Q = p Q` with `p` prime, then
`Q` is finite. -/
theorem finite_of_forall_exists_nsmul {Q : Type*} [AddCommGroup Q] [Module.Finite ℤ Q] {p : ℕ}
    (hp : p.Prime) (h : ∀ x : Q, ∃ y, x = p • y) : Finite Q := by
  have hle : (⊤ : Submodule ℤ Q) ≤ Ideal.span {(p : ℤ)} • ⊤ := fun x _ => by
    obtain ⟨y, rfl⟩ := h x
    rw [← natCast_zsmul]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(p : ℤ)}) ⊤ Module.Finite.fg_top hle
  have hr1 : r ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.mem_span_singleton] at hr
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 (by simpa using (dvd_neg.1 hr)))
  have : Module.IsTorsion ℤ Q := fun {x} =>
    ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr1⟩, hr0 x Submodule.mem_top⟩
  exact Module.finite_of_fg_torsion Q this

/-- Modulo `T ^ n - 1` a finitely generated module over the Laurent polynomials is finitely
generated over the integers. -/
theorem finite_int_quotient_T_pow_sub_one {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    [Module.Finite ℤ[T;T⁻¹] A] {n : ℕ} (hn : n ≠ 0) :
    Module.Finite ℤ (A ⧸ (Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤ :
      Submodule ℤ[T;T⁻¹] A)) := by
  classical
  set N : Submodule ℤ[T;T⁻¹] A := Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ[T;T⁻¹]) (M := A)
  let G : Set (A ⧸ N) :=
    (fun x : ℕ × A => N.mkQ ((T (x.1 : ℤ) : ℤ[T;T⁻¹]) • x.2)) '' ↑(Finset.range n ×ˢ s)
  refine ⟨(Submodule.fg_def.2 ⟨G, (Finset.finite_toSet _).image _, ?_⟩)⟩
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨a, rfl⟩ := N.mkQ_surjective q
  -- all monomial multiples of generators are in the span
  have hgen : ∀ (j : ℤ), ∀ g ∈ s, N.mkQ ((T j : ℤ[T;T⁻¹]) • g) ∈ Submodule.span ℤ G := by
    intro j g hg
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    rw [← Int.mul_ediv_add_emod j n, T_add, mul_smul, Alexander.mkQ_T_mul_smul]
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hn')
    refine Submodule.subset_span ⟨(i, g), Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, hg⟩), ?_⟩
    · rw [Finset.mem_range]
      have := Int.emod_lt_of_pos j (show (0 : ℤ) < n by positivity)
      omega
    · show N.mkQ ((T (i : ℤ) : ℤ[T;T⁻¹]) • g) = _
      rw [hi]
  have key : ∀ (c : ℤ[T;T⁻¹]), ∀ g ∈ s, N.mkQ (c • g) ∈ Submodule.span ℤ G := by
    intro c g hg
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact add_mem hp hq
    | C_mul_T j a =>
      rw [eq_intCast, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul]
      exact Submodule.smul_mem _ _ (hgen j g hg)
  obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (hs.ge (Submodule.mem_top (x := a)))
  rw [map_sum]
  exact sum_mem fun g hg => key (c g) g hg

/-- **Prime power cyclic quotients are finite.**  If `T - 1` is surjective on the finitely
generated module `A` and `n` is a prime power, then `A / (T ^ n - 1) A` is finite. -/
theorem finite_quotient_T_pow_sub_one {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    [Module.Finite ℤ[T;T⁻¹] A]
    (hsurj : ∀ y : A, ∃ x, (T 1 - 1 : ℤ[T;T⁻¹]) • x = y) {n : ℕ} (hn : IsPrimePow n) :
    Finite (A ⧸ (Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤ : Submodule ℤ[T;T⁻¹] A)) := by
  obtain ⟨p, r, hp, -, rfl⟩ := hn
  have hp' : p.Prime := hp.nat_prime
  set N : Submodule ℤ[T;T⁻¹] A := Ideal.span {(T ((p ^ r : ℕ) : ℤ) - 1 : ℤ[T;T⁻¹])} • ⊤
  have := finite_int_quotient_T_pow_sub_one (A := A) (pow_ne_zero r hp'.ne_zero)
  refine finite_of_forall_exists_nsmul hp' fun q => ?_
  obtain ⟨a, rfl⟩ := N.mkQ_surjective q
  have hpow : ∀ (k : ℕ) (y : A), ∃ x, (T 1 - 1 : ℤ[T;T⁻¹]) ^ k • x = y := by
    intro k
    induction k with
    | zero => exact fun y => ⟨y, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      intro y
      obtain ⟨x, hx⟩ := ih y
      obtain ⟨x', hx'⟩ := hsurj x
      exact ⟨x', by rw [pow_succ, mul_smul, hx', hx]⟩
  obtain ⟨b, rfl⟩ := hpow (p ^ r) a
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq hp' (T 1 - 1 : ℤ[T;T⁻¹]) 1 r
  rw [sub_add_cancel, T_pow, mul_one, one_pow, mul_one] at hc
  have hid : (T 1 - 1 : ℤ[T;T⁻¹]) ^ (p ^ r) =
      (T ((p ^ r : ℕ) : ℤ) - 1) - (p : ℤ[T;T⁻¹]) * ((T 1 - 1) * c) := by
    rw [hc]; ring
  refine ⟨N.mkQ (-(((T 1 - 1) * c : ℤ[T;T⁻¹]) • b)), ?_⟩
  rw [hid, sub_smul, mul_smul, Nat.cast_smul_eq_nsmul, map_sub, ← map_nsmul, smul_neg, map_neg,
    sub_eq_add_neg, add_eq_right, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- A group that is generated, up to a finite quotient, by one element of non-zero degree becomes
finite when an element of non-zero degree is killed. -/
theorem finite_of_finite_quotient_zmultiples {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (g : A →+ B) (hg : Function.Surjective g) {a : A}
    [hQ : Finite (A ⧸ AddSubgroup.zmultiples a)] (f : B →+ ℤ) (h : B →+ C)
    (hh : Function.Surjective h) {m : B} (hm : h m = 0) (hfm : f m ≠ 0) : Finite C := by
  obtain ⟨x, rfl⟩ := hg m
  set N := Nat.card (A ⧸ AddSubgroup.zmultiples a)
  have hN : N ≠ 0 := Nat.card_pos.ne'
  have hx : N • x ∈ AddSubgroup.zmultiples a := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  set c := h (g a)
  have hjc : j • c = 0 := by
    rw [← map_zsmul, ← map_zsmul, hj, map_nsmul, map_nsmul, hm, nsmul_zero]
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [zero_zsmul] at hj
    have := congrArg (fun y => f (g y)) hj
    simp only [map_zero, map_nsmul, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · exact hN (by exact_mod_cast h0)
    · exact hfm h0
  have : Finite (AddSubgroup.zmultiples c) :=
    (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨j, hj0, hjc⟩).finite_zmultiples.to_subtype
  have : Finite (C ⧸ AddSubgroup.zmultiples c) := by
    refine Finite.of_surjective (QuotientAddGroup.lift (AddSubgroup.zmultiples a)
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples c)).comp (h.comp g)) ?_) fun y => ?_
    · rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples c
    · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      obtain ⟨b, rfl⟩ := (hh.comp hg) z
      exact ⟨QuotientAddGroup.mk b, rfl⟩
  exact Finite.of_addSubgroup_quotient (AddSubgroup.zmultiples c)

end CassonGordon
