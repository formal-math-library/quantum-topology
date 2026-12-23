/-
Alexander polynomials of spaces with a prescribed Alexander module.
-/
import Canon.Lemmas.Alexander.SplitSpace
import Canon.Lemmas.Alexander.TorusBundle
import Canon.Lemmas.LaurentPolynomial.ExpandOrder

/-!
# The Alexander polynomials of a space with a prescribed Alexander module

Every module `M` over `ℤ[T;T⁻¹]` on which `T - 1` acts surjectively is the Alexander module of a
space, the classifying space of `M ⋊ ℤ`, and the orders of `M` are Alexander polynomials of this
space.  In the two examples the Alexander polynomial does not generate the annihilator of `M`.

## Main results

* `Alexander.isAlexanderPolynomial_splitSpace`: the orders of `M` are Alexander polynomials.
* `Alexander.isAlexanderPolynomial_splitSpace_threeModule`: a space with the Alexander polynomial
  `1` whose Alexander module is not zero.
* `Alexander.isAlexanderPolynomial_splitSpace_prod_iff`: a space whose Alexander polynomial is the
  square of the generator of the annihilator.
-/

universe u

open LaurentPolynomial

namespace Alexander

/-- If `T - 1` acts surjectively on the module `M`, every order of `M` is an Alexander polynomial
of the classifying space of `M ⋊ ℤ`. -/
theorem isAlexanderPolynomial_splitSpace {M : Type u} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] M Δ) : IsAlexanderPolynomial (SplitSpace M) Δ :=
  have x : SplitSpace M := Classical.arbitrary _
  have ⟨e⟩ := nonempty_fundamentalGroup_nerveClassifyingSpace _ x
  ⟨inferInstance, x, (isAlexanderPolynomialOfGroup_of_isOrder M h hΔ).congr e.symm⟩

/-- **The Alexander polynomial may be trivial when the Alexander module is not.**  Let `M` be the
module with three elements on which `T` acts as `-1`.  The classifying space of `M ⋊ ℤ` has the
Alexander polynomial `1`. -/
theorem isAlexanderPolynomial_splitSpace_threeModule :
    IsAlexanderPolynomial (SplitSpace ThreeModule) 1 := by
  refine isAlexanderPolynomial_splitSpace surjective_T_smul_sub_threeModule
    ((_root_.Module.isOrder_quotient_span_range_iff _ _).2 ⟨fun _ => one_dvd _, fun e he => ?_⟩)
  obtain ⟨c, k, -, rfl⟩ := exists_eq_intCast_mul_T_of_dvd (n := 3) (by norm_num)
    (by simpa using he 0)
  have h1 : (c : ℤ[T;T⁻¹]) ∣ T 1 + 1 := (Dvd.intro _ rfl).trans (he 1)
  have h2 : c ∣ 1 := by
    have h3 := intCast_dvd_iff.1 h1 0
    rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply, if_neg one_ne_zero, zero_add,
      ← T_zero, T_apply, if_pos rfl] at h3
  exact (((isUnit_of_dvd_one h2).map (Int.castRingHom ℤ[T;T⁻¹])).mul (isUnit_T k)).dvd

/-- **The Alexander polynomial need not generate the annihilator.**  Let `M` be the sum of two
copies of `ℤ[T;T⁻¹] / (T ^ 2 - T + 1)`.  The Alexander polynomials of the classifying space of
`M ⋊ ℤ` are the associates of `(T ^ 2 - T + 1) ^ 2`. -/
theorem isAlexanderPolynomial_splitSpace_prod_iff (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomial
    (SplitSpace ((ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])}) ×
      (ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])}))) Δ ↔
        Associated Δ ((T 2 - T 1 + 1) ^ 2) := by
  have := uniqueFactorizationMonoid ℤ
  have : IsGCDMonoid ℤ[T;T⁻¹] := nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  have hs : Function.Surjective fun x : ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])} =>
      (T 1 : ℤ[T;T⁻¹]) • x - x := by
    refine surjective_T_smul_sub_quotient (w := -T 1) (Ideal.mem_span_singleton.2 ⟨-1, ?_⟩)
    rw [show (2 : ℤ) = 1 + 1 from rfl, T_add]
    ring
  have ho := _root_.Module.isOrder_quotient_span_singleton (T 2 - T 1 + 1 : ℤ[T;T⁻¹])
  rw [(isAlexanderPolynomial_splitSpace (hs.prodMap hs) (ho.prod ho)).iff_associated_or, ← sq,
    map_pow]
  exact ⟨fun h => h.elim id fun h => h.trans TorusBundle.associated_invert.symm.pow_pow, .inl⟩

end Alexander
