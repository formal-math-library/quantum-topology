import Canon.Lemmas.ComplementaryLemmas.WeylCharacter.Faithful
import Canon.RepresentationTheory.Lie.QAnalogMultiplicity
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Perm.Finite

/-!
# The Weyl character is unique

The group ring of the weights over the Laurent polynomials is a domain, and the Weyl denominator is
not zero.  So Weyl's character formula has at most one solution.
-/

open LaurentPolynomial RootPairing

namespace ComplementaryLemmas

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-- The weights of a root pairing over the integers have unique sums, being functions on the
coweights. -/
theorem twoUniqueSums_weights (P : RootPairing ι ℤ M N) : TwoUniqueSums M :=
  .of_injective_addHom (G := N → ℤ) ⟨fun x n => P.toLinearMap x n, fun x y => by
    funext n
    simp⟩ (fun x y h => P.toLinearMap.toPerfPair.injective (LinearMap.ext fun n => congrFun h n))
    inferInstance

variable (b : P.Base)

/-- A sum of positive roots is zero only if it is empty. -/
theorem eq_empty_of_sum_root_eq_zero {s : Finset ι} (hs : ∀ i ∈ s, b.IsPos i)
    (h : ∑ i ∈ s, P.root i = 0) : s = ∅ := by
  choose f _ _ hf using b.exists_root_eq_sum_int
  have h₁ : ∑ j ∈ b.support, (∑ i ∈ s, f i j) • P.root j = 0 := by
    rw [← h, Finset.sum_congr rfl fun i _ => hf i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_smul
  have h₂ := linearIndepOn_finset_iff.1 b.linearIndepOn_root _ h₁
  have h₃ : ∑ i ∈ s, b.height i = 0 := by
    rw [Finset.sum_congr rfl fun i _ => b.height_eq_sum (hf i), Finset.sum_comm]
    exact Finset.sum_eq_zero h₂
  by_contra hne
  exact (Finset.sum_pos hs (Finset.nonempty_iff_ne_empty.2 hne)).ne' h₃

variable [Fintype ι]

/-- If the dot action of an element of the Weyl group fixes zero, then the element has no
inversions. -/
theorem inversionSet_eq_empty {w : P.weylGroup} (hw : b.weylDot w 0 = 0) :
    b.inversionSet w = ∅ := by
  classical
  rw [Base.weylDot, zero_add, smul_eq_zero_iff_eq] at hw
  have h := Finset.filter_eq_empty_iff.1 (eq_empty_of_sum_root_eq_zero b
    (fun i hi => (Finset.mem_filter.1 hi).2.1) hw)
  have hmaps : Set.MapsTo (P.weylGroupToPerm w) {i | b.IsPos i} {i | b.IsPos i} := fun i hi =>
    not_not.1 fun hn => h (Finset.mem_univ i) ⟨hi, hn⟩
  refine Set.eq_empty_of_forall_notMem fun i hi => hi.2 ?_
  rw [map_inv]
  exact Equiv.Perm.perm_symm_mapsTo_of_mapsTo _ hmaps hi.1

/-- The Weyl denominator is not zero: the coefficient of `1` is the number of elements of the Weyl
group without inversions. -/
theorem weylAlternant_zero_ne_zero : b.weylAlternant 0 ≠ 0 := by
  classical
  have := Fintype.ofFinite P.weylGroup
  intro h
  have h₀ := congrArg (fun x => AddMonoidAlgebra.coeff x 0) h
  rw [Base.weylAlternant, finsum_eq_sum_of_fintype] at h₀
  have h₁ (w : P.weylGroup) : AddMonoidAlgebra.coeff (AddMonoidAlgebra.single (b.weylDot w 0)
      ((-1) ^ (b.inversionSet w).ncard : ℤ[T;T⁻¹])) 0 = if b.weylDot w 0 = 0 then 1 else 0 := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hw
    · rw [inversionSet_eq_empty b hw, Set.ncard_empty, pow_zero]
    · rfl
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, h₁,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_boole] at h₀
  have h₂ := congrArg (eval₂ (RingHom.id ℤ) 1) h₀
  rw [map_natCast, map_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h₂
  exact Finset.filter_eq_empty_iff.1 h₂ (Finset.mem_univ 1) (by simp [Base.weylDot])

/-- The coefficients of a character, as an element of the group ring. -/
theorem coeff_character {A : Type*} (χ : A →₀ ℤ) (μ : A) : AddMonoidAlgebra.coeff
    (χ.sum fun μ n => AddMonoidAlgebra.single μ (n : ℤ[T;T⁻¹])) μ = χ μ := by
  classical
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, Int.cast_zero]

/-- **There is at most one Weyl character** of a given highest weight. -/
theorem IsWeylCharacter.unique {b : P.Base} {l : M} {χ χ' : M →₀ ℤ} (h : IsWeylCharacter b l χ)
    (h' : IsWeylCharacter b l χ') : χ = χ' := by
  have := twoUniqueSums_weights P
  have e := mul_right_cancel₀ (weylAlternant_zero_ne_zero b) (h.2.trans h'.2.symm)
  ext μ
  have h₁ := congrArg (fun x => eval₂ (RingHom.id ℤ) 1 (AddMonoidAlgebra.coeff x μ)) e
  simpa only [coeff_character, map_intCast, Int.cast_id] using h₁

/-- The weight multiplicities are the coefficients of every Weyl character. -/
theorem IsWeylCharacter.weightMultiplicity_eq {b : P.Base} {l : M} {χ : M →₀ ℤ}
    (h : IsWeylCharacter b l χ) (μ : M) : weightMultiplicity b l μ = χ μ := by
  have hex : ∃ χ, IsWeylCharacter b l χ := ⟨χ, h⟩
  rw [weightMultiplicity, dif_pos hex, hex.choose_spec.unique h]

end ComplementaryLemmas
