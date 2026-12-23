import Canon.Bridge.Proofs.Export.FiniteType.InsertionSum
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.YGraphVanishing

/-!
# Insertion brackets as alternating sums of presented classes

A bracket of inserted commutators of pure braids is either zero or a sign times the alternating
sum, over the sets of insertions, of the classes of homology spheres presented.

## Main results

* `Export.classMap_mul_prod_sub_one_of_isClosureClass`: the sum, when one braid presents a class.
* `Export.span_insertionBrackets_eq`: the span of insertion brackets by such sums.
-/

noncomputable section

open scoped commutatorElement

namespace Export

open Canon.BraidGroup MonoidAlgebra

variable {n d : ℕ}

/-- A kept product of commutators of pure braids is one. -/
theorem keptProd_mem {b : Fin d → Canon.BraidGroup n}
    (hb : ∀ i, b i ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) (S : Finset (Fin d)) :
    keptProd b S ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  split_ifs
  exacts [hb i, Subgroup.one_mem _]

/-- With commutators of pure braids inserted, all sets of insertions present classes once the
braid does. -/
theorem exists_isClosureClass_keptProd_iff {φ : Fin n → ℤ} {β : Canon.BraidGroup n}
    {b : Fin d → Canon.BraidGroup n}
    (hb : ∀ i, b i ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) (S : Finset (Fin d)) :
    (∃ c, IsClosureClass (β * keptProd b S) φ c) ↔ ∃ c, IsClosureClass β φ c :=
  exists_isClosureClass_mul_iff (keptProd_mem hb S)

/-- The class of `β ∏ (b i - 1)` as a signed alternating sum of presented classes. -/
theorem classMap_mul_prod_sub_one_of_isClosureClass {φ : Fin n → ℤ} {β : Canon.BraidGroup n}
    {b : Fin d → Canon.BraidGroup n} {c : Finset (Fin d) → Canon.HomologySphereClass}
    (hc : ∀ S, IsClosureClass (β * keptProd b S) φ (c S)) :
    classMap n φ (of ℚ _ β * (List.ofFn fun i => of ℚ _ (b i) - 1).prod) =
      (-1 : ℚ) ^ d • ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1 := by
  rw [classMap_mul_prod_sub_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ d := by simpa using S.card_le_univ
  rw [(hc S).closureClass_eq, smul_smul]
  congr 1
  rw [← pow_add, show d + S.card = d - S.card + 2 * S.card by omega, pow_add, pow_mul]
  simp

/-- An insertion bracket vanishes unless its braid presents a class. -/
theorem classMap_mul_prod_sub_one_eq_zero {φ : Fin n → ℤ} {β : Canon.BraidGroup n}
    {b : Fin d → Canon.BraidGroup n} (hb : ∀ i, b i ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆)
    (h : ¬∃ c, IsClosureClass β φ c) :
    classMap n φ (of ℚ _ β * (List.ofFn fun i => of ℚ _ (b i) - 1).prod) = 0 := by
  rw [classMap_mul_prod_sub_one]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [closureClass_of_not ((exists_isClosureClass_keptProd_iff hb S).not.2 h), smul_zero]

/-- The alternating sums of presented classes over inserted conjugate Borromean braids. -/
def presentedInsertionSums (d : ℕ) : Set (Canon.HomologySphereClass →₀ ℚ) :=
  {x | ∃ (n : ℕ) (φ : Fin n → ℤ) (β : Canon.BraidGroup n) (g : Fin d → Canon.BraidGroup n)
    (c : Finset (Fin d) → Canon.HomologySphereClass),
    (∀ S, IsClosureClass (β * keptProd (fun i => g i * borromeanBraid n * (g i)⁻¹) S) φ (c S)) ∧
    x = ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1}

/-- The insertion brackets and the presented alternating sums span one space. -/
theorem span_insertionBrackets_eq (d : ℕ) :
    Submodule.span ℚ (insertionBrackets d) = Submodule.span ℚ (presentedInsertionSums d) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨n, φ, β, g, rfl⟩
    by_cases h : ∃ c, IsClosureClass β φ c
    · choose c hc using fun S => (exists_isClosureClass_keptProd_iff
        (fun i => conj_borromeanBraid_mem (g i)) S).2 h
      rw [SetLike.mem_coe, insertionProduct, classMap_mul_prod_sub_one_of_isClosureClass hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, φ, β, g, c, hc, rfl⟩)
    · rw [SetLike.mem_coe, insertionProduct,
        classMap_mul_prod_sub_one_eq_zero (fun i => conj_borromeanBraid_mem (g i)) h]
      exact Submodule.zero_mem _
  · rintro x ⟨n, φ, β, g, c, hc, rfl⟩
    have h := classMap_mul_prod_sub_one_of_isClosureClass hc
    have hm := Submodule.smul_mem (Submodule.span ℚ (insertionBrackets d)) ((-1 : ℚ) ^ d)
      (Submodule.subset_span (R := ℚ) (M := Canon.HomologySphereClass →₀ ℚ)
        (show classMap n φ (insertionProduct β g) ∈ insertionBrackets d from
          ⟨n, φ, β, g, rfl⟩))
    rw [insertionProduct, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at hm
    exact hm

end Export
