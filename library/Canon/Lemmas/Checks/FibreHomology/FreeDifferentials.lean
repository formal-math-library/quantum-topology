/-
The free differentials of the words in the kernel of a character of a free group.
-/
import Canon.Lemmas.Alexander.MultiFox

/-!
# Exactness for free differentials

Let `χ` be a homomorphism of the free group on `α` onto a commutative group `A`.  The free
differential of a word `w`, read in `ℤ[A]`, satisfies `∑_j (d w)_j (χ x_j - 1) = χ w - 1`; every
vector `v` with `∑_j v_j (χ x_j - 1) = 0` is the free differential of a word in the kernel of `χ`
(`Checks.FibreHomology.exists_multiRow_eq`).
-/

open Alexander AddMonoidAlgebra

noncomputable section

namespace Checks.FibreHomology

variable {α : Type*} [DecidableEq α] {A : Type*} [AddCommGroup A]
  (χ : FreeGroup α →* Multiplicative A)

/-- The free differentials of the words in the kernel of `χ` are a subgroup. -/
def kernelRows : AddSubgroup (α → AddMonoidAlgebra ℤ A) where
  carrier := {v | ∃ w, χ w = 1 ∧ multiRow χ w = v}
  zero_mem' := ⟨1, map_one χ, multiRow_one χ⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u * v, by rw [map_mul, hu, hv, one_mul], ?_⟩
    rw [multiRow_mul, hu, toAdd_one, ← one_def, one_smul]
  neg_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, by rw [map_inv, hu, inv_one], ?_⟩
    rw [multiRow_inv, map_inv, hu, inv_one, toAdd_one, ← one_def, one_smul]

variable {χ}

/-- The additive map that sends the basis element `a` to the free differential of a word over
`a`. -/
def liftRows (s : A → FreeGroup α) : AddMonoidAlgebra ℤ A →+ (α → AddMonoidAlgebra ℤ A) :=
  (Finsupp.liftAddHom fun a : A => zmultiplesHom _ (multiRow χ (s a))).comp
    (coeffAddEquiv : AddMonoidAlgebra ℤ A ≃+ (A →₀ ℤ)).toAddMonoidHom

/-- The value of `liftRows` on a basis element. -/
theorem liftRows_single (s : A → FreeGroup α) (a : A) :
    liftRows (χ := χ) s (single a 1) = multiRow χ (s a) := by
  change Finsupp.liftAddHom _ (single a (1 : ℤ) : AddMonoidAlgebra ℤ A).coeff = _
  rw [coeff_single, Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

/-- The word `s a * x_j * (s (a + χ x_j))⁻¹` and its free differential. -/
theorem single_sub_liftRows_mem {s : A → FreeGroup α}
    (hs : ∀ a, χ (s a) = Multiplicative.ofAdd a) (j : α) (a : A) :
    Pi.single j (single a (1 : ℤ)) -
        liftRows (χ := χ) s (single a 1 * (single (χ (FreeGroup.of j)).toAdd 1 - 1)) ∈
      kernelRows χ := by
  refine ⟨s a * FreeGroup.of j * (s (a + (χ (FreeGroup.of j)).toAdd))⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hs, hs, ofAdd_add, ofAdd_toAdd, mul_inv_cancel]
  · have h1 : (single a (1 : ℤ) : AddMonoidAlgebra ℤ A) *
        (single (χ (FreeGroup.of j)).toAdd 1 - 1) =
          single (a + (χ (FreeGroup.of j)).toAdd) 1 - single a 1 := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]
    rw [h1, map_sub, liftRows_single, liftRows_single, multiRow_mul, multiRow_mul, multiRow_of,
      multiRow_inv, map_inv, hs, map_mul, hs, hs]
    have h2 : (single (Multiplicative.ofAdd a * χ (FreeGroup.of j)).toAdd (1 : ℤ) :
        AddMonoidAlgebra ℤ A) * single (Multiplicative.toAdd (Multiplicative.ofAdd
          (a + (χ (FreeGroup.of j)).toAdd))⁻¹) 1 = 1 := by
      rw [single_mul_single, mul_one, toAdd_mul, toAdd_ofAdd, toAdd_inv, toAdd_ofAdd,
        add_neg_cancel, ← one_def]
    have h3 : (single a (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        (Pi.single j 1 : α → AddMonoidAlgebra ℤ A) = Pi.single j (single a (1 : ℤ)) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [smul_neg, smul_smul, h2, one_smul, toAdd_ofAdd, h3]
    abel

/-- **Exactness for free differentials.** For a homomorphism `χ` of a free group of finite rank
onto a commutative group, every vector orthogonal to the vector of the `χ x_j - 1` is the free
differential of a word in the kernel of `χ`. -/
theorem exists_multiRow_eq [Fintype α] (hχ : Function.Surjective χ)
    (v : α → AddMonoidAlgebra ℤ A) (hv : v ⬝ᵥ augVec χ = 0) :
    ∃ w, χ w = 1 ∧ multiRow χ w = v := by
  set s : A → FreeGroup α := fun a => Function.surjInv hχ (Multiplicative.ofAdd a) with hsdef
  have hs : ∀ a, χ (s a) = Multiplicative.ofAdd a := fun a =>
    Function.surjInv_eq hχ (Multiplicative.ofAdd a)
  have key : ∀ (j : α) (q : AddMonoidAlgebra ℤ A), Pi.single j q -
      liftRows (χ := χ) s (q * (single (χ (FreeGroup.of j)).toAdd 1 - 1)) ∈ kernelRows χ := by
    intro j q
    induction q using AddMonoidAlgebra.induction_on with
    | of a => exact single_sub_liftRows_mem hs j a
    | add p q hp hq =>
      rw [Pi.single_add, add_mul, map_add, add_sub_add_comm]
      exact add_mem hp hq
    | smul c p hp =>
      rw [Pi.single_smul, smul_mul_assoc, map_zsmul, ← smul_sub]
      exact zsmul_mem hp c
  have h1 : v - liftRows (χ := χ) s (v ⬝ᵥ augVec χ) ∈ kernelRows χ := by
    have h2 : v - liftRows (χ := χ) s (v ⬝ᵥ augVec χ) = ∑ j, (Pi.single j (v j) -
        liftRows (χ := χ) s (v j * (single (χ (FreeGroup.of j)).toAdd 1 - 1))) := by
      rw [Finset.sum_sub_distrib, Finset.univ_sum_single, ← map_sum]
      rfl
    rw [h2]
    exact sum_mem fun j _ => key j (v j)
  rw [hv, map_zero, sub_zero] at h1
  exact h1

end Checks.FibreHomology
