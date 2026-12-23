import Canon.Lemmas.Links3.QuantumInvariant.SignedSemion
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.WittBraidedEquivalent

/-!
# Central charges of Witt equivalent modular categories

Two modular categories are Witt equivalent as braided fusion categories when their products with
Drinfeld centres are braided equivalent.  This says nothing of the twists, and so the central
charges of the two can be different: the quotients `τ⁺ / D` of the Gauss sum by a square root of
the dimension are then not equal for any choice of the signs of the square roots.  An example is the
semion category with its twists `i` and `-i`, with the quotients `(1 + i) / √2` and
`(1 - i) / √2`.

* `DefectTQFT.RTDefect.not_forall_isWittEquivalent_exists_signs`: signs of the square roots that
  make the quotients equal do not exist for all families of modular categories that are pairwise
  Witt equivalent as braided fusion categories.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

namespace DefectTQFT.RTDefect

/-- **Witt equivalence of braided fusion categories does not give one central charge.**  It is
false that for every family of modular categories, pairwise Witt equivalent as braided fusion
categories, the signs of square roots `D` of the dimensions can be chosen such that all quotients
`τ⁺ / D` are equal. -/
theorem not_forall_isWittEquivalent_exists_signs :
    ¬ ∀ (C : Bool → Type 1) [∀ i, Category.{0} (C i)] [∀ i, Preadditive (C i)]
      [∀ i, Linear ℂ (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
      [∀ i, MonoidalLinear ℂ (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
      (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)), (∀ i, IsModular ℂ (θ i)) →
      (∀ i j, i ≠ j → IsWittEquivalent ℂ (C i) (C j)) →
      ∀ D₀ : Bool → ℂ, (∀ i, D₀ i ^ 2 = premodularDim ℂ (θ i)) → ∃ s : Bool → ℤˣ, ∀ i j,
        gaussSum ℂ (θ i) 1 / (((s i : ℤ) : ℂ) * D₀ i) =
          gaussSum ℂ (θ j) 1 / (((s j : ℤ) : ℂ) * D₀ j) := by
  intro h
  have hm := VecG.isModular_semion
  have := hm.1.1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) two_pos
  have h₂ : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    simp
  have hG : gaussSum ℂ (VecG.twist VecG.semion) 1 = 1 + Complex.I := by
    rw [VecG.gaussSum_twist]
    have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
    rw [hu, Finset.sum_pair VecG.one_ne_genTwo]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit]
  obtain ⟨s, hs⟩ := h (fun _ => VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
    (fun i => bif i then signedTwist else VecG.twist VecG.semion)
    (fun i => by cases i; exacts [hm, isModular_signedSemion])
    (fun _ _ _ => (IsBraidedEquivalent.refl ℂ _).isWittEquivalent) (fun _ => r)
    (fun i => by
      cases i
      exacts [hr.trans h₂.symm, hr.trans Published3.SignedSemion.premodularDim_eq.symm])
  have hs₂ (u : ℤˣ) : ((u : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have e := congrArg (· ^ 2) (hs false true)
  simp only [cond_false, cond_true, hG, Published3.SignedSemion.gaussSum_eq, div_pow, mul_pow, hs₂,
    hr] at e
  have e' := congrArg Complex.im e
  norm_num [pow_two] at e'

end DefectTQFT.RTDefect
