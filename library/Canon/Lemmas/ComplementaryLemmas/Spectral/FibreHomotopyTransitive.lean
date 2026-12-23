import Canon.Lemmas.ComplementaryLemmas.Spectral.FibreHomotopyEquivalence

/-!
# Composing fibre homotopy equivalences

Between left fibrations, fibre homotopy equivalences compose.

## Main results

* `ComplementaryLemmas.isFiberHomotopyEquiv_trans`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

namespace ComplementaryLemmas

variable {Q T T' T'' Z : SSet.{u}} {π : T ⟶ Q} {π' : T' ⟶ Q} {π'' : T'' ⟶ Q}

/-- Homotopies over the base of a left fibration can be composed. -/
theorem exists_homotopy_trans (hπ : leftFibrations π) {a b c : Z ⟶ T} (H K : Z ⊗ Δ[1] ⟶ T)
    (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b) (hH : H ≫ π = fst _ _ ≫ a ≫ π)
    (k₀ : ι₀ ≫ K = b) (k₁ : ι₁ ≫ K = c) (hK : K ≫ π = fst _ _ ≫ b ≫ π) :
    ∃ L : Z ⊗ Δ[1] ⟶ T, ι₀ ≫ L = a ∧ ι₁ ≫ L = c ∧ L ≫ π = fst _ _ ≫ a ≫ π := by
  have hab : a ≫ π = b ≫ π := by
    have h := ι₁ ≫= hH
    rw [← Category.assoc, h₁, ι₁_fst_assoc] at h
    exact h.symm
  have : Mono (ι₀ : Z ⟶ Z ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨H', h₀', h₁', hH'⟩ := exists_homotopy_symm hπ H h₀ h₁ hH
  obtain ⟨L, l₀, l₁, hL, -⟩ := hπ.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ Z) H' K
    (by rw [h₀', k₀]) (by rw [hH', hK, hab])
  refine ⟨ι₁ ▷ Δ[1] ≫ L, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, l₀, h₁']
  · rw [ι₁_comp_assoc, l₁, k₁]
  · rw [Category.assoc, hL, whiskerRight_fst_assoc, hH', ι₁_fst_assoc]

/-- Between left fibrations, fibre homotopy equivalences compose. -/
theorem isFiberHomotopyEquiv_trans (hπ : leftFibrations π) (hπ'' : leftFibrations π'') {f : T ⟶ T'}
    {f' : T' ⟶ T''} (h : IsFiberHomotopyEquiv π π' f) (h' : IsFiberHomotopyEquiv π' π'' f') :
    IsFiberHomotopyEquiv π π'' (f ≫ f') := by
  obtain ⟨hf, g, hg, ⟨H, hH⟩, K, hK⟩ := h
  obtain ⟨hf', g', hg', ⟨H', hH'⟩, K', hK'⟩ := h'
  obtain ⟨L, l₀, l₁, hL⟩ := exists_homotopy_trans hπ (a := (f ≫ f') ≫ g' ≫ g) (b := f ≫ g)
    (f ▷ Δ[1] ≫ H'.h ≫ g) H.h
    (by rw [ι₀_comp_assoc, H'.h₀_assoc]; simp only [Category.assoc])
    (by rw [ι₁_comp_assoc, H'.h₁_assoc, Category.id_comp])
    (by simp only [Category.assoc, hg, hg', hf', hH', hf, whiskerRight_fst_assoc])
    H.h₀ H.h₁ (by rw [hH, Category.assoc, hg, hf])
  obtain ⟨M, m₀, m₁, hM⟩ := exists_homotopy_trans hπ'' (a := (g' ≫ g) ≫ f ≫ f') (b := g' ≫ f')
    (g' ▷ Δ[1] ≫ K.h ≫ f') K'.h
    (by rw [ι₀_comp_assoc, K.h₀_assoc]; simp only [Category.assoc])
    (by rw [ι₁_comp_assoc, K.h₁_assoc, Category.id_comp])
    (by simp only [Category.assoc, hg, hg', hf', hK, hf, whiskerRight_fst_assoc])
    K'.h₀ K'.h₁ (by rw [hK', Category.assoc, hf', hg'])
  refine ⟨by rw [Category.assoc, hf', hf], g' ≫ g, by rw [Category.assoc, hg, hg'],
    ⟨homotopyOfCylinder L l₀ l₁, hL.trans ?_⟩, homotopyOfCylinder M m₀ m₁, hM.trans ?_⟩
  · simp only [Category.assoc, hg, hg', hf', hf]
  · simp only [Category.assoc, hg, hg', hf', hf]

end ComplementaryLemmas
