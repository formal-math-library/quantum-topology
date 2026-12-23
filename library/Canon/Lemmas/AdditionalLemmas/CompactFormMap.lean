import Canon.Lie.CompactForm

/-!
# Compact forms in another matrix algebra

An isomorphism of matrix algebras, such as the conjugation by an invertible matrix, carries a simply
connected compact form of a Lie algebra to another one of the same Lie algebra. Its matrices need not
be unitary, even if those of the first one are.

* `AdditionalLemmas.CompactForm.isSimplyConnectedCompactForm_map`
-/

open LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace AdditionalLemmas.CompactForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- An isomorphism of matrix algebras takes the Lie algebra of a group to that of its image. -/
theorem lieAlgebra_map (c : Matrix n n ℂ ≃ₐ[ℂ] Matrix m m ℂ) (G : Submonoid (Matrix n n ℂ)) :
    Gauge.lieAlgebra (G.map c) = c '' Gauge.lieAlgebra G := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hexp : ∀ (t : ℝ) (X : Matrix n n ℂ),
      NormedSpace.exp (t • c X) = c (NormedSpace.exp (t • X)) := fun t X => by
    rw [NormedSpace.map_exp c c.toLinearMap.continuous_of_finiteDimensional, ← Complex.coe_smul,
      ← Complex.coe_smul, map_smul]
  ext Y
  obtain ⟨X, rfl⟩ := c.surjective Y
  simp only [Gauge.lieAlgebra, Set.mem_ofPred_eq, hexp, Submonoid.mem_map,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, Set.mem_image]

/-- **Compact forms in another matrix algebra.** If `G` is a simply connected compact form of a Lie
algebra through `φ`, then so is its image under an isomorphism `c` of matrix algebras, through
`c ∘ φ`. -/
theorem isSimplyConnectedCompactForm_map {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm G φ) (c : Matrix n n ℂ ≃ₐ[ℂ] Matrix m m ℂ) :
    IsSimplyConnectedCompactForm (G.map c) (c.toLinearMap ∘ₗ φ) where
  isUnit := by
    rintro _ ⟨g, hg, rfl⟩
    exact (hG.isUnit g hg).map c
  isCompact := hG.isCompact.image c.toLinearMap.continuous_of_finiteDimensional
  simplyConnectedSpace := by
    have := hG.simplyConnectedSpace
    let e : G ≃ₜ (G.map c) :=
      (c.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph).image (G : Set (Matrix n n ℂ))
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  map_lie := fun x y => by simp [hG.map_lie]
  injective := c.injective.comp hG.injective
  range_eq := by
    rw [LinearMap.range_comp, hG.range_eq, lieAlgebra_map, Submodule.map_span]
    rfl

end AdditionalLemmas.CompactForm
