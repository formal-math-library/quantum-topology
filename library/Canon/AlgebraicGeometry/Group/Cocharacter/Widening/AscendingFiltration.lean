import Canon.AlgebraicGeometry.Group.Cocharacter

namespace AlgebraicTorus.SplitTorusRep.ascendingFiltration.WideningProbe

open AlgebraicTorus

/-- The regular `𝔾_m`-module `ℚ[ℤ]` over `ℚ`: the coaction is the comultiplication
`z^n ↦ z^n ⊗ z^n`, and `z^n` lies in weight `n` for each `n ∈ ℤ`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.4, unnumbered (statement continues onto the next page), p. 30.

Catalogue: nt-def-filtration-associated-to-a-cocharacter. -/
noncomputable def regularRep : SplitTorusRep ℚ ℤ (AddMonoidAlgebra ℚ ℤ) where
  coaction := Coalgebra.comul
  counit_comp := by
    rw [Coalgebra.rTensor_counit_comp_comul]
    exact LinearMap.ext fun v => by simp
  coassoc := Coalgebra.coassoc

/-- The monomial `z^n` spans a line of weight `n` in the regular module.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.4, unnumbered (statement continues onto the next page), p. 30.

Catalogue: nt-def-filtration-associated-to-a-cocharacter. -/
theorem single_mem_weightSpace (n : ℤ) :
    AddMonoidAlgebra.single n (1 : ℚ) ∈ regularRep.weightSpace n := by
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  show Coalgebra.comul (AddMonoidAlgebra.single n (1 : ℚ)) = _
  rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
  rfl

/-- Over `ℚ`, where `-1` is not a square (so `ℚ` is not `Q̄p`), the regular `𝔾_m`-module `ℚ[ℤ]`
is not finite-dimensional, and its ascending filtration contains `z^{-m}` in `Fil_m(µ)` for every
`m ∈ ℤ`: every step of `Fil_•(µ)` is nonzero.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.4, unnumbered (statement continues onto the next page), p. 30.
Catalogue: nt-def-filtration-associated-to-a-cocharacter. -/
theorem regular_over_rat :
    (¬ ∃ x : ℚ, x * x = -1) ∧ ¬ Module.Finite ℚ (AddMonoidAlgebra ℚ ℤ) ∧
      ∀ m : ℤ, AddMonoidAlgebra.single (-m) (1 : ℚ) ∈ regularRep.ascendingFiltration m ∧
        regularRep.ascendingFiltration m ≠ ⊥ := by
  have hmem : ∀ m : ℤ,
      AddMonoidAlgebra.single (-m) (1 : ℚ) ∈ regularRep.ascendingFiltration m := fun m =>
    (le_iSup₂_of_le (-m) le_rfl le_rfl : regularRep.weightSpace (-m) ≤ _)
      (single_mem_weightSpace (-m))
  refine ⟨fun ⟨x, hx⟩ => by nlinarith [mul_self_nonneg x], fun h => ?_, fun m => ⟨hmem m, ?_⟩⟩
  · have : Module.Finite ℚ (ℤ →₀ ℚ) :=
      Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv ℚ)
    exact Infinite.not_finite
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℤ)))
  · intro hbot
    have h0 := hmem m
    rw [hbot, Submodule.mem_bot] at h0
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h0)

end AlgebraicTorus.SplitTorusRep.ascendingFiltration.WideningProbe
