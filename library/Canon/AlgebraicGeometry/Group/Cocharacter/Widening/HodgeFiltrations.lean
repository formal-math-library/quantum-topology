import Canon.AlgebraicGeometry.Group.Cocharacter

namespace AlgebraicTorus.SplitTorusRep.descendingFiltration.WideningProbe

open AlgebraicTorus

/-- The regular `𝔾_m`-module `ℚ[ℤ]` over `ℚ`: the coaction is the comultiplication
`z^n ↦ z^n ⊗ z^n`, so `ℚ[ℤ]` is the sum of one line of weight `n` for each `n ∈ ℤ`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-con-filtration-on-repc-g-induced-by-the-hodge-cocharacter. -/
noncomputable def regularRep : SplitTorusRep ℚ ℤ (AddMonoidAlgebra ℚ ℤ) where
  coaction := Coalgebra.comul
  counit_comp := by
    rw [Coalgebra.rTensor_counit_comp_comul]
    exact LinearMap.ext fun v => by simp
  coassoc := Coalgebra.coassoc

/-- The monomial `z^n` spans a line of weight `n` in the regular module.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.

Catalogue: nt-con-filtration-on-repc-g-induced-by-the-hodge-cocharacter. -/
theorem single_mem_weightSpace (n : ℤ) :
    AddMonoidAlgebra.single n (1 : ℚ) ∈ regularRep.weightSpace n := by
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  show Coalgebra.comul (AddMonoidAlgebra.single n (1 : ℚ)) = _
  rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
  rfl

/-- Over `ℚ`, where `-1` is not a square (so `ℚ` is not `ℂ`), the regular `𝔾_m`-module `ℚ[ℤ]`
is not finite-dimensional, and for every `p ∈ ℤ` the monomial `z^{-p}` (type `p`) lies both in
the Hodge filtration `Fil^p(µ)` and in the opposite filtration `Fil_p(µ)`: no step of either is
zero.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-con-filtration-on-repc-g-induced-by-the-hodge-cocharacter. -/
theorem regular_over_rat :
    (¬ ∃ x : ℚ, x * x = -1) ∧ ¬ Module.Finite ℚ (AddMonoidAlgebra ℚ ℤ) ∧
      ∀ p : ℤ, AddMonoidAlgebra.single (-p) (1 : ℚ) ∈ regularRep.descendingFiltration p ∧
        AddMonoidAlgebra.single (-p) (1 : ℚ) ∈ regularRep.ascendingFiltration p ∧
          regularRep.descendingFiltration p ≠ ⊥ ∧ regularRep.ascendingFiltration p ≠ ⊥ := by
  have hdesc : ∀ p : ℤ,
      AddMonoidAlgebra.single (-p) (1 : ℚ) ∈ regularRep.descendingFiltration p := fun p => by
    unfold descendingFiltration
    exact (le_iSup₂_of_le (f := fun (n : ℤ) (_ : n ≤ -p) => regularRep.weightSpace n) (-p)
      (le_refl (-p)) le_rfl) (single_mem_weightSpace (-p))
  have hasc : ∀ p : ℤ,
      AddMonoidAlgebra.single (-p) (1 : ℚ) ∈ regularRep.ascendingFiltration p := fun p =>
    (le_iSup₂_of_le (-p) le_rfl le_rfl : regularRep.weightSpace (-p) ≤ _)
      (single_mem_weightSpace (-p))
  have hne : ∀ (p : ℤ) (F : Submodule ℚ (AddMonoidAlgebra ℚ ℤ)),
      AddMonoidAlgebra.single (-p) (1 : ℚ) ∈ F → F ≠ ⊥ := fun p F h hbot => by
    rw [hbot, Submodule.mem_bot] at h
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h)
  refine ⟨fun ⟨x, hx⟩ => by nlinarith [mul_self_nonneg x], fun h => ?_,
    fun p => ⟨hdesc p, hasc p, hne p _ (hdesc p), hne p _ (hasc p)⟩⟩
  have : Module.Finite ℚ (ℤ →₀ ℚ) :=
    Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv ℚ)
  exact Infinite.not_finite
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℤ)))

end AlgebraicTorus.SplitTorusRep.descendingFiltration.WideningProbe
