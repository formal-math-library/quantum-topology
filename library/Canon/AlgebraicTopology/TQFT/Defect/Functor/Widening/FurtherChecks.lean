import Canon.AlgebraicTopology.TQFT.Defect.Functor

open CategoryTheory Limits AlgebraicTopology

/-- `χ(pt) = 1` for `singularEulerChar` of `Canon.AlgebraicTopology.TQFT.Defect.Functor`:
`H₀(pt; ℚ) = ℚ` and `H_k(pt; ℚ) = 0` for `k ≠ 0`.
Catalogue: qt-def-euler-characteristic-closed-tqft-z. -/
theorem singularEulerChar_punit : singularEulerChar PUnit.{1} = 1 := by
  have hz : ∀ k ≠ 0, Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of PUnit.{1})) = 0 := fun k hk => by
    have := ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ) k
        (ModuleCat.of ℚ ℚ) (TopCat.of PUnit.{1}) hk)
    exact Module.finrank_zero_of_subsingleton
  rw [singularEulerChar, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun k hk => hz k (by simpa using hk)),
    Finset.sum_singleton]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, pow_zero, Units.val_one, one_mul]
  rw [LinearEquiv.finrank_eq
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      (TopCat.of PUnit.{1})).toLinearEquiv, LinearEquiv.finrank_eq
    (coproductUniqueIso (fun _ : TopCat.of PUnit.{1} => ModuleCat.of ℚ ℚ)).toLinearEquiv,
    ModuleCat.of, Module.finrank_self, Nat.cast_one]

/-- `χ(∅) = 0` for `singularEulerChar` of `Canon.AlgebraicTopology.TQFT.Defect.Functor`:
every `H_k(∅; ℚ)` is `0`.
Catalogue: qt-def-euler-characteristic-closed-tqft-z. -/
theorem singularEulerChar_pempty : singularEulerChar PEmpty.{1} = 0 := by
  have hz : ∀ k, Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of PEmpty.{1})) = 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h : IsZero (∐ fun _ : TopCat.of PEmpty.{1} => ModuleCat.of ℚ ℚ : ModuleCat.{0} ℚ) :=
        (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => isEmptyElim i)
      have := ModuleCat.isZero_iff_subsingleton.1 h
      rw [LinearEquiv.finrank_eq
        (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ)
          (ModuleCat.of ℚ ℚ) (TopCat.of PEmpty.{1})).toLinearEquiv]
      exact Module.finrank_zero_of_subsingleton
    · have := ModuleCat.isZero_iff_subsingleton.1
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ) k
          (ModuleCat.of ℚ ℚ) (TopCat.of PEmpty.{1}) hk.ne')
      exact Module.finrank_zero_of_subsingleton
  rw [singularEulerChar, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ ∅
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun k _ => hz k), Finset.sum_empty]
