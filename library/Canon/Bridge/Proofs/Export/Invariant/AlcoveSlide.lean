/-
The colour of the alcove of a level and handle slides.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval
import Canon.Export.Invariant.AlcoveColour

/-!
# The colour of the alcove of a level allows handle slides

The coefficients of the colour of the alcove are the quantum dimensions of any module with the
weights of the level, so the colour is that of the level, a strong Kirby colour; and another
component may be slid over a component of this colour, whatever the others carry.

## Main statements

* `Export.alcoveColour_eq_colour`
* `Export.isStrongKirbyColor_alcoveColour_param`
* `Export.isSlideColour_alcoveColour`
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie

namespace Export

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

/-- A homomorphism of fields on `ℚ(X)` is the substitution of the image of the variable. -/
theorem ringHom_eq_eval {K : Type} [Field K] [Algebra ℚ K] (φ : RatFunc ℚ →+* K)
    (x : RatFunc ℚ) : φ x = RatFunc.eval (algebraMap ℚ K) (φ RatFunc.X) x := by
  have h : φ.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      Polynomial.eval₂RingHom (algebraMap ℚ K) (φ RatFunc.X) :=
    Polynomial.ringHom_ext (fun r => by simp [map_ratCast]) (by simp)
  conv_lhs => rw [← RatFunc.num_div_denom x, map_div₀]
  exact congrArg₂ (· / ·) (RingHom.congr_fun h _) (RingHom.congr_fun h _)

/-- The colour of the alcove is the colour of the level of every module with these weights. -/
theorem alcoveColour_eq_colour (hC : C.IsSimple)
    (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hlev : C.levelWeights k ⊆ Set.range col) :
    alcoveColour C k = IsLevelValue.colour C k ⊤ ρ col := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = C.index := ⟨_, Int.toNat_of_nonneg (C.index_pos hC.1).le⟩
  obtain ⟨φ, hφ⟩ := exists_ringHom_X_zpow (d := D) (by have := C.index_pos hC.1; omega)
  have hv : φ RatFunc.X = ((ratParam ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    rw [hφ, hD, Units.val_zpow_eq_zpow_val]
    rfl
  funext μ
  rw [alcoveColour, IsLevelValue.colour]
  by_cases h : μ ∈ C.levelWeights k
  · rw [if_pos h, if_pos ⟨h, AddSubgroup.mem_top _⟩,
      quantumDim_eq_map_quantumDimension C ratParam ρ hC not_isOfFinOrder_ratFuncX hρ (hlev h) hv,
      ringHom_eq_eval φ, hv]
  · rw [if_neg h, if_neg fun h' => h h'.1]

/-- The colour of the alcove vanishes exactly outside the weights of the level. -/
theorem support_alcoveColour (hC : C.IsSimple) (k : ℕ) :
    Function.support (alcoveColour C k) = C.levelWeights k := by
  have hfin := C.finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC.1
    (QuantumInvariant.pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  have hlev : C.levelWeights k ⊆ Set.range col := fun μ hμ =>
    (hcol μ).1 (hfin.mem_toFinset.2 hμ)
  rw [alcoveColour_eq_colour hC hρ hlev, support_colour hC hρ hlev]

/-- **The colour of the alcove is a strong Kirby colour at the root of the level.** -/
theorem isStrongKirbyColor_alcoveColour_param (hC : C.IsSimple) (k : ℕ) :
    IsStrongKirbyColor C (IsLevelValue.param C k) (alcoveColour C k) := by
  have hfin := C.finite_levelWeights ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ k
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC.1
    (QuantumInvariant.pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX)
    hfin.toFinset fun μ hμ => (hfin.mem_toFinset.1 hμ).2.2.1
  have hlev : C.levelWeights k ⊆ Set.range col := fun μ hμ =>
    (hcol μ).1 (hfin.mem_toFinset.2 hμ)
  rw [alcoveColour_eq_colour hC hρ hlev]
  exact isStrongKirbyColor_levelColour hC hρ hlev

/-- **The colour of the alcove allows handle slides, whatever the other components carry.** -/
theorem isSlideColour_alcoveColour (hC : C.IsSimple) (k : ℕ) :
    IsSlideColour C (IsLevelValue.param C k) (alcoveColour C k) := by
  intro N ρ col w₀ hρ hw₀ hsupp n n' m m' w w' L L' e e' hcl hcl' f i j κ hat hco hκ
  rw [support_alcoveColour hC] at hsupp
  rw [alcoveColour_eq_colour hC hρ hsupp, param_eq_shiftedLevelRoot hC]
  choose! g hg using fun c (hc : c ≠ j) => exists_weight_eq hρ hw₀ (hκ c hc)
  obtain ⟨A, B, a, q, hAB, hX, hY⟩ := exists_isLinkColourValue_slide hρ hw₀ hC.2.2
    (colourMatches_alcoveColour hC hρ hsupp hρ hw₀ hsupp) hcl hcl' hat hco κ g hg hκ
  exact isLinkColourValue_alcoveColour_slide (C.isNormalisedSimple_toOther hC) hAB _
    (by simp) hX hY

end Export

end
