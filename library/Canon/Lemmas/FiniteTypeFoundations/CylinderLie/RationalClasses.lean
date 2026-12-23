import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.RationalCoefficients
import Canon.Lemmas.FundamentalGroup.EdgeLoops

/-!
# The rational classes of the meridians and the parallels

In singular homology with rational coefficients `rationalMeridian i` is the class of the loop
around handle `i` of `F_g`, and `rationalParallel i` that of the loop over it.
-/

open AlgebraicTopology

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The singular simplex `t ↦ γ(2πt)` in `F_g` of a map into three-space. -/
def curveSimplex (γ : ℝ → Space) (hc : Continuous γ) (hmem : ∀ t, γ t ∈ standardSurface g) :
    C(stdSimplex ℝ (Fin 2), standardSurface g) where
  toFun z := ⟨γ (2 * Real.pi * z 1), hmem _⟩
  continuous_toFun := (hc.comp (continuous_const.mul
    ((continuous_apply 1).comp continuous_subtype_val))).subtype_mk _

/-- With rational coefficients the class of a loop is that of its singular simplex. -/
theorem homologyIntToRat_loopHomology (γ : ℝ → Space) (hc : Continuous γ)
    (hmem : ∀ t, γ t ∈ standardSurface g) (hp : γ (2 * Real.pi) = γ 0) :
    homologyIntToRat (standardSurface g) 1 (loopHomology γ hc hmem hp) =
      cycleClass ℚ (singularChainComplexB ℚ (standardSurface g)) 1
        (singularChainComplexB.ofSimplex ℚ 1 (curveSimplex γ hc hmem)) := by
  let p : Path (⟨γ 0, hmem 0⟩ : standardSurface g) ⟨γ 0, hmem 0⟩ :=
    { toFun := fun t => ⟨γ (2 * Real.pi * (t : ℝ)), hmem _⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using hp }
  obtain ⟨hz, hcl⟩ := Hurewicz.cycleClass_single_pathSimplex p
  have hs : (singularChainLinearEquivFinsupp ℤ (standardSurface g) 1).symm
      (Finsupp.single (Hurewicz.pathSimplex p) 1) =
        singularChainComplexB.ofSimplex ℤ 1 (curveSimplex γ hc hmem) := by
    rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain, LinearEquiv.symm_apply_eq,
      singularChainLinearEquivFinsupp_singularSimplexChain]
    rfl
  have hcyc := isCycle_singularChainLinearEquivFinsupp_symm _ hz
  rw [hs] at hcyc hcl
  rw [← singularChainComplexB.changeCoeff_ofSimplex (Int.castRingHom ℚ),
    ← homologyIntToRat_cycleClass _ hcyc, hcl]
  rfl

namespace CylinderLie

/-- **The classes of the meridians and the parallels.** The identification of `H_ℚ` with the
singular homology of `F_g` with rational coefficients takes `rationalMeridian i` to the class of
the loop around handle `i`, and `rationalParallel i` to that of the loop over handle `i`. -/
theorem apply_rationalMeridian_and_rationalParallel
    (e : RationalHomology g ≃ₗ[ℚ] (singularHomologyB ℚ 1).obj (TopCat.of (standardSurface g)))
    (he : ∀ c : firstHomology (standardSurface g),
      e ((1 : ℚ) ⊗ₜ[ℤ] c) = homologyIntToRat (standardSurface g) 1 c) (i : Fin g) :
    e (rationalMeridian i) = cycleClass ℚ (singularChainComplexB ℚ (standardSurface g)) 1
        (singularChainComplexB.ofSimplex ℚ 1
          (curveSimplex (meridianPoint i) (continuous_meridianPoint i) (meridianPoint_mem i))) ∧
      e (rationalParallel i) = cycleClass ℚ (singularChainComplexB ℚ (standardSurface g)) 1
        (singularChainComplexB.ofSimplex ℚ 1
          (curveSimplex (parallelPoint i) (continuous_parallelPoint i) (parallelPoint_mem i))) :=
  ⟨(he _).trans (homologyIntToRat_loopHomology _ _ _ _),
    (he _).trans (homologyIntToRat_loopHomology _ _ _ _)⟩

end CylinderLie

end FiniteTypeFoundations

end
