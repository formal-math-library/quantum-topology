import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Orthogonal
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# The Harish-Chandra pair of the orthogonal group

The group `O(2)` acts on `𝔤𝔩₂(ℂ)` by conjugation.
-/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.HarishChandraPair

/-- The pair `(𝔤𝔩₂, O(2))`: the group `O(2) ⊂ GL₂(ℝ)`, with the polynomials with complex
coefficients in the matrix entries as regular functions, acting on `𝔤𝔩₂(ℂ)` by conjugation; its Lie
algebra is `𝔨 = 𝔰𝔬₂(ℂ)`, and its modules are `gl2O2.GKModule V`. -/
noncomputable def gl2O2 :
    HarishChandraPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  let c := ComplementaryLemmas.RegularFunctions.orthogonalMatrix ℂ (Fin 2)
  have hc κ : c κ⁻¹ * c κ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  let ρ : Representation ℂ (Matrix.orthogonalGroup (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun κ := LinearMap.mulLeft ℂ (c κ) ∘ₗ LinearMap.mulRight ℂ (c κ⁻¹)
      map_one' := LinearMap.ext fun X => by simp
      map_mul' κ κ' := LinearMap.ext fun X => by simp [mul_assoc] }
  have hρ κ X : ρ κ X = c κ * X * c κ⁻¹ := (mul_assoc _ _ _).symm
  { regular := ComplementaryLemmas.RegularFunctions.orthogonal ℂ (Fin 2)
    Ad := MonoidHom.toHomUnits ρ
    map_lie κ x y := by
      simp only [MonoidHom.coe_toHomUnits, hρ, Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      simp only [← mul_assoc (c κ⁻¹) (c κ), hc, one_mul]
    lieAlgebra := Orthogonal.so (Fin 2) ℂ
    lieEquiv := ComplementaryLemmas.RegularFunctions.orthogonalLieEquiv ℂ (Fin 2)
    lieEquiv_adjoint κ ξ :=
      (ComplementaryLemmas.RegularFunctions.orthogonalLieEquiv_adjoint ℂ (Fin 2) κ ξ).trans (hρ κ _).symm
    exists_hasDerivative x hx := by
      obtain ⟨ℓ, hℓ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ x).mp hx)
      exact ⟨ℓ, hℓ, (ComplementaryLemmas.RegularFunctions.isAlgebraic_conj
        (ComplementaryLemmas.RegularFunctions.orthogonalEntries_map ℂ (Fin 2)) ρ hρ).hasDerivative ℓ⟩ }

end LieAlgebra.HarishChandraPair
