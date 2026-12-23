import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic

namespace Minkowski

open Matrix

/-- The Lorentz group `O_{1,n-1}` and the isometries of the Minkowski form `q` are in bijection:
there is an equivalence `e : lorentzGroup n ≃ QuadraticMap.IsometryEquiv (form n) (form n)`
under which each `A` acts on `ℝ^{1,n-1}` as its matrix, `e A v = A v`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.1.1, p. 107.
Catalogue: qt-def-poincar-group. -/
theorem exists_lorentzGroup_equiv_isometryEquiv (n : ℕ) :
    ∃ e : lorentzGroup n ≃ QuadraticMap.IsometryEquiv (form n) (form n),
      ∀ (A : lorentzGroup n) (v : Space n),
        e A v = ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by
  refine ⟨
    { toFun := fun A =>
        { toFun := fun v => ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
          invFun := fun v => (((A : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v
          map_add' := mulVec_add _
          map_smul' := fun c v => mulVec_smul _ c v
          left_inv := fun v => by
            simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
          right_inv := fun v => by
            simp only [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
          map_app' := fun v => A.2 v }
      invFun := fun e =>
        ⟨⟨LinearMap.toMatrix' (e.toLinearEquiv : Space n →ₗ[ℝ] Space n),
          LinearMap.toMatrix' (e.toLinearEquiv.symm : Space n →ₗ[ℝ] Space n),
          by
            rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
            congr 1
            ext v
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
              LinearMap.id_apply],
          by
            rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
            congr 1
            ext v
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
              LinearMap.id_apply]⟩,
          fun v => by
            change form n (LinearMap.toMatrix' (e.toLinearEquiv : Space n →ₗ[ℝ] Space n) *ᵥ v) =
              form n v
            rw [LinearMap.toMatrix'_mulVec]
            exact e.map_app' v⟩
      left_inv := fun A => by
        refine Subtype.ext (Units.ext ?_)
        ext i j
        simp [LinearMap.toMatrix'_apply]
      right_inv := fun e => by
        refine DFunLike.ext _ _ fun v => ?_
        change LinearMap.toMatrix' (e.toLinearEquiv : Space n →ₗ[ℝ] Space n) *ᵥ v = e v
        rw [LinearMap.toMatrix'_mulVec]
        rfl },
    fun _ _ => rfl⟩

end Minkowski
