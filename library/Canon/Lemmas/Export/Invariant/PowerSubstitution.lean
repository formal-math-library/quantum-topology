/-
The substitution of a power of the variable into rational functions over the rational numbers.
-/
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval

/-!
# Rational functions of a power of the variable

## Main statements

* `Export.exists_ringHom_eval_ratParam`: the substitution `v ↦ X ^ D` from `ℚ(v)` to `ℂ(X)`, for
  a positive integer `D`, is a homomorphism of rings.
-/

noncomputable section

open QuantumGroup QuantumInvariant WRT.Lie

namespace Export

/-- The substitution of `X ^ D`, for `D > 0`, into rational functions with rational coefficients is
a homomorphism of rings: no denominator vanishes at `X ^ D`. -/
theorem exists_ringHom_eval_ratParam {D : ℤ} (hD : 0 < D) :
    ∃ φ : RatFunc ℚ →+* RatFunc ℂ, φ RatFunc.X = RatFunc.X ^ D ∧
      ∀ x, RatFunc.eval (algebraMap ℚ (RatFunc ℂ)) ((ratParam ^ D : (RatFunc ℂ)ˣ) : RatFunc ℂ) x =
        φ x := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hD.le
  obtain ⟨φ, hφ⟩ := exists_ringHom_X_zpow (Int.natCast_pos.1 hD)
  refine ⟨φ, hφ, fun x => ?_⟩
  have h : Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℂ))
      ((ratParam ^ (d : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
      φ.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply, RatFunc.algebraMap_X,
      hφ, Units.val_zpow_eq_zpow_val]
    rfl
  have h' := fun p => RingHom.congr_fun h p
  simp only [Polynomial.coe_eval₂RingHom, RingHom.comp_apply] at h'
  rw [RatFunc.eval, h', h', ← map_div₀, RatFunc.num_div_denom]

end Export

end
