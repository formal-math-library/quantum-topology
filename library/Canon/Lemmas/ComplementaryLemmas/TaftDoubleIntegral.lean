import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.TaftDoubleRibbon
import Canon.Lemmas.Hopf.ThreeModular
import Canon.Lemmas.Hopf.TwistForm

/-!
# The left integral of the double of the Taft algebra

A left integral `σ` on a 3-modular Hopf algebra has `σ (x y) = σ (y S² x)`.  If also
`σ (x y) = σ (S² y x)`, then `S⁴` is the identity.  On the double of the Taft algebra of a primitive
cube root of unity, which is 3-modular, it is not.
-/

namespace ComplementaryLemmas.TaftDoubleIntegral

open HopfAlgebra Hopf TensorProduct

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- A factorizable Hopf algebra with `S⁶ = id` and `G³ = 1`, for `G = u S(u)⁻¹`, is 3-modular with
some balancing element, and it has a nonzero left integral `σ` with `σ (x y) = σ (y S² x)`. -/
theorem exists_isThreeModular {R : A ⊗[k] A} (hU : IsUniversalRMatrix k R)
    (hF : IsFactorizable k R)
    (h3 : (drinfeldElement k R * Ring.inverse (antipode k (drinfeldElement k R))) ^ 3 = 1)
    (hS : ∀ x : A, (antipode k)^[6] x = x) :
    ∃ (κ : A) (σ : A →ₗ[k] k), IsThreeModular k R κ ∧ σ ≠ 0 ∧ IsLeftIntegralOn k σ ∧
      ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x)) := by
  obtain ⟨⟨h1, h2, h5, h6, h7, h8⟩, -, -⟩ := hU.mul_drinfeldElement_conditions rfl rfl h3 hS
  have hv : IsRibbonElement k R (drinfeldElement k R *
      Ring.inverse (antipode k (drinfeldElement k R)) * drinfeldElement k R) :=
    ⟨hU, h1, h2, h5, h6, h7, h8⟩
  obtain ⟨σ, hσ0, hσ⟩ := exists_isLeftIntegralOn_ne_zero k A
  have hc := (hv.isAdInvariant_of_isLeftIntegralOn hF hσ).apply_mul_comm
  exact ⟨_, σ, IsThreeModular.of_leftIntegral hU hv.isPivotalElem_balancingElement
    hv.balancingElement_mul_self_mul_antipode (hF.surjective_contractSnd_mul_comm _)
    ⟨σ, hσ, hc, hF.lid_rTensor_mul_comm_ne_zero hσ0⟩, hσ0, hσ, hc⟩

/-- If a nonzero left integral `σ` satisfies both `σ (x y) = σ (y S² x)` and
`σ (x y) = σ (S² y x)`, then `S⁴` is the identity. -/
theorem antipode_four_eq {σ : A →ₗ[k] k} (hσ0 : σ ≠ 0) (hσ : IsLeftIntegralOn k σ)
    (h : ∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x)))
    (h' : ∀ x y : A, σ (x * y) = σ (antipode k (antipode k y) * x)) (y : A) :
    antipode k (antipode k (antipode k (antipode k y))) = y := by
  have hr : IsRightIntegralOn k (σ ∘ₗ antipode k) := isRightIntegralOn_comp_antipode_iff.mpr hσ
  have hr0 : σ ∘ₗ antipode k ≠ 0 := fun h0 => hσ0 <| LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := (antipode_bijective k A).surjective x
    exact LinearMap.congr_fun h0 z
  refine (mulLeft_apply_bijective hr0 hr).1 (LinearMap.ext fun b => ?_)
  show σ (antipode k (antipode k (antipode k (antipode k (antipode k y))) * b)) =
    σ (antipode k (y * b))
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib]
  exact ((h' _ _).trans (h _ _)).symm

/-- The double of the Taft algebra of a primitive cube root of unity is 3-modular, and it has a left
integral `σ` for which `σ (x y) = σ (S² y x)` fails for some `x` and `y`. -/
theorem exists_leftIntegral_double (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}) (hζ : (ζ : k) ≠ 1) :
    ∃ (κ : DrinfeldDouble k (Taft ζ)) (σ : DrinfeldDouble k (Taft ζ) →ₗ[k] k),
      IsThreeModular k (DrinfeldDouble.rMatrix k (Taft ζ)) κ ∧ IsLeftIntegralOn k σ ∧
        ∃ x y, σ (x * y) ≠ σ (antipode k (antipode k y) * x) := by
  have hU := DrinfeldDouble.isUniversalRMatrix_rMatrix k (Taft ζ)
  obtain ⟨κ, σ, hκ, hσ0, hσ, hc⟩ := exists_isThreeModular hU
    (DrinfeldDouble.isFactorizable_rMatrix k (Taft ζ))
    (Taft.double_pow_three_eq_one_of_isGroupLikeElem hζ
      hU.isGroupLikeElem_drinfeldElement_mul_inverse_antipode)
    (Taft.antipode_iterate_six_double ζ)
  refine ⟨κ, σ, hκ, hσ, ?_⟩
  by_contra! h
  have h4 := antipode_four_eq hσ0 hσ hc h
  refine Taft.antipode_antipode_inr_x_ne (ζ := ζ) hζ ?_
  have h6 := Taft.antipode_iterate_six_double ζ (DrinfeldDouble.inr k (Taft ζ) (Taft.x ζ))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h4] at h6 ⊢
  exact h6

end ComplementaryLemmas.TaftDoubleIntegral
