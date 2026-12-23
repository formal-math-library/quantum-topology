/-
The proof of Radford's formula for the fourth power of the antipode.
-/
import Canon.Hopf.Modulus.Statements
import Canon.Lemmas.Hopf.RadfordFourth

/-!
# Radford's formula: proof

Existence and uniqueness of the distinguished group-like elements come from the uniqueness of
integrals up to scalars; the formula compares the Nakayama automorphisms of a left and of a
right integral.
-/

universe u v

open Coalgebra WithConv

namespace Hopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Radford's formula for the fourth power of the antipode, with existence and uniqueness of the
distinguished group-like elements.

Route: The page reads the formula off the Drinfeld element of the double (Proposition 8.9.5 (vi))
and the multiplication law of the double. Departure: neither is used; the formula is proved here by
Radford's comparison of Nakayama automorphisms. Integrals exist and are unique up to scalars:
`Hopf.exists_leftIntegral_ne_zero`, `Hopf.exists_leftIntegralOn_ne_zero`,
`Hopf.exists_rightIntegralOn_ne_zero`, `Hopf.leftIntegralOn_eq_smul`,
`Hopf.rightIntegralOn_eq_smul`, `Hopf.algHom_leftIntegral_mul_unique`. The distinguished
elements: `Hopf.exists_algHom_leftIntegral_mul`,
`Hopf.exists_isGroupLikeElem_lid_rTensor_comul`, `Hopf.exists_isGroupLikeElem_rid_lTensor_comul`.
The formula: `Hopf.antipode_fourth_of_leftIntegralOn`, `Hopf.antipode_fourth_of_rightIntegralOn`,
resting on `Hopf.leftIntegralOn_mul_comm` and `Hopf.rightIntegralOn_mul_comm`. -/
theorem exists_radford_antipode_iterate_four_proved :
    ∃ (α : H →ₐ[k] k) (g g' : Hˣ),
      IsDistinguishedCharacter k α ∧
      (∀ α' : H →ₐ[k] k, IsDistinguishedCharacter k α' → α' = α) ∧
      IsRightDistinguishedGroupLike k (g : H) ∧
      (∀ a : H, IsRightDistinguishedGroupLike k a → a = g) ∧
      IsLeftDistinguishedGroupLike k (g' : H) ∧
      (∀ a : H, IsLeftDistinguishedGroupLike k a → a = g') ∧
      toConv α.toLinearMap * toConv (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) = 1 ∧
      toConv (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv α.toLinearMap = 1 ∧
      ∀ h : H,
        hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) (hitLeft k α.toLinearMap h) =
            hitLeft k α.toLinearMap
              (hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k) h) ∧
          (HopfAlgebra.antipode k)^[4] h =
            g * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k α.toLinearMap h) * (↑g⁻¹ : H) ∧
          (HopfAlgebra.antipode k)^[4] h =
            (↑g'⁻¹ : H) * hitRight k (α.toLinearMap ∘ₗ HopfAlgebra.antipode k)
              (hitLeft k α.toLinearMap h) * g' := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨α, hα⟩ := exists_algHom_leftIntegral_mul hΛ0 hΛ
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨g, hg, hφg⟩ := exists_isGroupLikeElem_rid_lTensor_comul hφ0 hφ
  obtain ⟨σ, hσ0, hσ⟩ := exists_leftIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨a, ha, hσa⟩ := exists_isGroupLikeElem_lid_rTensor_comul hσ0 hσ
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra hc
    exact hφ0 (LinearMap.ext fun x => not_not.1 fun hx => hc ⟨x, hx⟩)
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ 0 := by
    by_contra hc
    exact hσ0 (LinearMap.ext fun y => not_not.1 fun hy => hc ⟨y, hy⟩)
  refine ⟨α, ⟨g, HopfAlgebra.antipode k g, hg.mul_antipode_cancel, hg.antipode_mul_cancel⟩,
    ⟨a, HopfAlgebra.antipode k a, ha.mul_antipode_cancel, ha.antipode_mul_cancel⟩,
    ⟨Λ, hΛ0, hΛ, hα⟩, ?_, ⟨hg, φ, hφ0, hφ, hφg⟩, ?_, ⟨ha, σ, hσ0, hσ, hσa⟩, ?_,
    toConv_mul_comp_antipode α, toConv_comp_antipode_mul α, fun h => ⟨?_, ?_, ?_⟩⟩
  · rintro α' ⟨Λ', hΛ'0, hΛ', hα'⟩
    exact algHom_leftIntegral_mul_unique hΛ'0 hΛ0 hΛ' hΛ hα' hα
  · rintro b ⟨-, ψ, hψ0, hψ, hψb⟩
    obtain ⟨c, rfl⟩ := rightIntegralOn_eq_smul hφ0 hφ hψ
    have hc : c ≠ 0 := fun hc => hψ0 (by rw [hc, zero_smul])
    refine smul_right_injective H (mul_ne_zero hc hx) ?_
    have h1 := hψb x
    simp only [hitLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul, hφg, smul_smul] at h1
    exact h1.symm
  · rintro b ⟨-, ψ, hψ0, hψ, hψb⟩
    obtain ⟨c, rfl⟩ := leftIntegralOn_eq_smul hσ0 hσ hψ
    have hc : c ≠ 0 := fun hc => hψ0 (by rw [hc, zero_smul])
    refine smul_right_injective H (mul_ne_zero hc hy) ?_
    have h1 := hψb y
    simp only [hitRight, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul, smul_eq_mul, hσa, smul_smul] at h1
    exact h1.symm
  · exact lid_rTensor_comul_rid_lTensor_comul _ _ h
  · exact antipode_fourth_of_rightIntegralOn hφ0 hφ hg hφg hΛ0 hΛ hα h
  · exact antipode_fourth_of_leftIntegralOn hσ0 hσ ha hσa hΛ0 hΛ hα h

end Hopf
