/-
The endomorphism of `ℚ(r, v)` that inverts the first variable.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters

/-!
# Inverting the first parameter

## Main results

* `EllipticHall.FixedPoint.exists_ringHom_inv_first`: `ℚ(r, v)` maps to itself by `r ↦ r⁻¹`,
  `v ↦ v`.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial DAHA.TypeA

/-- The field of rational functions in `r`, `v` maps to itself by `r ↦ r⁻¹`, `v ↦ v`. -/
theorem exists_ringHom_inv_first {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) :
    ∃ f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* FractionRing (MvPolynomial (Fin 2) ℚ),
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) =
          ((r⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
            FractionRing (MvPolynomial (Fin 2) ℚ)) ∧
        f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = v := by
  set φ : MvPolynomial (Fin 2) ℚ →+* FractionRing (MvPolynomial (Fin 2) ℚ) :=
    eval₂Hom ((algebraMap (MvPolynomial (Fin 2) ℚ) _).comp C)
      ![((r⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
          FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ))]
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun p hp => by
    ext d
    rw [coeff_zero]
    by_contra hd
    refine hd (eq_zero_of_sum_variables_eq_zero hr hv
      (E := fun d : Fin 2 →₀ ℕ => (-(d 0 : ℤ), (d 1 : ℤ))) (s := p.support)
      (c := fun d => coeff d p) (fun a _ b _ hab => ?_) ?_ d (mem_support_iff.2 hd))
    · obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hab
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · rw [← hp]
      simp only [φ, coe_eval₂Hom, eval₂_eq']
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Fin.prod_univ_two, inv_pow,
        eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ)
          (FractionRing (MvPolynomial (Fin 2) ℚ))).comp C) (coeff a p)]
  exact ⟨IsFractionRing.lift hφ, by simp [IsFractionRing.lift_algebraMap, φ],
    by simp [IsFractionRing.lift_algebraMap, φ]⟩

end EllipticHall.FixedPoint

end
