/-
The torus knot of type (4, 3) against the conjecture of Berest and Samuelson at every parameter off
the unit circle or transcendental.
-/
import Canon.Lemmas.Disproofs.SkeinDeformation.ComplexEndomorphism
import Canon.Lemmas.Disproofs.SkeinDeformation.Proofs.TorusKnotLimits
import Canon.Lemmas.Skein.KnotPairing.CoeffChange
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Refutation

/-!
# The counterexample at a general parameter

The conjecture says that the operator `T₀` of the deformed double affine Hecke algebra keeps the
nonsymmetric skein module of every knot. For the torus knot of type `(4, 3)` this, as we formalise it, fails in Lean at `t₁ = 1`
and every `t₂ ≠ ±1`, for every `A = q` in the open unit disc and for every transcendental `A`. So
the failure at one number is no accident: the conjecture, as we formalise it, fails in Lean for generic `q`.

## Main results

* `Disproofs.denominator_smul_ne`: the skein that `T₀` would need does not exist.
* `Disproofs.not_preserves_affineHeckeOperator`: `T₀` does not keep the module.
* `Disproofs.not_daha_deformation_knot43`: the conjecture, as we formalise it, fails in Lean for this knot.
-/

open Skein Skein.QuantumTorus Polynomial ConjectureProofs.DAHA DAHA.RankOne

noncomputable section

namespace Disproofs

variable {A : ℂˣ}
  {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}

/-- In the open unit disc the skein that `T₀` would need does not exist: a certain sum of curves of
the boundary torus is no multiple of `(A + A⁻¹) ^ 2 - μ ^ 2`, for the meridian `μ`. -/
theorem denominator_smul_ne_of_norm_lt_one (hρ : IsKnotPeripheralAction knot43 A ρ)
    (hA1 : ‖(A : ℂ)‖ < 1) (u : KnotSkeinModule knot43 ℂ A) :
    ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (threaded A detForm (1, 0)) (ρ (threaded A detForm (1, 0)) u) ≠
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (threaded A detForm (1, 0)) (KnotSkeinModule.empty knot43 ℂ A) +
        (A : ℂ) ^ 2 • ρ (threaded A detForm (1, 1)) (KnotSkeinModule.empty knot43 ℂ A) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 •
          ρ (threaded A detForm (1, -1)) (KnotSkeinModule.empty knot43 ℂ A) := by
  intro hu
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  set φ : SphereSkeinModule ℂ A →ₗ[ℂ] ℂ := e.toLinearMap
  obtain ⟨k, hJv, hexp⟩ := exists_hasExpansion_colourValue φ hρ hA1 he
  have hempty : KnotSkeinModule.empty knot43 ℂ A = torusKnotSkein A 0 0 := by
    rw [torusKnotSkein, show (![0, 0] : Fin 2 → ℕ) = fun _ => 0 by funext i; fin_cases i <;> rfl,
      cable_zero]
    rfl
  rw [hempty] at hu
  set x := torusKnotSkein A 0 0
  obtain ⟨HJ, hJ⟩ := hexp x
  obtain ⟨HG, hG⟩ := hexp u
  set μ : symmetricSubalgebra A detForm := threaded A detForm (1, 0)
  set lon : symmetricSubalgebra A detForm := threaded A detForm (0, 1)
  set d : ℂ := (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hd
  have hflip : threaded A detForm (-1, 1) = threaded A detForm (1, -1) :=
    Subtype.ext (by rw [coe_threaded, coe_threaded]; simp [add_comm])
  have e1 : μ * lon =
      (A : ℂ) • threaded A detForm (1, 1) + ((A⁻¹ : ℂˣ) : ℂ) • threaded A detForm (1, -1) := by
    rw [threaded_mul_threaded]
    simp [detForm]
  have e2 : lon * μ =
      ((A⁻¹ : ℂˣ) : ℂ) • threaded A detForm (1, 1) + (A : ℂ) • threaded A detForm (1, -1) := by
    rw [threaded_mul_threaded, show ((0 : ℤ), (1 : ℤ)) - (1, 0) = (-1, 1) from rfl, hflip]
    simp [detForm]
  have eT : d • ((A : ℂ) ^ 2 • threaded A detForm (1, 1) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • threaded A detForm (1, -1)) =
      ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • (μ * lon) -
        ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • (lon * μ) := by
    rw [e1, e2]
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    generalize ((A⁻¹ : ℂˣ) : ℂ) = B at hd h1 ⊢
    match_scalars
    · rw [hd]; linear_combination -((A : ℂ) * B + B ^ 2) * h1
    · rw [hd]; linear_combination -((A : ℂ) * B + (A : ℂ) ^ 2) * h1
  have eTx : d • ((A : ℂ) ^ 2 • ρ (threaded A detForm (1, 1)) x -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (threaded A detForm (1, -1)) x) =
      ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • ρ μ (ρ lon x) -
        ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • ρ lon (ρ μ x) := by
    simpa using congrArg (fun a => ρ a x) eT
  have hu' : d • ((((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2) • u - ρ μ (ρ μ u)) =
      (d * (((A⁻¹ : ℂˣ) : ℂ) - A)) • ρ μ x +
        (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • ρ μ (ρ lon x) -
          ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • ρ lon (ρ μ x)) := by
    have h1 : ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 = (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2 := by
      have : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
      linear_combination 2 * this
    rw [h1, hu, mul_smul, ← eTx]
    simp only [smul_sub, smul_add, add_sub_assoc]
  have heq : ∀ n : ℕ,
      let l := fun j : ℕ => -(((A ^ (2 * j) : ℂˣ) : ℂ) + (((A ^ (2 * j))⁻¹ : ℂˣ) : ℂ))
      d * (((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) ^ 2 - l (n + 1) ^ 2) * colourValue A φ ρ u (n + 1) =
        d * (((A⁻¹ : ℂˣ) : ℂ) - A) * l (n + 1) * colourValue A φ ρ x (n + 1) +
          ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) * l (n + 1) *
            (colourValue A φ ρ x (n + 2) + colourValue A φ ρ x n) -
          ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) *
            (l (n + 2) * colourValue A φ ρ x (n + 2) + l n * colourValue A φ ρ x n) := by
    intro n l
    have h := congrArg (fun v => colourValue A φ ρ v (n + 1)) hu'
    have hlin : ∀ (a : ℂ) v, colourValue A φ ρ (a • v) (n + 1) = a * colourValue A φ ρ v (n + 1) :=
      fun a v => by simp [colourValue]
    have hadd : ∀ v w, colourValue A φ ρ (v + w) (n + 1) =
        colourValue A φ ρ v (n + 1) + colourValue A φ ρ w (n + 1) :=
      fun v w => by simp [colourValue]
    have hsub : ∀ v w, colourValue A φ ρ (v - w) (n + 1) =
        colourValue A φ ρ v (n + 1) - colourValue A φ ρ w (n + 1) :=
      fun v w => by simp [colourValue]
    simp only [hlin, hadd, hsub, colourValue_longitude φ hρ, colourValue_meridian φ hρ, μ, lon] at h
    simp only [l]
    linear_combination h
  have hc : ∀ n : ℕ, twistFactor A k (n + 1) =
      twistFactor A k n * (-(A * A ^ (2 * n))) ^ k := fun n => by
    rw [twistFactor, twistFactor, ← mul_zpow]
    congr 1
    rw [neg_eq_neg_one_mul (A * A ^ (2 * n)),
      show ((n + 1 : ℕ) : ℤ) ^ 2 - 1 = ((n : ℤ) ^ 2 - 1) + (1 + (2 * n : ℕ)) by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 by push_cast; ring,
      zpow_add, zpow_add, zpow_add, zpow_one, zpow_one, zpow_natCast]
    exact (mul_mul_mul_comm _ _ _ _)
  have hJ' : HasExpansion A (torusKnotValue A 1 1) HJ := by
    convert hJ using 1
    funext n
    rw [hJv, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine apply_one_ne_of_hasExpansion A hA1 hJ' k A A⁻¹ ?_
  exact apply_eq_of_hasExpansion hA1 (Or.inl rfl) k (twistFactor A k) hc hJ hG heq 1

/-- **The skein that `T₀` would need does not exist**, in the open unit disc and at every
transcendental parameter. -/
theorem denominator_smul_ne (hρ : IsKnotPeripheralAction knot43 A ρ)
    (hA : ‖(A : ℂ)‖ < 1 ∨ Transcendental ℚ (A : ℂ)) (u : KnotSkeinModule knot43 ℂ A) :
    ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (threaded A detForm (1, 0)) (ρ (threaded A detForm (1, 0)) u) ≠
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (threaded A detForm (1, 0)) (KnotSkeinModule.empty knot43 ℂ A) +
        (A : ℂ) ^ 2 • ρ (threaded A detForm (1, 1)) (KnotSkeinModule.empty knot43 ℂ A) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 •
          ρ (threaded A detForm (1, -1)) (KnotSkeinModule.empty knot43 ℂ A) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ →+* ℂ, ‖σ A‖ < 1 := by
    obtain h | h := hA
    · exact ⟨RingHom.id ℂ, h⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖(A : ℂ)‖
      have h0 : (0 : ℝ) < n := (norm_nonneg _).trans_lt hn
      obtain ⟨σ, hσ⟩ := exists_ringHom_apply_eq_mul h
        (c := (n : ℚ)⁻¹) (inv_ne_zero (by exact_mod_cast h0.ne'))
      refine ⟨σ, ?_⟩
      rw [hσ, norm_mul]
      push_cast
      rw [norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ h0, mul_one]
      exact hn
  intro hu
  set A' : ℂˣ := Units.map (σ : ℂ →* ℂ) A
  have hA' : σ (A : ℂ) = (A' : ℂ) := rfl
  have hAi : σ ((A⁻¹ : ℂˣ) : ℂ) = ((A'⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, hA']
  obtain ⟨T, hT, h, rfl⟩ := hρ
  obtain ⟨F, hF, hF0⟩ : ∃ F : KnotSkeinModule knot43 ℂ A →ₛₗ[σ] KnotSkeinModule knot43 ℂ A',
      (∀ v w, F (peripheralAction h ℂ A (threaded A detForm v) w) =
        peripheralAction h ℂ A' (threaded A' detForm v) (F w)) ∧
      F (KnotSkeinModule.empty knot43 ℂ A) = KnotSkeinModule.empty knot43 ℂ A' :=
    ⟨SkeinModule.coeffChange _ σ hA', coeffChange_peripheralAction_threaded σ hA' h,
      SkeinModule.coeffChange_mk _ σ hA' ∅⟩
  refine denominator_smul_ne_of_norm_lt_one (A := A') ⟨T, hT, h, rfl⟩ hσ (F u) ?_
  have e := congrArg F hu
  simp only [map_sub, map_add, map_smulₛₗ, map_pow, map_ofNat, hF, hF0, hA', hAi] at e
  exact e

/-- **`T₀` does not keep the nonsymmetric skein module** of the torus knot of type `(4, 3)`, at
`t₁ = 1` and every `t₂` other than `1` and `-1`, wherever the localisation is injective. -/
theorem not_preserves_affineHeckeOperator (hρ : IsKnotPeripheralAction knot43 A ρ)
    (hA : ‖(A : ℂ)‖ < 1 ∨ Transcendental ℚ (A : ℂ)) {t₂ : ℂˣ} (ht : t₂ ^ 2 ≠ 1)
    (hinj : Function.Injective (β := LocalizedInducedModule ρ)
      (localizationMap A (InducedModule ρ))) :
    ¬ ∃ y, affineHeckeOperator A 1 t₂ • localizationMap A (InducedModule ρ)
      (toInducedModule ρ (KnotSkeinModule.empty knot43 ℂ A)) =
        localizationMap A (InducedModule ρ) y := fun h => by
  have hκ : IsUnit ((t₂ : ℂ) - ((t₂⁻¹ : ℂˣ) : ℂ)) := isUnit_iff_ne_zero.2 fun h0 => ht <| by
    rw [sq, ← inv_eq_iff_mul_eq_one]
    exact Units.ext (sub_eq_zero.1 h0).symm
  obtain ⟨u, hu⟩ := exists_denominator_smul_eq (isNonsymmetricModule_inducedModule ρ) hinj hκ _ h
  exact denominator_smul_ne hρ hA u hu

variable (A) in
/-- **The conjecture, as we formalise it, fails in Lean for the torus knot of type `(4, 3)`** at every parameter in the open unit
disc and at every transcendental parameter: by `knot_daha_deformation_iff` what is denied here is
our formal reading of the conjecture for this knot and this `A`. -/
theorem not_daha_deformation_knot43 (hA : ‖(A : ℂ)‖ < 1 ∨ Transcendental ℚ (A : ℂ)) :
    ¬ ∀ ρ, IsKnotPeripheralAction (R := ℂ) knot43 A ρ →
      Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
      ∀ (t₁ t₂ : ℂˣ) (x : InducedModule ρ), ∃ y,
        affineHeckeOperator A t₁ t₂ • localizationMap A (InducedModule ρ) x =
          localizationMap A (InducedModule ρ) y := fun h => by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isKnotPeripheralAction knot43 ℂ A
  obtain ⟨hinj, hp⟩ := h ρ hρ
  exact not_preserves_affineHeckeOperator hρ hA (t₂ := Units.mk0 2 two_ne_zero)
    (fun e => by norm_num [Units.ext_iff] at e) hinj (hp _ _ _)

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
