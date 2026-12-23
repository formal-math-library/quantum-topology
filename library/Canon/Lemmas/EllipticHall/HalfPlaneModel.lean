/-
The elliptic Hall algebra at q = 1/4 and t = 1/4 or 1, acting on polynomials.
-/
import Canon.Lemmas.EllipticHall.MultiplicationModel
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# A model of the elliptic Hall algebra where `α₁` vanishes

At `q = 1/4` and `t = 1/4` or `t = 1` the term `θ_z / α₁` is `([d]_s)² u_z` at `s = 2`, so the
algebra maps onto the specialised one, which acts on functions on the lattice and, with its half
plane, on polynomials.

## Main results

* `EllipticHall.exists_halfPlaneModel`: an action of the half plane with `u_(1,0)` multiplying by
  a third of the first variable, and `u_(0,1)` not fixing that variable.
* `EllipticHall.u_ne_zero_of_quarter`: no generator vanishes there.
-/

noncomputable section

namespace EllipticHall

open MvPolynomial

/-- The unit `2`. -/
abbrev twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- No power of `2` is its own inverse. -/
theorem qDiff_twoUnit_ne_zero (n : ℕ) (hn : 0 < n) : qDiff twoUnit n ≠ 0 := by
  have h : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  have h' : ((2 : ℚ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  simp only [qDiff, twoUnit, zpow_natCast, zpow_neg, Units.val_pow_eq_pow_val, Units.val_mk0,
    Units.val_inv_eq_inv_val]
  linarith

/-- At `q = 1/4` and `t = 1/4` or `1` the term `θ_z / α₁` is that of the specialised algebra. -/
theorem hallTerm_quarter {t : ℚ} (ht : t = 4⁻¹ ∨ t = 1) (z : Index) :
    hallTerm (4 : ℚ)⁻¹ t z = diagonalTerm twoUnit z := by
  have hα : alpha (4 : ℚ)⁻¹ t 1 = 0 := by rcases ht with rfl | rfl <;> norm_num [alpha]
  rw [hallTerm_of_eq _ _ hα, diagonalTerm]
  refine congrArg (fun c : ℚ => c • gen z) ?_
  set d := deg (z : ℤ × ℤ) with hd'
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos z.2).ne'
  have hA : ((4 : ℚ)⁻¹ - 1) * ∑ j ∈ Finset.range d, (4 : ℚ)⁻¹ ^ j = (4 : ℚ)⁻¹ ^ d - 1 :=
    mul_geom_sum _ _
  have hB : ((4 : ℚ) - 1) * ∑ j ∈ Finset.range d, (4 : ℚ) ^ j = (4 : ℚ) ^ d - 1 :=
    mul_geom_sum _ _
  have hr : alphaRatio (4 : ℚ)⁻¹ t d =
      (∑ j ∈ Finset.range d, (4 : ℚ)⁻¹ ^ j) * ∑ j ∈ Finset.range d, (4 : ℚ) ^ j := by
    rcases ht with rfl | rfl <;> simp [alphaRatio] <;> field_simp
  have hQ := qDiff_one_mul_qInt twoUnit d
  simp only [qDiff, twoUnit, zpow_natCast, zpow_neg, zpow_one, Units.val_pow_eq_pow_val,
    Units.val_mk0, Units.val_inv_eq_inv_val] at hQ
  have h4 : (4 : ℚ) ^ d = (2 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [inv_pow] at hA
  rw [h4] at hA hB
  rw [hr]
  have h2 : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ (show ((4 : ℚ)⁻¹ - 1) * (4 - 1) ≠ 0 by norm_num)
  calc ((4 : ℚ)⁻¹ - 1) * (4 - 1) * ((∑ j ∈ Finset.range d, (4 : ℚ)⁻¹ ^ j) *
        ∑ j ∈ Finset.range d, (4 : ℚ) ^ j)
      = ((((2 : ℚ) ^ d) ^ 2)⁻¹ - 1) * (((2 : ℚ) ^ d) ^ 2 - 1) := by rw [← hA, ← hB]; ring
    _ = -((2 : ℚ) ^ d - ((2 : ℚ) ^ d)⁻¹) ^ 2 := by field_simp; ring
    _ = _ := by rw [← hQ]; norm_num; ring

/-- The map of the algebra at these parameters onto the specialised one. -/
theorem exists_algHom_diagonal {t : ℚ} (ht : t = 4⁻¹ ∨ t = 1) :
    ∃ e : HallAlgebra (4 : ℚ)⁻¹ t →ₐ[ℚ] DiagonalAlgebra twoUnit,
      ∀ x, e (HallAlgebra.u _ _ x) = DiagonalAlgebra.u twoUnit x := by
  have key : ∀ T : Index → FreeAlgebra ℚ Index, T = diagonalTerm twoUnit →
      ∃ e : RingQuot (IsHallRelation T) →ₐ[ℚ] DiagonalAlgebra twoUnit,
        ∀ x, e (RingQuot.mkAlgHom ℚ (IsHallRelation T) (gen x)) = DiagonalAlgebra.u twoUnit x := by
    rintro T rfl
    exact ⟨AlgHom.id ℚ _, fun _ => rfl⟩
  exact key _ (funext (hallTerm_quarter ht))

/-- **No generator vanishes** at these parameters. -/
theorem u_ne_zero_of_quarter {t : ℚ} (ht : t = 4⁻¹ ∨ t = 1) (x : Index) :
    HallAlgebra.u (4 : ℚ)⁻¹ t x ≠ 0 := by
  obtain ⟨e, he⟩ := exists_algHom_diagonal ht
  obtain ⟨φ, hφ⟩ := exists_torusRepresentation twoUnit qDiff_twoUnit_ne_zero
  intro h
  have h1 := congrArg (φ.comp e) h
  rw [AlgHom.comp_apply, he, hφ, map_zero] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact qDiff_twoUnit_ne_zero _ (deg_pos x.2) (by
      simpa [torusScalar, qDiff_neg] using h2)
  · exact torusShift_ne_zero _ _ h2

/-- **The half plane acts on polynomials** at these parameters: `u_(1,0)` multiplies by a third of
the first variable and `u_(0,1)` takes that variable to a multiple other than itself. -/
theorem exists_halfPlaneModel {t : ℚ} (ht : t = 4⁻¹ ∨ t = 1)
    (S : Subalgebra ℚ (HallAlgebra (4 : ℚ)⁻¹ t))
    (hS : S ≤ Algebra.adjoin ℚ (HallAlgebra.u _ t '' {x : Index | 0 ≤ (x : ℤ × ℤ).1})) :
    ∃ ρ : S →ₐ[ℚ] Module.End ℚ (MvPolynomial ℕ ℚ),
      ∀ (x : Index) (hm : HallAlgebra.u _ t x ∈ S),
        ((x : ℤ × ℤ) = (1, 0) → ∀ f, ρ ⟨_, hm⟩ f = (3 : ℚ)⁻¹ • (X 0 * f)) ∧
        ((x : ℤ × ℤ) = (0, 1) → ρ ⟨_, hm⟩ (X 0) ≠ X 0) := by
  obtain ⟨e, he⟩ := exists_algHom_diagonal ht
  obtain ⟨σ, hσ⟩ := exists_multiplicationModel (Units.mk0 (-1 / 2 : ℚ) (by norm_num)) twoUnit
    qDiff_twoUnit_ne_zero
  have hle : S ≤ (halfPlaneGenerators twoUnit).comap e := hS.trans <| Algebra.adjoin_le <| by
    rintro _ ⟨x, hx, rfl⟩
    show e _ ∈ halfPlaneGenerators twoUnit
    rw [he]
    exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  refine ⟨σ.comp ((e.comp S.val).codRestrict _ fun a => hle a.2), fun x hm => ?_⟩
  have hx' : DiagonalAlgebra.u twoUnit x ∈ halfPlaneGenerators twoUnit := he x ▸ hle hm
  have he' : σ.comp ((e.comp S.val).codRestrict _ fun a => hle a.2) ⟨_, hm⟩ = σ ⟨_, hx'⟩ :=
    congrArg σ (Subtype.ext (he x))
  rw [he']
  refine ⟨fun h f => ?_, fun h => ?_⟩
  · rw [(hσ x (by rw [h]; decide) hx').1 h f, h]
    congr 1
    norm_num [torusScalar, qDiff, twoUnit, deg]
  · rw [(hσ x (by rw [h]) hx').2 h, h]
    intro h1
    have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h1
    norm_num [torusScalar, qDiff, twoUnit, deg, MvPolynomial.coeff_smul, MvPolynomial.coeff_X] at h2

end EllipticHall

end
