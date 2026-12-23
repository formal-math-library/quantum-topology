/-
The isomorphism of the torus skein algebra with the elliptic Hall algebra is equivariant.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Equivariance of the isomorphism of Morton and Samuelson

An isomorphism `Sk(T²) ≃ E` which takes every `P_x` to a non-zero scalar times `u_x`, the scalar
depending on the greatest common divisor of `x` alone, has an inverse which commutes with the
actions of `SL₂(ℤ)`: both algebra maps agree on the generators `u_x`.

## Main results

* `SkeinStructure.normalisation_ne_zero`: `s^(-d) - s^d ≠ 0` for an indeterminate `s` and `d > 0`.
* `SkeinStructure.exists_equivariant_algEquiv`: the equivariant inverse.
-/

noncomputable section

namespace SkeinStructure

open Matrix Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type} [Field K]

/-- For `s` a variable of a field of rational functions the normalisation `s^(-d) - s^d` of the
generators is not zero. -/
theorem normalisation_ne_zero [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)) {d : ℕ}
    (hd : 0 < d) : (s : K)⁻¹ ^ d - (s : K) ^ d ≠ 0 := by
  intro h
  have h1 : (s : K) ^ (d + d) = 1 := by
    rw [pow_add]
    calc (s : K) ^ d * (s : K) ^ d = (s : K)⁻¹ ^ d * (s : K) ^ d := by rw [sub_eq_zero.1 h]
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ s.ne_zero, one_pow]
  rw [hs, ← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) K)] at h1
  have h2 := congrArg MvPolynomial.totalDegree
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K h1)
  rw [MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_one] at h2
  omega

variable (v s : Kˣ)

/-- An isomorphism onto the elliptic Hall algebra which normalises every `P_x` by a non-zero
scalar depending on `d(x)` alone has an inverse commuting with the actions of `SL₂(ℤ)`. -/
theorem exists_equivariant_algEquiv (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (c : ℕ → K) (hc : ∀ d, 0 < d → c d ≠ 0)
    (h : ∃ Φ : TorusAlgebra v s ≃ₐ[K] EllipticHall.DiagonalAlgebra s,
      ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s), IsSlopePowerSum v s x P →
        Φ P = c (Int.gcd x.1 x.2) • EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) :
    ∃ Φ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ c : K, c ≠ 0 ∧ ∀ P : TorusAlgebra v s,
        IsSlopePowerSum v s x P → Φ (EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = c • P) ∧
      ∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (e : EllipticHall.DiagonalAlgebra s),
        Φ (EllipticHall.DiagonalAlgebra.slAction s γ e) = mappingClassMap _ _ _ γ (Φ e) := by
  obtain ⟨Φ, hΦ⟩ := h
  have hd : ∀ x : ℤ × ℤ, x ≠ 0 → 0 < Int.gcd x.1 x.2 := fun x hx => Int.gcd_pos_iff.2 (by
    by_contra h
    push Not at h
    exact hx (Prod.ext h.1 h.2))
  have key : ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s), IsSlopePowerSum v s x P →
      Φ.symm (DiagonalAlgebra.u s ⟨x, hx⟩) = (c (Int.gcd x.1 x.2))⁻¹ • P := fun x hx P hP => by
    have h1 : Φ ((c (Int.gcd x.1 x.2))⁻¹ • P) = DiagonalAlgebra.u s ⟨x, hx⟩ := by
      rw [map_smul, hΦ x hx P hP, smul_smul, inv_mul_cancel₀ (hc _ (hd x hx)), one_smul]
    rw [← h1, AlgEquiv.symm_apply_apply]
  refine ⟨Φ.symm, fun x hx => ⟨_, inv_ne_zero (hc _ (hd x hx)), key x hx⟩, fun γ e => ?_⟩
  suffices heq : (Φ.symm.toAlgHom.comp (DiagonalAlgebra.slAction s γ).toAlgHom) =
      (mappingClassAlgEquiv _ _ _ γ).toAlgHom.comp Φ.symm.toAlgHom from AlgHom.congr_fun heq e
  refine RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  obtain ⟨x, hx⟩ := x
  obtain ⟨P, hP, -⟩ := SkeinStructure.existsUnique_isSlopePowerSum v s hx fun j hj _ =>
    SkeinStructure.pow_two_mul_ne_one hs j hj
  show Φ.symm (DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s ⟨x, hx⟩)) =
    mappingClassMap _ _ _ γ (Φ.symm (DiagonalAlgebra.u s ⟨x, hx⟩))
  rw [show DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s ⟨x, hx⟩) =
    DiagonalAlgebra.u s (moveIndex γ ⟨x, hx⟩) from moveHom_gen _ _ γ _]
  have hQ : IsSlopePowerSum v s (moveVec γ x) (mappingClassMap _ _ _ γ P) :=
    SkeinStructure.isSlopePowerSum_map v s hP γ
  have hg : Int.gcd (moveVec γ x).1 (moveVec γ x).2 = Int.gcd x.1 x.2 := deg_moveVec γ x
  rw [key x hx P hP, show moveIndex γ ⟨x, hx⟩ = ⟨moveVec γ x, moveVec_ne_zero γ hx⟩ from rfl,
    key _ _ _ hQ, hg, map_smul]

end SkeinStructure
