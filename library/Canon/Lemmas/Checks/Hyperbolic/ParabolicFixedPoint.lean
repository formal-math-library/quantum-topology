/-
Parabolic fixed points are the points at infinity that are the only fixed point of an element.
-/
import Canon.Hyperbolic.CuspCompactification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Parabolic fixed points

A parabolic isometry of hyperbolic 3-space is one that has exactly one fixed point on the sphere at
infinity. The library defines a parabolic fixed point of a group by matrices, as a point that is
fixed by a matrix with equal eigenvalues that is no scalar. Here both descriptions agree
(`Checks.ParabolicFixedPoint.isParabolicFixedPoint_iff`).
-/

open scoped MatrixGroups OnePoint

namespace Checks.ParabolicFixedPoint

open Hyperbolic Matrix

/-- A matrix of `SL(2, ℂ)` is parabolic if and only if its Möbius transformation has exactly one
fixed point on the sphere at infinity. -/
theorem isParabolic_iff_existsUnique (g : SL(2, ℂ)) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ↔ ∃! p, moebiusAtInfinity g p = p := by
  classical
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two, g.det_coe]
  constructor
  · intro h
    have h' : (SpecialLinearGroup.toGL g).IsParabolic := h
    exact ⟨_, h'.smul_eq_self_iff.2 rfl, fun q hq => h'.smul_eq_self_iff.1 hq⟩
  · rintro ⟨p, hp, huniq⟩
    have hfin : ∀ z : ℂ, moebiusAtInfinity g z = z ↔
        g 1 0 * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 = 0 := fun z => by
      rw [moebiusAtInfinity, ← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
      simp [GeneralLinearGroup.fixpointPolynomial]
    have hinf : moebiusAtInfinity g ∞ = ∞ ↔ g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff
    have hne : ∀ x y, moebiusAtInfinity g x = x → moebiusAtInfinity g y = y → x = y :=
      fun x y hx hy => (huniq x hx).trans (huniq y hy).symm
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      have h10 : g 1 0 = 0 := by rw [← ha]; simp
      have h01 : g 0 1 = 0 := by rw [← ha]; simp
      have h00 : g 1 1 = g 0 0 := by rw [← ha]; simp
      exact OnePoint.infty_ne_coe (0 : ℂ)
        (hne _ _ (hinf.2 h10) ((hfin 0).2 (by simp [h10, h01, h00])))
    · rw [discr_fin_two, trace_fin_two, det_fin_two]
      by_contra hd
      by_cases hc : g 1 0 = 0
      · have ha : g 1 1 - g 0 0 ≠ 0 := fun h => hd (by
          rw [hc]; linear_combination (g 1 1 - g 0 0) * h)
        exact OnePoint.infty_ne_coe (g 0 1 / (g 1 1 - g 0 0))
          (hne _ _ (hinf.2 hc) ((hfin _).2 (by rw [hc]; field_simp; ring)))
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
          ((g 1 1 - g 0 0) ^ 2 + 4 * g 0 1 * g 1 0) two_pos
        have hroot : ∀ t : ℂ, t ^ 2 = s ^ 2 →
            moebiusAtInfinity g ((g 0 0 - g 1 1 + t) / (2 * g 1 0) : ℂ) =
              ((g 0 0 - g 1 1 + t) / (2 * g 1 0) : ℂ) := fun t ht => by
          rw [hfin]
          field_simp
          linear_combination ht + hs
        have h := OnePoint.coe_injective (hne _ _ (hroot s rfl) (hroot (-s) (neg_sq s)))
        rw [div_left_inj' (mul_ne_zero two_ne_zero hc), add_right_inj] at h
        have h0 : s = 0 := self_eq_neg.1 h
        rw [h0] at hs
        exact hd (by linear_combination -hs)

/-- **Parabolic fixed points.** The parabolic fixed points of a group `Γ` of isometries of
hyperbolic space are the points at infinity that are the only fixed point there of some Möbius
transformation in `Γ`. -/
theorem isParabolicFixedPoint_iff (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (p : OnePoint ℂ) :
    IsParabolicFixedPoint Γ p ↔
      ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧ ∀ q, moebiusAtInfinity g q = q ↔ q = p := by
  constructor
  · rintro ⟨g, hg, h, hp⟩
    obtain ⟨p', hp', huniq⟩ := (isParabolic_iff_existsUnique g).1 h
    obtain rfl := huniq p hp
    exact ⟨g, hg, fun q => ⟨huniq q, fun h => h ▸ hp⟩⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, (isParabolic_iff_existsUnique g).2 ⟨p, (h p).2 rfl, fun q hq => (h q).1 hq⟩,
      (h p).2 rfl⟩

end Checks.ParabolicFixedPoint
