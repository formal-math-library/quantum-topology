/-
The determinant of a knot is the absolute value at `-1` of its Alexander polynomial.
-/
import Canon.Knot.Determinant
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.LinkPoly.JonesNegOneClosure

/-!
# The determinant of a knot and the Alexander polynomial

The determinant of a knot is defined by a Seifert matrix `A`, as `|det (A + Aᵀ)|`. It is also the
absolute value at `t = -1` of each Alexander polynomial of the knot
(`Checks.KnotTheory.isDeterminant_iff_natAbs_eval_alexander`).
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace Checks.KnotTheory

/-- The absolute value at `-1` of a Laurent polynomial with integer coefficients does not change
when the polynomial is multiplied by a unit. -/
theorem natAbs_eval_eq_of_associated {p q : ℤ[T;T⁻¹]} (h : Associated p q) :
    (eval₂ (RingHom.id ℤ) (-1) p).natAbs = (eval₂ (RingHom.id ℤ) (-1) q).natAbs := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul, Int.natAbs_mul, Int.natAbs_of_isUnit (u.isUnit.map (eval₂ (RingHom.id ℤ) (-1))),
    mul_one]

/-- Up to sign, the value at `-1` of the Alexander polynomial of a knot with Seifert matrix `S` is
the determinant of `S + Sᵀ`. -/
theorem natAbs_det_eq_natAbs_eval {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : Knot.IsSeifertMatrix K S) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ) :
    (S + S.transpose).det.natAbs = (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs := by
  obtain ⟨⟨Δ₀, h₀, hn⟩, h⟩ :=
    Alexander.conwayNormalized_eq_det_of_isSeifertMatrix K.toSphere K (.refl _) S hS
  have hΔ₀ : (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs = (eval₂ (RingHom.id ℤ) (-1) Δ₀).natAbs :=
    natAbs_eval_eq_of_associated ((hΔ.associated_or h₀).elim id fun h' => hn.1 ▸ h')
  let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hx : x ^ 2 = -1 := Units.ext Complex.I_sq
  have key := congrArg (eval₂ (Int.castRingHom ℂ) x) (h Δ₀ h₀ hn)
  rw [eval₂_mapDomain_two_mul, hx, eval₂_intCast_neg_one, RingHom.map_det] at key
  have hm : (eval₂ (Int.castRingHom ℂ) x).mapMatrix
      ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • S.transpose.map C) =
        Complex.I • (Int.castRingHom ℂ).mapMatrix (S + S.transpose) := by
    ext i j
    simp [x, mul_add, mul_comm]
  rw [hm, Matrix.det_smul, ← RingHom.map_det] at key
  have hnorm := congrArg norm key
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, eq_intCast, Complex.norm_intCast,
    Complex.norm_intCast] at hnorm
  rw [hΔ₀]
  exact Int.natAbs_eq_natAbs_iff.2 (abs_eq_abs.1 (by exact_mod_cast hnorm.symm))

/-- **The determinant is the value of the Alexander polynomial at `-1`.** For a knot `K` of `ℝ³`
and an Alexander polynomial `Δ` of `K`, the number `d` is the determinant of `K` exactly when
`|Δ(-1)| = d`. -/
theorem isDeterminant_iff_natAbs_eval_alexander
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ) (d : ℕ) :
    Knot.IsDeterminant K d ↔ (eval₂ (RingHom.id ℤ) (-1) Δ).natAbs = d := by
  constructor
  · rintro ⟨r, S, hS, rfl⟩
    exact (natAbs_det_eq_natAbs_eval hS hΔ).symm
  · rintro rfl
    obtain ⟨g, S, hS⟩ := Knot.exists_isSeifertMatrix K
    exact ⟨_, S, hS, natAbs_det_eq_natAbs_eval hS hΔ⟩

end Checks.KnotTheory
