/-
Ideal triangles of hyperbolic 3-space and their vertices at infinity.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.IdealSimplex

/-!
# Ideal triangles are the triangles with vertices at infinity

Bonahon and Liu (page 28) call a triangle of hyperbolic 3-space ideal when its three vertices lie
on the sphere at infinity.  `Hyperbolic.IsIdealTriangle` takes the images of one triangle under
`SL(2, ℂ)` instead.  Both are the same: these images are the hyperbolic convex hulls of three
distinct points of the Riemann sphere.

## Main statements

* `Checks.BonahonLiu.isIdealTriangle_iff`
-/

open Hyperbolic
open scoped OnePoint

namespace Checks.BonahonLiu

/-- The standard ideal triangle is the hyperbolic convex hull of `∞`, `0` and `1`. -/
theorem standardIdealTriangle_eq :
    standardIdealTriangle = idealSimplex
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] := by
  ext p
  rw [mem_idealSimplex_infty_iff]
  simp only [standardIdealTriangle, Set.mem_ofPred_eq, smul_zero, zero_add, mul_zero, mul_one,
    map_zero, map_one, Complex.normSq_apply p.z]
  constructor
  · rintro ⟨him, h0, h1, h⟩
    refine ⟨![1 - p.z.re, p.z.re, 0], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h0, h1]
    · simp [Fin.sum_univ_three]
    · apply Complex.ext <;> simp [him]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      rw [him]
      nlinarith
  · rintro ⟨w, hw, hs, hz, h⟩
    rw [Fin.sum_univ_three] at hs
    have hre : p.z.re = w 1 + w 2 := by rw [hz]; simp
    have him : p.z.im = 0 := by rw [hz]; simp
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    refine ⟨him, by linarith, by linarith, ?_⟩
    rw [him] at h
    nlinarith

/-- Any three distinct points of the Riemann sphere are the images of `∞`, `0` and `1` under the
Möbius transformation of a matrix of `SL(2, ℂ)`. -/
theorem exists_smul_eq {a b c : OnePoint ℂ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      Matrix.SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ) = a ∧
      Matrix.SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) = b ∧
      Matrix.SpecialLinearGroup.toGL g • ((1 : ℂ) : OnePoint ℂ) = c := by
  obtain ⟨k, hk⟩ := exists_moebius_smul_eq_infty a
  have hne : ∀ x : OnePoint ℂ, a ≠ x → ∃ y : ℂ, Matrix.SpecialLinearGroup.toGL k • x = y := by
    intro x hx
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 fun h =>
      hx (MulAction.injective (Matrix.SpecialLinearGroup.toGL k) (hk.trans h.symm))
    exact ⟨y, hy.symm⟩
  obtain ⟨b', hb'⟩ := hne b hab
  obtain ⟨c', hc'⟩ := hne c hac
  have hbc' : c' - b' ≠ 0 := by
    refine sub_ne_zero.2 fun h => hbc ?_
    have e : Matrix.SpecialLinearGroup.toGL k • b = Matrix.SpecialLinearGroup.toGL k • c := by
      rw [hb', hc', h]
    exact MulAction.injective (Matrix.SpecialLinearGroup.toGL k) e
  obtain ⟨l, hl, hcoe⟩ := exists_moebius_similarity hbc' b'
  refine ⟨k⁻¹ * l, ?_, ?_, ?_⟩
  · rw [map_mul, mul_smul, hl, map_inv, inv_smul_eq_iff, hk]
  · rw [map_mul, mul_smul, hcoe, map_inv, inv_smul_eq_iff, hb', mul_zero, zero_add]
  · rw [map_mul, mul_smul, hcoe, map_inv, inv_smul_eq_iff, hc', mul_one, sub_add_cancel]

/-- **Agreement with the page.**  A subset of hyperbolic 3-space is an ideal triangle exactly when
it is a triangle with its three vertices on the sphere at infinity: the hyperbolic convex hull of
three distinct points `a`, `b`, `c` of the Riemann sphere. -/
theorem isIdealTriangle_iff (T : Set UpperHalfSpace) :
    IsIdealTriangle T ↔ ∃ a b c : OnePoint ℂ, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      T = idealSimplex ![a, b, c, c] := by
  have key : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (fun p : UpperHalfSpace => g • p) '' standardIdealTriangle =
        idealSimplex ![Matrix.SpecialLinearGroup.toGL g • (∞ : OnePoint ℂ),
          Matrix.SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ),
          Matrix.SpecialLinearGroup.toGL g • ((1 : ℂ) : OnePoint ℂ),
          Matrix.SpecialLinearGroup.toGL g • ((1 : ℂ) : OnePoint ℂ)] := by
    intro g
    rw [standardIdealTriangle_eq]
    refine (smul_idealSimplex g _).trans ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨g, rfl⟩
    have inj := MulAction.injective (β := OnePoint ℂ) (Matrix.SpecialLinearGroup.toGL g)
    refine ⟨_, _, _, ?_, ?_, ?_, key g⟩
    · exact inj.ne (OnePoint.infty_ne_coe _)
    · exact inj.ne fun h => zero_ne_one (OnePoint.coe_injective h)
    · exact inj.ne (OnePoint.infty_ne_coe _)
  · rintro ⟨a, b, c, hab, hbc, hac, rfl⟩
    obtain ⟨g, rfl, rfl, rfl⟩ := exists_smul_eq hab hbc hac
    exact ⟨g, (key g).symm⟩

end Checks.BonahonLiu
