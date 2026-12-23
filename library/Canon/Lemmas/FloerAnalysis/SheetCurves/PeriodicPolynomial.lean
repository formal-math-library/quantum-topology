/-
Polynomials with holomorphic coefficients on a half plane whose roots turn by a fixed angle over a
period.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Periodic
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Polynomials whose roots turn

Let the coefficients of a monic polynomial be holomorphic functions on the right half plane. Let its
roots be bounded, and turn back by the angle `2π / T` when `I` is added to the variable `Z`. If the
degree is less than `T`, the polynomial with the roots times `exp (2π Z / T)` is a holomorphic
function of `exp (-2π Z)` on the unit disc.

## Main result

* `FloerAnalysis.exists_polynomial_of_periodic`
-/

open Complex Metric Polynomial SymmetricProductSpace
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- **Polynomials whose roots turn** by a fixed angle over a period. -/
theorem exists_polynomial_of_periodic {k : ℕ} {T R : ℝ} (hk : k < T) {e : ℂ → Fin k → ℂ}
    (he : DifferentiableOn ℂ e {Z | 0 < Z.re})
    (hR : ∀ Z, 0 < Z.re → ∀ w ∈ (monicPolynomial (e Z)).roots, ‖w‖ ≤ R)
    (hp : ∀ Z, 0 < Z.re → (monicPolynomial (e (Z + I))).scaleRoots (exp (2 * π * I / T)) =
      monicPolynomial (e Z)) {c : ℂ} (hc : c ≠ 0) :
    ∃ h : ℂ → ℂ[X], (∀ X ∈ ball 0 1, (h X).Monic ∧ (h X).natDegree = k) ∧
      (∀ j, AnalyticOnNhd ℂ (fun X => (h X).coeff j) (ball 0 1)) ∧
      ∀ Z, 0 < Z.re → h (exp (-(2 * π * Z))) =
        (monicPolynomial (e Z)).scaleRoots (exp (2 * π * Z / T) * c) := by
  have hT : 0 < T := k.cast_nonneg.trans_lt hk
  set P : ℂ → ℂ[X] := fun Z => (monicPolynomial (e Z)).scaleRoots (exp (2 * π * Z / T) * c) with hP
  have hmonic (Z : ℂ) : (P Z).Monic := (monic_scaleRoots_iff _).2 (monic_monicPolynomial _)
  have hdeg (Z : ℂ) : (P Z).natDegree = k := by
    rw [hP, natDegree_scaleRoots, natDegree_monicPolynomial]
  have hg (j : Fin k) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ Z, 0 < Z.re → (P Z).coeff j = g (exp (-(2 * π * Z))) := by
    refine exists_differentiableOn_of_periodic (θ := 2 * π * k / T)
      (C := max (‖c‖ * R) 1 ^ k * k.choose (k / 2)) ?_ ?_ (fun Z hZ => ?_) fun Z hZ => ?_
    · rw [div_lt_iff₀ hT]
      exact mul_lt_mul_of_pos_left hk (by positivity)
    · simp only [hP, coeff_scaleRoots, coeff_monicPolynomial, natDegree_monicPolynomial]
      exact (differentiableOn_pi.1 he j).mul (by fun_prop)
    · have h1 : exp (2 * π * (Z + I) / T) * c =
          exp (2 * π * I / T) * (exp (2 * π * Z / T) * c) := by
        rw [← mul_assoc, ← exp_add]
        ring_nf
      simp only [hP]
      rw [h1, scaleRoots_mul, hp Z hZ]
    · have h1 : 1 ≤ Real.exp (2 * π / T * Z.re) := Real.one_le_exp (by positivity)
      have h2 : ‖exp (2 * π * Z / T)‖ = Real.exp (2 * π / T * Z.re) := by
        rw [norm_exp, mul_div_right_comm]
        norm_cast
        rw [re_ofReal_mul]
      have h3 : ∀ z ∈ (P Z).roots, ‖z‖ ≤ Real.exp (2 * π / T * Z.re) * max (‖c‖ * R) 1 := by
        intro z hz
        simp only [hP, roots_scaleRoots _ (mul_ne_zero (exp_ne_zero (2 * π * Z / T))
          hc).isUnit] at hz
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
        rw [norm_mul, norm_mul, h2, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hR Z hZ w hw)
          (norm_nonneg c)).trans (le_max_left _ _)) (by positivity)
      have h4 := coeff_bdd_of_roots_le (RingHom.id ℂ) (hmonic Z) (IsAlgClosed.splits _) (hdeg Z).le
        (by simpa using h3) j
      rw [Polynomial.map_id, max_eq_left (one_le_mul_of_one_le_of_one_le h1 (le_max_right _ _)),
        mul_pow, ← Real.exp_nat_mul] at h4
      refine h4.trans_eq ?_
      rw [show 2 * π * k / T * Z.re = k * (2 * π / T * Z.re) by ring]
      ring
  choose g hgd hg using hg
  refine ⟨fun X => monicPolynomial fun j => g j X, fun X _ => ⟨monic_monicPolynomial _,
    natDegree_monicPolynomial _⟩, fun j => ?_, fun Z hZ => ?_⟩
  · rcases lt_trichotomy j k with hj | rfl | hj
    · exact ((hgd ⟨j, hj⟩).analyticOnNhd isOpen_ball).congr isOpen_ball fun X _ =>
        (coeff_monicPolynomial (fun j => g j X) ⟨j, hj⟩).symm
    · refine (analyticOnNhd_const (v := 1)).congr isOpen_ball fun X _ => ?_
      have h1 := (monic_monicPolynomial fun i => g i X).coeff_natDegree
      rw [natDegree_monicPolynomial] at h1
      exact h1.symm
    · refine (analyticOnNhd_const (v := 0)).congr isOpen_ball fun X _ => ?_
      exact (coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_monicPolynomial])).symm
  · simp only [← hg _ Z hZ]
    exact monicPolynomial_coeff (hmonic Z) (hdeg Z)

end FloerAnalysis
