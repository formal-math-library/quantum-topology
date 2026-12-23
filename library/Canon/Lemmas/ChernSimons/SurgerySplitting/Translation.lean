/-
The contour of a Seifert surgery integral may be moved along the diagonal.
-/
import Canon.Lemmas.ChernSimons.SurgerySplitting.Integrand
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure

/-!
# Translation of the contour

The pair factors of the summand do not see a translation of all coordinates by the same number,
and the Gaussian integral along the diagonal does not depend on its centre, real or not.  So the
integral of the summand over the product of the lines through a real point is the integral over
the product of the lines through the origin.

## Main results

* `ChernSimons.SurgerySplitting.integral_gaussian_mul_translate`
* `ChernSimons.SurgerySplitting.rotatedContourIntegral_summand_translate`
-/

noncomputable section

open Complex Finset MeasureTheory
open scoped Real

namespace ChernSimons.SurgerySplitting

variable {n N K : ℕ}

/-- The Gaussian integral against a function invariant along the diagonal does not depend on the
centre of the Gaussian on the complexified diagonal. -/
theorem integral_gaussian_mul_translate {M : ℕ} {b : ℝ} (hb : 0 < b)
    {R : (Fin (M + 1) → ℝ) → ℂ} (hR : ∀ (u : Fin (M + 1) → ℝ) (t : ℝ), R (fun i => u i + t) = R u)
    (z : ℂ) (hz : Integrable fun u : Fin (M + 1) → ℝ =>
      exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + z) ^ 2) * R u)
    (h0 : Integrable fun u : Fin (M + 1) → ℝ => exp (-(b : ℂ) * ∑ i, (u i : ℂ) ^ 2) * R u) :
    ∫ u : Fin (M + 1) → ℝ, exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + z) ^ 2) * R u =
      ∫ u : Fin (M + 1) → ℝ, exp (-(b : ℂ) * ∑ i, (u i : ℂ) ^ 2) * R u := by
  -- the shear `(t, v) ↦ (t, v + t)` of coordinates
  have hS : MeasurePreserving (fun y : ℝ × (Fin M → ℝ) => (y.1, fun i => y.2 i + y.1))
      (volume.prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (g := fun (t : ℝ) (v : Fin M → ℝ) i => v i + t) (by fun_prop) (ae_of_all _ fun t => ?_)
    exact (measurePreserving_add_right (volume : Measure (Fin M → ℝ)) fun _ => t).map_eq
  have hΦ := ((volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm _).comp hS
  have hΦv : ∀ (t : ℝ) (v : Fin M → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0).symm (t, fun i => v i + t) =
        fun i => (Fin.cons 0 v : Fin (M + 1) → ℝ) i + t := fun t v => by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero']
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero']
  have hred : ∀ w : ℂ, Integrable (fun u : Fin (M + 1) → ℝ =>
      exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + w) ^ 2) * R u) →
      ∫ u : Fin (M + 1) → ℝ, exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + w) ^ 2) * R u =
        ∫ v : Fin M → ℝ, R (Fin.cons 0 v) *
          ((π / ((b : ℂ) * (M + 1))) ^ (1 / 2 : ℂ) * exp (-(b : ℂ) *
            (∑ i, (v i : ℂ) ^ 2 - (∑ i, (v i : ℂ)) ^ 2 / (M + 1)))) := by
    intro w hw
    have hM : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast M.succ_ne_zero
    have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have hi := (hΦ.integrable_comp hw.aestronglyMeasurable).2 hw
    have h1 := hΦ.map_eq ▸ integral_map hΦ.measurable.aemeasurable
      (hΦ.map_eq.symm ▸ hw.aestronglyMeasurable)
    refine h1.trans ((integral_prod_symm _ hi).trans ?_)
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [Function.comp_apply, hΦv, hR, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [integral_mul_const, mul_comm]
    congr 1
    have e : ∀ t : ℝ, -(b : ℂ) * ((((0 : ℝ) + t : ℝ) : ℂ) + w) ^ 2 +
        -(b : ℂ) * ∑ i, (((v i + t : ℝ) : ℂ) + w) ^ 2 =
        -((b : ℂ) * (M + 1)) * (t : ℂ) ^ 2 +
          -(2 * (b : ℂ) * ((M + 1) * w + ∑ i, (v i : ℂ))) * (t : ℂ) +
          -(b : ℂ) * ((M + 1) * w ^ 2 + 2 * w * ∑ i, (v i : ℂ) + ∑ i, (v i : ℂ) ^ 2) := fun t => by
      have : ∀ i, (((v i + t : ℝ) : ℂ) + w) ^ 2 =
          ((v i : ℂ)) ^ 2 + ((2 * t + 2 * w) * (v i : ℂ) + ((t : ℂ) + w) ^ 2) := fun i => by
        push_cast; ring
      simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    simp only [mul_add (-(b : ℂ)), e]
    rw [integral_cexp_quadratic (by simp; nlinarith), neg_neg]
    congr 2
    field_simp
    ring
  rw [hred z hz, ← hred 0 (by simpa using h0)]
  simp

/-- The integral of the summand over the lines through a real point is that over the lines
through the origin. -/
theorem rotatedContourIntegral_summand_translate (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0)
    (hs : seifertH p q = 1 ∨ seifertH p q = -1) (a : ℝ) :
    rotatedContourIntegral (dualLine (seifertH p q))
        (fun x : Fin N → ℂ => seifertSurgerySummand k p q fun i => (a : ℂ) + x i) =
      rotatedContourIntegral (dualLine (seifertH p q))
        (seifertSurgerySummand (N := N) k p q) := by
  rcases N with _ | M
  · simp only [rotatedContourIntegral]
    congr 2
  set s := seifertH p q with hsdef
  have hω : dualLine s ≠ 0 := exp_ne_zero _
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = π / (((k + (M + 1) : ℕ) : ℝ) * ((∏ m, p m : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have hb : 0 < b := hbdef ▸ div_pos Real.pi_pos (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hl))
    (Nat.cast_pos.2 (prod_pos fun m _ => Nat.pos_of_ne_zero (hp m))))
  obtain ⟨R, hR⟩ : ∃ R : (Fin (M + 1) → ℝ) → ℂ, ∀ u, R u = ∏ i, ∏ j ∈ Ioi i,
      pairRatio (k + (M + 1)) p K (dualLine s * ((u i : ℂ) - (u j : ℂ))) := ⟨_, fun _ => rfl⟩
  have hI : (I * (s : ℂ)) ^ 2 = -1 := by rcases hs with h | h <;> simp [h, I_sq]
  have key : ∀ (a : ℝ) (u : Fin (M + 1) → ℝ),
      seifertSurgerySummand k p q (fun i => (a : ℂ) + dualLine s * (u i : ℂ)) =
        exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + (a : ℂ) / dualLine s) ^ 2) * R u := fun a u => by
    refine (summand_eq hn k p q _).trans ?_
    rw [hR u]
    refine congrArg₂ _ (congrArg exp ?_) ?_
    · rw [hbdef, mul_sum, ← sum_neg_distrib, sum_div, mul_sum, ← hsdef]
      refine sum_congr rfl fun i _ => ?_
      rw [show (a : ℂ) + dualLine s * u i = dualLine s * ((u i : ℂ) + (a : ℂ) / dualLine s) by
        field_simp; ring, mul_pow, sq_dualLine hs]
      push_cast
      linear_combination ((π : ℂ) / (((k : ℂ) + (M + 1)) * (∏ m, (p m : ℂ))) *
        ((u i : ℂ) + (a : ℂ) / dualLine s) ^ 2) * hI
    · exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by congr 1; ring
  have hint : ∀ a : ℝ, Integrable fun u : Fin (M + 1) → ℝ =>
      exp (-(b : ℂ) * ∑ i, ((u i : ℂ) + (a : ℂ) / dualLine s) ^ 2) * R u := fun a => by
    refine (integrable_summand_line hn k p q hl hp hs (fun _ => (a : ℂ))
      Function.injective_id fun i j _ t ht => ?_).congr (ae_of_all _ fun u => ?_)
    · rw [sub_self, show lineCoord s 0 = 0 by simp [lineCoord]] at ht
      have : t = 0 := by
        have := mul_eq_zero.1 ht.symm
        exact_mod_cast this.resolve_left (Nat.cast_ne_zero.2 hl)
      exact this ▸ dvd_zero _
    · simp only [← key]
      congr 1
      funext i
      rw [show i = id i from rfl, Function.Injective.extend_apply Function.injective_id]
      rfl
  have key0 : ∀ u : Fin (M + 1) → ℝ, seifertSurgerySummand k p q (fun i => dualLine s * (u i : ℂ)) =
      exp (-(b : ℂ) * ∑ i, (u i : ℂ) ^ 2) * R u := fun u => by
    simpa using key 0 u
  simp only [rotatedContourIntegral]
  simp only [key, key0]
  rw [integral_gaussian_mul_translate hb (fun u t => ?_) _ (hint a) (by simpa using hint 0)]
  simp only [hR]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by congr 1; push_cast; ring

end ChernSimons.SurgerySplitting

end
