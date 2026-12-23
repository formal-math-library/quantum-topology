import Canon.KZ.Associator
import Canon.Lemmas.KZAssociator.AsymptoticMaps
import Canon.Lemmas.StrandChord.KZValues

/-!
# The Knizhnik–Zamolodchikov associator as a regularised limit

For `0 < ε < 1` let `G_ε` be the solution of `dG/dt = (A / t + B / (t - 1)) G` on the interval
from `0` to `1` that takes the value `1` at `ε`. The series `ε ^ (-B) G_ε(1 - ε) ε ^ A` tend to the
associator as `ε` tends to `0`, coefficient by coefficient. This is how Le and Murakami define it.
-/

open Filter Topology KZ KZAssociator

namespace Checks.RegularisedLimit

/-- The power series in the normalised solutions differs from `1` by a negligible family. -/
theorem asympEq_solP (a b : FreeAlgebra.gradedPart ℂ (Fin 2) 1) :
    AsympEq (FreeAlgebra.gradedPart ℂ (Fin 2)) (fun ε => solP a (fun _ => -b) (ε : ℂ))
      fun _ => 1 := fun d ℓ => by
  have h := ((analyticOnNhd_solP a (wConv_const_neg b) d ℓ) 0
    (Metric.mem_ball_self one_pos)).differentiableAt.isBigO_sub
  have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  refine ⟨1, one_pos, ((h.comp_tendsto h0).congr (fun ε => ?_) fun ε => rfl).trans ?_⟩
  · simp [solP_zero]
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε => ?_)
    simp

/-- The solution normalised at `0`, along the interval from `0` to `1`. -/
theorem dHasDerivAt_kzG0_ofReal {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DHasDerivAt (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun s : ℝ => kzG0 (letter (0 : Fin 2)) (letter 1) s)
      (kzOmega (letter 0) (letter 1) t * kzG0 (letter 0) (letter 1) t) t := by
  have h := (dHasDerivAt_kzG0_of_mem_lens (letter (0 : Fin 2)) (letter 1)
    (ofReal_mem_lens ht.1 ht.2)).scomp (h := fun y : ℝ => (y : ℂ)) (h' := 1) (x := t)
    Complex.ofRealCLM.hasDerivAt
  rwa [one_smul] at h

/-- The equation has a solution on the interval with the value `1` at a given point. -/
theorem exists_solution {ε : ℝ} :
    ∃ G : ℝ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), G ε = 1 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, HasDerivAt (fun s => wordCoeff w (G s))
        (wordCoeff w (((t : ℂ)⁻¹ • gen 0 + ((t : ℂ) - 1)⁻¹ • gen 1) * G t)) t := by
  refine ⟨fun t => kzG0 (letter (0 : Fin 2)) (letter 1) t *
    Ring.inverse (kzG0 (letter (0 : Fin 2)) (letter 1) ε), mul_inverse (component_zero_kzG0 _ _ _),
    fun t ht w => ?_⟩
  have h := ((dHasDerivAt_kzG0_ofReal ht).mul_const
    (Ring.inverse (kzG0 (letter (0 : Fin 2)) (letter 1) ε))).repr w
  rwa [mul_assoc] at h

/-- Such a solution is the solution normalised at `0` times a constant. -/
theorem eq_kzG0_mul_inverse {G : ℝ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (h1 : G ε = 1)
    (hG : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, HasDerivAt (fun s => wordCoeff w (G s))
      (wordCoeff w (((t : ℂ)⁻¹ • gen 0 + ((t : ℂ) - 1)⁻¹ • gen 1) * G t)) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    G t = kzG0 (letter (0 : Fin 2)) (letter 1) t *
      Ring.inverse (kzG0 (letter (0 : Fin 2)) (letter 1) ε) :=
  eq_mul_const_of_linear_ode isOpen_Ioo isPreconnected_Ioo
    (Ω := fun s : ℝ => kzOmega (letter (0 : Fin 2)) (letter 1) s)
    (G := fun s : ℝ => kzG0 (letter (0 : Fin 2)) (letter 1) s)
    (fun s _ => component_zero_kzOmega _ _ _) (fun s hs => dHasDerivAt_kzG0_ofReal hs)
    (fun s hs => dHasDerivAt_of_repr (hG s hs)) hε
    (by rw [h1, mul_inverse (component_zero_kzG0 _ _ _)]) t ht

/-- Conjugation with a power of `ε` does not disturb a family that tends to `1` fast enough. -/
theorem asympEq_conj (a : FreeAlgebra.gradedPart ℂ (Fin 2) 1)
    {S : ℝ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hS : AsympEq (FreeAlgebra.gradedPart ℂ (Fin 2)) S fun _ => 1) :
    AsympEq (FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun ε => expS a (-(Real.log ε : ℂ)) * S ε * expS a (Real.log ε : ℂ)) fun _ => 1 := by
  have h1 := isTempered_expS a (tempered.neg_mem log_mem_tempered)
  have h2 := isTempered_expS a log_mem_tempered
  have h := ((AsympEq.refl _).mul hS h1 (isTempered_const 1)).mul (AsympEq.refl _)
    (h1.mul (isTempered_const 1)) h2
  refine h.congr' (Eventually.of_forall fun ε => rfl) (Eventually.of_forall fun ε => ?_)
  change 1 = expS a (-(Real.log ε : ℂ)) * 1 * expS a (Real.log ε : ℂ)
  rw [mul_one, expS_neg_mul]

/-- **The associator is the regularised limit of the solutions on the interval.** -/
theorem tendsto_wordCoeff {G : ℝ → ℝ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h1 : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, G ε ε = 1)
    (hG : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w,
      HasDerivAt (fun s => wordCoeff w (G ε s))
        (wordCoeff w (((t : ℂ)⁻¹ • gen 0 + ((t : ℂ) - 1)⁻¹ • gen 1) * G ε t)) t)
    (w : FreeMonoid (Fin 2)) :
    Tendsto (fun ε : ℝ => wordCoeff w (GradedCompletion.exp (-(Real.log ε : ℂ) • gen 1) *
      G ε (1 - ε) * GradedCompletion.exp ((Real.log ε : ℂ) • gen 0))) (𝓝[>] 0)
      (𝓝 (wordCoeff w phi)) := by
  have hP := asympEq_conj (letter (1 : Fin 2)) (asympEq_solP (letter 1) (letter 0))
  have hQ := asympEq_conj (letter (0 : Fin 2)) (((asympEq_solP (letter 0) (letter 1)).inverse
    (isTempered_const 1) (fun ε => component_zero_solP _ _ _)
    fun ε => GradedCompletion.component_zero_one).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε => (Ring.inverse_one _).symm))
  have h := (hP.mul_const phi).mul hQ ((isTempered_const 1).mul (isTempered_const phi))
    (isTempered_const 1)
  simp only [one_mul, mul_one] at h
  refine ((h.congr' ?_ EventuallyEq.rfl).tendsto_apply LinearMap.id
    ((FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord w) w.length)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have hε' : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hlog : Complex.log ε = (Real.log ε : ℂ) := (Complex.ofReal_log hε.1.le).symm
  have e1 : kzG1 (letter (0 : Fin 2)) (letter 1) ((1 - ε : ℝ) : ℂ) =
      solP (letter 1) (fun _ => -letter 0) (ε : ℂ) * expS (letter 1) (Real.log ε : ℂ) := by
    rw [kzG1, kzG0, solG, show (1 : ℂ) - ((1 - ε : ℝ) : ℂ) = ε by push_cast; ring, hlog]
  have e2 : Ring.inverse (kzG0 (letter (0 : Fin 2)) (letter 1) ε) =
      expS (letter 0) (-(Real.log ε : ℂ)) *
        Ring.inverse (solP (letter 0) (fun _ => -letter 1) (ε : ℂ)) := by
    rw [kzG0, solG, hlog]
    refine inverse_eq_of_mul_eq_one ?_ ?_
    · rw [mul_assoc, ← mul_assoc (expS _ _), expS_mul_neg, one_mul,
        mul_inverse (component_zero_solP _ _ _)]
    · rw [mul_assoc, ← mul_assoc (Ring.inverse _), inverse_mul (component_zero_solP _ _ _),
        one_mul, expS_neg_mul]
  rw [eq_kzG0_mul_inverse hε (h1 ε hε) (hG ε hε) hε',
    kzG0_eq_kzG1_mul_kzPhi _ _ (ofReal_mem_lens hε'.1 hε'.2), ← phi_eq_kzPhi, e1, e2]
  simp only [expS_eq_exp, mul_assoc]
  rfl

end Checks.RegularisedLimit
