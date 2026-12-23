/-
First lemmas: turned equations.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation

/-!
# Turned equations: first lemmas
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ}

/-- The endomorphism is bounded by the number and the coefficient. -/
theorem norm_cornerFactor_le (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ) :
    ‖cornerFactor A κ‖ ≤ ‖κ‖ * (1 + ‖A‖) := by
  rw [cornerFactor, mul_add, mul_one]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Complex.abs_re_le_norm κ)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm κ) (norm_nonneg _)

/-- A holomorphic change of variable multiplies the expression of the equation by the
endomorphism. -/
theorem quasilinear_turn {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ∀ w, A (A w) = -w) (κ : ℂ)
    (u v b : Fin d → ℂ) :
    (κ.re • u + κ.im • v) + A (-κ.im • u + κ.re • v) + cornerFactor A κ b =
      cornerFactor A κ (u + A v + b) := by
  simp only [cornerFactor_apply, map_add, map_smul, hA, neg_smul, map_neg]
  module

variable {p : ℝ≥0∞}

variable [Fact (1 ≤ p)]

/-- For a measurable bounded field of endomorphisms squaring to `-1`, turning followed by the
endomorphism of the derivative is an equivalence of the targets. -/
theorem exists_turnTarget {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : ℝ}
    (hAm : AEStronglyMeasurable A (puncturedMeasure ({0} : Finset ℝ)))
    (hbd : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ‖A x‖ ≤ K)
    (hsq : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ∀ w, A x (A x w) = -w) :
    ∃ Q : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) ≃L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      ∀ f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
        (Q f : ℝ × ℝ → Fin d → ℂ) =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x =>
          cornerFactor (A (holoMap (cornerMap 0) x)) (turnFactor x)
            (f (holoMap (cornerMap 0) x)) := by
  set μ := puncturedMeasure ({0} : Finset ℝ)
  set T := holoMap (cornerMap 0) with hT
  -- the fields of the target map and of its inverse
  obtain ⟨_, _, hs⟩ := exists_isSubstitution_turn ℝ
  have hres : μ.restrict (interior strip) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_interior {0})
  have hle : Measure.map T μ ≪ μ := by
    have := Measure.absolutelyContinuous_of_le_smul hs.map_le
    rwa [hres] at this
  have hTm : AEMeasurable T μ := measurable_turnFactor.2.aemeasurable
  have hAT : AEStronglyMeasurable (fun x => A (T x)) μ :=
    (hAm.mono_ac hle).comp_aemeasurable hTm
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => cornerFactor (A (T x)) (turnFactor x)
  set N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x =>
    cornerFactor (A (T x)) (turnFactor x)⁻¹
  have hfac : ∀ {k : ℝ × ℝ → ℂ}, Measurable k →
      AEStronglyMeasurable (fun x => cornerFactor (A (T x)) (k x)) μ := fun {k} hk => by
    simp only [cornerFactor]
    exact ((Complex.measurable_re.comp hk).stronglyMeasurable.smul_const
        _).aestronglyMeasurable.sub
      ((Complex.measurable_im.comp hk).stronglyMeasurable.aestronglyMeasurable.smul hAT)
  set B : ℝ≥0 := (2 * (1 + K)).toNNReal
  have hnorm : ∀ᵐ x ∂μ, ‖M x‖₊ ≤ B ∧ ‖N x‖₊ ≤ B := by
    filter_upwards [ae_turn hbd, ae_mem_interior {0}] with x hx hs
    obtain ⟨h2, h3⟩ := norm_turnFactor_le hs
    have key : ∀ κ : ℂ, ‖κ‖ ≤ 2 → ‖cornerFactor (A (T x)) κ‖₊ ≤ B := fun κ hκ => by
      rw [← norm_toNNReal]
      exact Real.toNNReal_le_toNNReal ((norm_cornerFactor_le _ _).trans
        (mul_le_mul hκ (add_le_add le_rfl hx) (by positivity) zero_le_two))
    refine ⟨key _ h2, key _ ?_⟩
    rw [norm_inv]
    exact inv_le_of_inv_le₀ two_pos (by norm_num at h3 ⊢; exact h3)
  have hM : IsSubstitution μ μ (interior strip) T M 3 B :=
    ⟨isOpen_interior.measurableSet, hTm.restrict,
      map_holoMap_le (fun z hz => hasDerivAt_cornerMap hz) mapsTo_cornerMap cornerInv_cornerMap
        fun x hx => (density_turn_le hx).1,
      (hfac measurable_turnFactor.1).restrict,
      ae_restrict_of_ae (hnorm.mono fun _ hx => hx.1)⟩
  have hI : IsSubstitution μ μ (interior strip) T
      (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) 3 1 :=
    ⟨hM.measurableSet, hM.aemeasurable, hM.map_le, aestronglyMeasurable_const,
      .of_forall fun _ => ContinuousLinearMap.norm_id_le⟩
  have hN : IsSubstitution μ μ (interior strip) id N 1 B :=
    ⟨isOpen_interior.measurableSet, aemeasurable_id,
      by rw [hres, Measure.map_id, ENNReal.coe_one, one_smul],
      (hfac measurable_turnFactor.1.inv).restrict,
      ae_restrict_of_ae (hnorm.mono fun _ hx => hx.2)⟩
  -- the values of the three substitutions
  have coeM : ∀ f : Lp (Fin d → ℂ) p μ, substitution hM f =ᵐ[μ] fun x => M x (f (T x)) :=
    fun f => by
      filter_upwards [coeFn_substitution hM f, ae_mem_interior {0}] with x hx hs
      exact hx.trans (indicator_of_mem hs _)
  have coeI : ∀ f : Lp (Fin d → ℂ) p μ, substitution hI f =ᵐ[μ] fun x => f (T x) :=
    fun f => by
      filter_upwards [coeFn_substitution hI f, ae_mem_interior {0}] with x hx hs
      exact hx.trans (indicator_of_mem hs _)
  have coeN : ∀ f : Lp (Fin d → ℂ) p μ, substitution hN f =ᵐ[μ] fun x => N x (f x) :=
    fun f => by
      filter_upwards [coeFn_substitution hN f, ae_mem_interior {0}] with x hx hs
      exact hx.trans (indicator_of_mem hs _)
  have hthree : ∀ᵐ x ∂μ, T (T (T x)) = x ∧ turnFactor x ≠ 0 := by
    filter_upwards [ae_mem_interior {0}] with x hs
    refine ⟨?_, fun e => ?_⟩
    · simp only [hT, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      rw [cornerMap_cornerMap (mem_interior_strip_iff.1 hs),
        cornerMap_cornerInv (mem_interior_strip_iff.1 hs),
        ContinuousLinearEquiv.apply_symm_apply]
    · have := (norm_turnFactor_le hs).2
      rw [e, norm_zero] at this
      norm_num at this
  have hone : ∀ (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ), cornerFactor L 1 v = v :=
    fun L v => by simp [cornerFactor_apply]
  exact ⟨
    ContinuousLinearEquiv.equivOfInverse (substitution hM)
      ((substitution hI).comp ((substitution hI).comp (substitution hN)))
      (fun f => Lp.ext (by
        filter_upwards [coeI (substitution hI (substitution hN (substitution hM f))),
          ae_turn (coeI (substitution hN (substitution hM f))),
          ae_turn (ae_turn (coeN (substitution hM f))), ae_turn (ae_turn (coeM f)),
          ae_turn (ae_turn (ae_turn hsq)), hthree, ae_turn (ae_turn hthree)]
          with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
        simp only [ContinuousLinearMap.comp_apply]
        rw [h₁, h₂, h₃, h₄]
        simp only [M, N, hT]
        rw [cornerFactor_cornerFactor h₅, inv_mul_cancel₀ h₇.2, hone]
        exact congrArg _ h₆.1))
      (fun f => Lp.ext (by
        filter_upwards [coeM (substitution hI (substitution hI (substitution hN f))),
          ae_turn (coeI (substitution hI (substitution hN f))),
          ae_turn (ae_turn (coeI (substitution hN f))),
          ae_turn (ae_turn (ae_turn (coeN f))), ae_turn hsq, hthree]
          with x h₁ h₂ h₃ h₄ h₅ h₆
        simp only [ContinuousLinearMap.comp_apply]
        have e := h₆.1
        simp only [hT] at e
        rw [h₁, h₂, h₃, h₄, e]
        simp only [M, N, hT]
        rw [cornerFactor_cornerFactor h₅, mul_inv_cancel₀ h₆.2, hone])), coeM⟩

end FloerAnalysis.Punctured
