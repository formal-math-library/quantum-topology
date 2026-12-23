import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sets without local equations

The union of the two coordinate axes of the plane has no local equation at the origin, nor has
the closed half line `[0, ∞) × {0}` at its end point, and a point of the plane has no local
equation consisting of a single function, nor a local defining submersion with values in the
real line.  A point of a complete space of infinite dimension has no local defining submersion
with values in a finite-dimensional space, and the sequence space `ℓ²` has infinite dimension.  The closed half line is the zero set of a smooth map of the plane
whose derivative at the end point is not onto.  These facts separate the tangent space of
`Canon.Bordism.Higher.TangentSpace` from variants of its definition.
-/

open scoped ContDiff Topology

namespace HigherBord

/-- The union of the two coordinate axes of the plane has no local equation at the origin: the
derivative of one would vanish on both axes, hence everywhere, so that the set would contain a
neighbourhood of the origin. -/
theorem not_isLocalEquation_cross {c : ℕ} (F : (Fin 2 → ℝ) → Fin c → ℝ) :
    ¬ IsLocalEquation {x : Fin 2 → ℝ | x 0 * x 1 = 0} 0 F := by
  intro hF
  have hkill : ∀ v : Fin 2 → ℝ, v 0 * v 1 = 0 → fderiv ℝ F 0 v = 0 := by
    intro v hv
    refine hF.fderiv_velocity_eq_zero (γ := fun s : ℝ => (0 : Fin 2 → ℝ) + s • v)
      (hasDerivAt_line 0 v) (by simp) (Filter.Eventually.of_forall fun s => ?_)
    simp only [Set.mem_ofPred_eq, zero_add, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * hv
  have hzero : ∀ v : Fin 2 → ℝ, fderiv ℝ F 0 v = 0 := by
    intro v
    have hv : v = ![v 0, 0] + ![0, v 1] := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, hkill ![v 0, 0] (by simp), hkill ![0, v 1] (by simp), add_zero]
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨v, hv⟩ := hF.2.1 fun _ => 1
    have := congrFun ((hzero v).symm.trans hv) ⟨0, Nat.pos_of_ne_zero hc⟩
    simp at this
  subst hc
  obtain ⟨-, -, U, hU, h0U, hMU⟩ := hF
  have hUM : U ⊆ {x : Fin 2 → ℝ | x 0 * x 1 = 0} := by
    intro y hy
    have hy' : y ∈ F ⁻¹' {0} ∩ U := ⟨Subsingleton.elim _ _, hy⟩
    rw [← hMU] at hy'
    exact hy'.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hmem : (fun _ => ε / 2 : Fin 2 → ℝ) ∈ Metric.ball (0 : Fin 2 → ℝ) ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h := hUM (hball hmem)
  simp only [Set.mem_ofPred_eq] at h
  nlinarith

/-- A point of the plane has no local equation consisting of a single function: its local
equations consist of two. -/
theorem not_isLocalEquation_singleton_one (F : (Fin 2 → ℝ) → Fin 1 → ℝ) :
    ¬ IsLocalEquation {(0 : Fin 2 → ℝ)} 0 F := by
  intro hF
  have hid : IsLocalEquation {(0 : Fin 2 → ℝ)} 0 (fun e : Fin 2 → ℝ =>
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) e - 0) := by
    refine isLocalEquation_affine (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0
      Function.surjective_id isOpen_univ trivial ?_
    ext y
    simp
  exact absurd (hF.card_eq hid rfl) (by decide)

/-- The closed half line `[0, ∞) × {0}` of the plane has no local equation at its end point: the
derivative of one would kill the direction of the half line, which is the velocity of no curve in
the half line through the end point. -/
theorem not_isLocalEquation_closedHalfLine {c : ℕ} (F : ℝ × ℝ → Fin c → ℝ) :
    ¬ IsLocalEquation {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} (0, 0) F := by
  intro hF
  have h0 : ((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} := ⟨le_rfl, rfl⟩
  have hker : fderiv ℝ F (0, 0) (1, 0) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => F ((0, 0) + t • ((1, 0) : ℝ × ℝ)))
        (fderiv ℝ F (0, 0) (1, 0)) 0 :=
      (hF.differentiableAt (0, 0)).hasFDerivAt.hasLineDerivAt (1, 0)
    have htend : Filter.Tendsto (fun t : ℝ => ((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ))
        (𝓝[Set.Ici 0] 0) (𝓝 (0, 0)) := by
      have hc : Continuous fun t : ℝ => ((0, 0) : ℝ × ℝ) + t • ((1, 0) : ℝ × ℝ) := by fun_prop
      exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hev : (fun t : ℝ => F ((0, 0) + t • ((1, 0) : ℝ × ℝ))) =ᶠ[𝓝[Set.Ici 0] 0]
        fun _ => 0 := by
      refine hF.eventually_eq_zero htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨by simpa using ht, by simp⟩
    have h2 : HasDerivWithinAt (fun t : ℝ => F ((0, 0) + t • ((1, 0) : ℝ × ℝ))) 0
        (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : Fin c → ℝ)).congr_of_eventuallyEq hev
        (by simpa using hF.apply_eq_zero h0)
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ hline.hasDerivWithinAt h2
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve h0 hker
  have hg : HasDerivAt (fun t => (γ t).1) 1 0 := hγ.fst
  have hmin : IsLocalMin (fun t => (γ t).1) 0 := by
    filter_upwards [hγM] with t ht
    simpa [hγ0] using ht.1
  exact one_ne_zero (hmin.hasDerivAt_eq_zero hg)

/-- The map `p ↦ (p.2, φ (-p.1))` of the plane, for a smooth function `φ` that vanishes exactly
on the half line of the non-positive numbers, is smooth and has the closed half line
`[0, ∞) × {0}` as its zero set. -/
noncomputable def halfLineEquation (p : ℝ × ℝ) : ℝ × ℝ := (p.2, expNegInvGlue (-p.1))

/-- The equation of the closed half line is smooth. -/
theorem contDiff_halfLineEquation : ContDiff ℝ ∞ halfLineEquation :=
  contDiff_snd.prodMk (expNegInvGlue.contDiff.comp contDiff_fst.neg)

/-- The zero set of the equation of the closed half line is the closed half line. -/
theorem halfLineEquation_eq_zero_iff (p : ℝ × ℝ) :
    halfLineEquation p = 0 ↔ 0 ≤ p.1 ∧ p.2 = 0 := by
  simp [halfLineEquation, Prod.ext_iff, and_comm]

/-- The derivative at the origin of the equation of the closed half line does not kill the
second basis vector: its first component there is `1`. -/
theorem fderiv_halfLineEquation_ne_zero : fderiv ℝ halfLineEquation (0, 0) (0, 1) ≠ 0 := by
  have hd : DifferentiableAt ℝ halfLineEquation (0, 0) :=
    contDiff_halfLineEquation.differentiable (by simp) (0, 0)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (halfLineEquation p).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ halfLineEquation (0, 0))) (0, 0) :=
    hd.hasFDerivAt.fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (halfLineEquation p).1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := hasFDerivAt_snd
  have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (h1.unique h2)
  intro h
  simp [h] at h3

/-- A point of the plane has no local defining submersion with values in the real line: the
derivative of one would be an injective linear map from the plane to the line. -/
theorem not_isLocalDefiningSubmersion_singleton_real (F : (Fin 2 → ℝ) → ℝ) :
    ¬ IsLocalDefiningSubmersion {(0 : Fin 2 → ℝ)} 0 F := fun hF => by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ F 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)) hF.injective_fderiv_of_singleton
  simp at h

section Infinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A point of a complete space of infinite dimension has no local defining submersion with
values in a finite-dimensional space: the derivative of one would be injective. -/
theorem not_isLocalDefiningSubmersion_singleton [CompleteSpace E] [FiniteDimensional ℝ G]
    (hE : ¬ FiniteDimensional ℝ E) (x : E) (F : E → G) :
    ¬ IsLocalDefiningSubmersion {x} x F := fun hF =>
  hE (FiniteDimensional.of_injective (fderiv ℝ F x : E →ₗ[ℝ] G) hF.injective_fderiv_of_singleton)

/-- The space `ℓ²` of the square summable sequences of real numbers has infinite dimension: the
sequences with a single entry `1` are linearly independent. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
  intro h
  have hli : LinearIndependent ℝ fun n : ℕ => (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f i) hg
    simp only [lp.coeFn_sum] at h1
    rw [Finset.sum_apply] at h1
    simpa only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, if_true, lp.coeFn_zero,
      Pi.zero_apply] using h1
  have := hli.finite
  exact not_finite ℕ

end Infinite

end HigherBord
