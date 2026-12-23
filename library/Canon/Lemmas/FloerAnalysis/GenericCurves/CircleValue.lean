/-
Cauchy's integral for the value of a function along a section, smooth in the section.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# Values along sections by Cauchy's integral

The value of a section at a moving point of the strip is not a smooth function of the section and
the point.  Where a function along the section is holomorphic, the integral over a circle gives its
value, and this integral is smooth.

## Main definitions

* `FloerAnalysis.GenericCurves.circleValue`: Cauchy's integral of a function along a section.

## Main results

* `FloerAnalysis.GenericCurves.circleValue_eq`: for a holomorphic function it is the value.
* `FloerAnalysis.GenericCurves.contDiffOn_circleValue`: it is smooth.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis Filter Complex
open FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal BoundedContinuousFunction Topology Real

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}

/-- Cauchy's integral over the circle of radius `r` about `a` for the value at a point of the
function `g` along a section, with a parameter. -/
def circleValue (g : ℂ × P × (Fin d → ℂ) → Fin d → ℂ) (a : ℂ) (r : ℝ)
    (z : P × StripSections d p × ℂ) : Fin d → ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ w in C(a, r), (w - z.2.2)⁻¹ • g (w, z.1, CR.rep z.2.1 (w.re, w.im))

/-- For a holomorphic function the integral is its value. -/
theorem circleValue_eq {g : ℂ × P × (Fin d → ℂ) → Fin d → ℂ} {a : ℂ} {r : ℝ}
    {z : P × StripSections d p × ℂ}
    (hg : DiffContOnCl ℂ (fun w => g (w, z.1, CR.rep z.2.1 (w.re, w.im))) (ball a r))
    (hz : z.2.2 ∈ ball a r) :
    circleValue g a r z = g (z.2.2, z.1, CR.rep z.2.1 (z.2.2.re, z.2.2.im)) := by
  rw [circleValue, hg.circleIntegral_sub_inv_smul hz, smul_smul,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The integral is smooth in the parameter, the section and the point. -/
theorem contDiffOn_circleValue (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set (ℂ × P × (Fin d → ℂ))}
    (hO : IsOpen O) {g : ℂ × P × (Fin d → ℂ) → Fin d → ℂ} (hg : ContDiffOn ℝ ∞ g O) {a : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ w ∈ closedBall a r, w.re ∈ Icc (0 : ℝ) 1) :
    let D := {z : P × StripSections d p × ℂ | z.2.2 ∈ ball a r ∧
      ∀ w ∈ closedBall a r, (w, z.1, CR.rep z.2.1 (w.re, w.im)) ∈ O}
    IsOpen D ∧ ContDiffOn ℝ ∞ (circleValue g a r) D := by
  intro D
  -- the sections along the plane, with the parameter and the point
  let c : P × ℂ →L[ℝ] ℂ →ᵇ P × ℂ := LinearMap.mkContinuous
    ⟨⟨fun t => .const ℂ t, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun t => by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_const_le t
  let e : C(ℂ, ℝ × ℝ) := ⟨fun w => (w.re, w.im), by fun_prop⟩
  let j : P × StripSections d p × ℂ →L[ℝ] ℂ →ᵇ P × (Fin d → ℂ) × ℂ :=
    (((ContinuousLinearMap.fst ℝ P ℂ).prod
      ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) ℂ).comp (ContinuousLinearMap.snd ℝ P ℂ))
        ).compLeftContinuousBounded ℂ).comp (c.comp ((ContinuousLinearMap.fst ℝ P _).prod
          ((ContinuousLinearMap.snd ℝ _ ℂ).comp (ContinuousLinearMap.snd ℝ P _)))) +
    (((ContinuousLinearMap.inr ℝ P ((Fin d → ℂ) × ℂ)).comp
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ)).compLeftContinuousBounded ℂ).comp
        ((BoundedContinuousFunction.compContinuousCLM _ ℝ e).comp
          ((stripEval hp hp').comp ((ContinuousLinearMap.fst ℝ _ ℂ).comp
            (ContinuousLinearMap.snd ℝ P _))))
  have hj : ∀ z, ∀ w ∈ closedBall a r, j z w = (z.1, CR.rep z.2.1 (w.re, w.im), z.2.2) :=
    fun z w hw => by
    have h1 : stripEval hp hp' z.2.1 (e w) = CR.rep z.2.1 (w.re, w.im) := by
      rw [stripEval_apply, stripClamp_of_mem ⟨ha w hw, mem_univ _⟩]
      rfl
    exact Prod.ext (add_zero z.1) (Prod.ext ((zero_add _).trans h1) (add_zero z.2.2))
  have hopen := (SeidelSmith.contDiffOn_integral (isCompact_closedBall a r) (μ := (0 : Measure ℂ))
    (by simp) (c := fun _ => (0 : ℝ →L[ℝ] ℝ)) continuous_const
    (O := {b : ℂ × P × (Fin d → ℂ) × ℂ | (b.1, b.2.1, b.2.2.1) ∈ O}) (hO.preimage (by fun_prop))
    (g := fun _ => 0) contDiffOn_const j).1
  -- the integrand
  let G : ℝ × P × (Fin d → ℂ) × ℂ → Fin d → ℂ := fun b => (2 * π * I : ℂ)⁻¹ •
    deriv (circleMap a r) b.1 • (circleMap a r b.1 - b.2.2.2)⁻¹ •
      g (circleMap a r b.1, b.2.1, b.2.2.1)
  let O' := {b : ℝ × P × (Fin d → ℂ) × ℂ | circleMap a r b.1 ≠ b.2.2.2 ∧
    (circleMap a r b.1, b.2.1, b.2.2.1) ∈ O}
  have hO' : IsOpen O' := (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    (hO.preimage (by fun_prop))
  have hG : ContDiffOn ℝ ∞ G O' := by
    have h1 : ContDiff ℝ ∞ fun b : ℝ × P × (Fin d → ℂ) × ℂ => circleMap a r b.1 :=
      (contDiff_circleMap a r).comp contDiff_fst
    have h2 : ContDiffOn ℝ ∞ (fun b : ℝ × P × (Fin d → ℂ) × ℂ =>
        (circleMap a r b.1 - b.2.2.2)⁻¹) O' :=
      (h1.sub (by fun_prop)).contDiffOn.inv fun b hb => sub_ne_zero.2 hb.1
    have h3 : ContDiff ℝ ∞ fun b : ℝ × P × (Fin d → ℂ) × ℂ => deriv (circleMap a r) b.1 := by
      simp only [deriv_circleMap]
      exact ((contDiff_circleMap 0 r).comp contDiff_fst).mul contDiff_const
    have h4 : ContDiffOn ℝ ∞ (fun b : ℝ × P × (Fin d → ℂ) × ℂ =>
        g (circleMap a r b.1, b.2.1, b.2.2.1)) O' :=
      hg.comp (h1.prodMk (by fun_prop)).contDiffOn fun b hb => hb.2
    exact (contDiffOn_const (c := (2 * π * I : ℂ)⁻¹)).smul (h3.contDiffOn.smul (h2.smul h4))
  have hint := (SeidelSmith.contDiffOn_integral (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    (μ := volume.restrict (Ioc 0 (2 * π))) (by
      rw [Measure.restrict_apply measurableSet_Icc.compl,
        (disjoint_compl_left_iff_subset.2 Ioc_subset_Icc_self).inter_eq, measure_empty])
    (c := fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) continuous_const hO' hG
    ((BoundedContinuousFunction.compContinuousCLM _ ℝ ⟨circleMap a r, by fun_prop⟩).comp j)).2.1
  have hD : D = {z | z.2.2 ∈ ball a r} ∩ {z | ∀ w ∈ closedBall a r,
      (w, j z w) ∈ {b : ℂ × P × (Fin d → ℂ) × ℂ | (b.1, b.2.1, b.2.2.1) ∈ O}} := by
    ext z
    refine and_congr_right fun _ => forall₂_congr fun w hw => ?_
    rw [hj z w hw]
    rfl
  refine ⟨hD ▸ (isOpen_ball.preimage (by fun_prop)).inter hopen,
    (hint.mono fun z hz θ _ => ?_).congr fun z hz => ?_⟩
  · have hw := circleMap_mem_sphere a hr θ
    have h1 := hj z _ (sphere_subset_closedBall hw)
    show (θ, j z (circleMap a r θ)) ∈ O'
    rw [h1]
    refine ⟨fun h => ?_, hz.2 _ (sphere_subset_closedBall hw)⟩
    have h2 : z.2.2 ∈ ball a r := hz.1
    rw [← (show circleMap a r θ = z.2.2 from h), mem_ball, mem_sphere.1 hw] at h2
    exact lt_irrefl _ h2
  · rw [circleValue, circleIntegral, intervalIntegral.integral_of_le (by positivity),
      ← integral_smul]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    show _ = G (θ, j z (circleMap a r θ))
    rw [hj z _ (sphere_subset_closedBall (circleMap_mem_sphere a hr θ))]

end FloerAnalysis.GenericCurves
