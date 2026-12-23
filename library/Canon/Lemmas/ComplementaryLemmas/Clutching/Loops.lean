import Canon.Algebra.Lie.LoopGroup.ChernWeil
import Canon.Lemmas.ComplementaryLemmas.Clutching.Equivariant
import Canon.Lemmas.ComplementaryLemmas.Clutching.Smoothing
import Canon.Lemmas.ComplementaryLemmas.Clutching.Sphere
import Canon.Lemmas.ComplementaryLemmas.Clutching.SphereMap

/-!
# Circle bundles glued along a family of loops

A circle bundle over the product of the two-sphere with a manifold that is glued along a family of
loops has an equivariant map to the three-sphere. So the integrals of the Chern–Weil forms of degree
at least four vanish.
-/

open Set MulOpposite Manifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The horizontal part of a point of the sphere. -/
theorem norm_horizontal_sq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖horizontal x.1‖ ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [horizontal]
  linarith

/-- On the equator the horizontal part is a unit. -/
theorem norm_horizontal {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : x.1 2 = 0) :
    ‖horizontal x.1‖ = 1 := by
  have h1 := norm_horizontal_sq x
  rw [h] at h1
  nlinarith [norm_nonneg (horizontal x.1)]

/-- On the equator the direction is the horizontal part. -/
theorem coe_direction_horizontal {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : x.1 2 = 0) : (direction (horizontal x.1) : ℂ) = x.1 0 + x.1 1 * Complex.I := by
  have hne : horizontal x.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_horizontal h]; exact one_ne_zero)
  rw [coe_direction hne, norm_horizontal h, Complex.ofReal_one, div_one]
  exact Complex.mk_eq_add_mul_I _ _

variable {M : Type} [TopologicalSpace M]

/-- The horizontal part depends continuously on the point. -/
theorem continuous_horizontal :
    Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M => horizontal p.1.1 := by
  have h (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) :
      horizontal p.1.1 = p.1.1 0 + p.1.1 1 * Complex.I := Complex.mk_eq_add_mul_I _ _
  simp only [h]
  fun_prop

/-- A family of loops extended to the disc by rays. -/
def coneMap (f : C(M, basedLoops Circle)) (x : ℂ × M) : ℂ :=
  ‖x.1‖ * ((f x.2).1 (direction x.1) : ℂ)

/-- The norm of the extended family. -/
theorem norm_coneMap (f : C(M, basedLoops Circle)) (x : ℂ × M) : ‖coneMap f x‖ = ‖x.1‖ := by
  rw [coneMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- The extended family is continuous. -/
theorem continuous_coneMap (f : C(M, basedLoops Circle)) : Continuous (coneMap f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.1 = 0
  · have h0 : coneMap f x = 0 := norm_eq_zero.1 (by rw [norm_coneMap, hx, norm_zero])
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => (norm_coneMap f y).le) ?_
    have h : ContinuousAt (fun y : ℂ × M => ‖y.1‖) x := by fun_prop
    rwa [ContinuousAt, hx, norm_zero] at h
  · have h1 : ContinuousAt (fun y : ℂ × M => direction y.1) x :=
      (continuousOn_direction.continuousAt (isOpen_compl_singleton.mem_nhds hx)).comp
        continuousAt_fst
    have h2 : ContinuousAt (fun y : ℂ × M => (f y.2).1) x := by fun_prop
    have h3 : ContinuousAt (fun y : ℂ × M => ‖y.1‖) x := by fun_prop
    exact (Complex.continuous_ofReal.continuousAt.comp h3).mul
      (continuous_subtype_val.continuousAt.comp (h2.eval h1))

/-- **Equivariant maps of glued bundles.** A circle bundle that is glued along a family of loops has
a continuous equivariant map without zeros to the complex plane. -/
theorem exists_equivariant_of_isGluedAlong {f : C(M, basedLoops Circle)}
    {Q : PrincipalBundle.{0} Circle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)}
    (h : IsGluedAlong f Q) : ∃ ψ : Q.E → EuclideanSpace ℂ (Fin 2), Continuous ψ ∧
      (∀ (g : Circle) q, ψ (op g • q) = (g : ℂ) • ψ q) ∧ ∀ q, ψ q ≠ 0 := by
  obtain ⟨s, t, hs, hqs, ht, hqt, hst⟩ := h
  have hx2 : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M => p.1.1 2 := by
    fun_prop
  refine exists_continuous_equivariant (A := {p | 0 ≤ p.1.1 2}) (A' := {p | p.1.1 2 ≤ 0})
    (isClosed_le continuous_const hx2) (isClosed_le hx2 continuous_const)
    (eq_univ_of_forall fun p => le_total 0 (p.1.1 2)) hqs hs hqt ht
    (a := fun _ => !₂[1, 0]) (a' := fun p => !₂[coneMap f (horizontal p.1.1, p.2), -p.1.1 2])
    continuousOn_const ?_ (fun p hp h0 => ?_) (fun p hp h0 => ?_) (fun p hp => ?_)
  · refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact (continuous_coneMap f).comp (continuous_horizontal.prodMk continuous_snd)
    · exact (Complex.continuous_ofReal.comp hx2).neg
  · exact one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0)
  · have h1 : coneMap f (horizontal p.1.1, p.2) = 0 :=
      congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    have h2 : -(p.1.1 2 : ℂ) = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h0
    have h3 := norm_horizontal_sq p.1
    rw [← norm_coneMap f (horizontal p.1.1, p.2), h1, norm_zero,
      Complex.ofReal_eq_zero.1 (neg_eq_zero.1 h2)] at h3
    norm_num at h3
  · have h2 : p.1.1 2 = 0 := le_antisymm hp.2 hp.1
    refine ⟨_, hst p _ (coe_direction_horizontal h2), ?_⟩
    ext i
    fin_cases i
    · simp [coneMap, norm_horizontal h2]
    · simp [h2]

/-- **Vanishing in higher degree.** Over the product of the two-sphere with a closed manifold the
integral of a Chern–Weil form of degree at least four of a circle bundle that is glued along a
family of loops over a smooth cycle is zero. -/
theorem chainIntegral_eq_zero_of_isGluedAlong {EM HM : Type} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M] [CompactSpace M]
    [T2Space M] {f : C(M, basedLoops Circle)} {EQ HQ : Type} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    {Q : PrincipalBundle.{0} Circle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)}
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth ((𝓡 2).prod IM) (𝓡 1) IQ}
    {Θ : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra (𝓡 1) Circle} (h : IsGluedAlong f Q)
    (hΘ : Q.IsConnection (𝓡 1) IQ hQ Θ) {k : ℕ} (hk : 0 < k)
    (pol : LieGroup.invariantForms (𝓡 1) Circle (k + 1))
    {χ : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) →
      TangentSpace ((𝓡 2).prod IM) x [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hχ : pullback IQ ((𝓡 2).prod IM) Q.proj χ =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IQ pol Θ)
    {z : SmoothSimplex ((𝓡 2).prod IM) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)
      (2 * k + 1 + 1) →₀ ℤ} (hz : chainBoundary (2 * k + 1) z = 0) :
    chainIntegral ((𝓡 2).prod IM) χ z = 0 := by
  obtain ⟨ψ, hψ, hmul, h0⟩ := exists_equivariant_of_isGluedAlong h
  obtain ⟨φ, hφ, hφm, hφn⟩ := exists_contMDiff_equivariant hQ hψ hmul h0
  exact chainIntegral_eq_zero hφ hφm hφn hΘ hk pol hχ hz

end ComplementaryLemmas.Clutching
