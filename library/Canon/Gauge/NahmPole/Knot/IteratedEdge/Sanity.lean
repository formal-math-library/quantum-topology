/-
Tests for elliptic iterated-edge operators along a knot.
-/
import Canon.Gauge.NahmPole.EdgeSobolev.Sanity
import Canon.Gauge.NahmPole.KernelElement.Witnesses.EuclideanBall
import Canon.Gauge.NahmPole.Knot.Condition.Sanity
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Gauge.NahmPole.Knot.IteratedEdge.Witnesses.Oscillation
import Canon.Gauge.NahmPole.Knot.WeightedSpaces.Witnesses.BallKnot
import Canon.Gauge.NahmPole.Linearisation.Sanity
import Canon.Gauge.NahmPole.Linearisation.Witnesses.RootPole
import Canon.Gauge.NahmPole.UniformlyDegenerate.Sanity
import Canon.Gauge.PrincipalTriple.Sanity
import Canon.Lemmas.FurtherTheory.NahmPole.StraightChart
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.Criterion
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.PowerFields
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Elliptic
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Export

/-!
# Tests for elliptic iterated-edge operators

* In the standard chart of the half space, with `R² = (x¹)² + (x²)² + y²`, the operators
  `(1 + y/R) (y D + k)` with `D` the quaternionic Dirac operator are elliptic iterated-edge and
  not uniformly degenerate, since their coefficients depend on the direction at the knot.
* `R D` (an edge operator), `(y/R) y D`, `R y D` and `(R + y/R) y D` (symbol zero at the side face,
  at the front face, at the corner only), a term `(y/R²) u`, an operator with non-surjective
  symbol and `y ∂_y` alone are none.
* The symbol is determined by the operator on the whole blow-up, and the operator on `y > 0` by
  the first jets of its argument.
* In the coordinates `(x⁰, R, ω)` of the blow-up, `y ∂_μ` and the fields `s R ∂₀`, `s R ∂_R`,
  `s ∂_ω` are combinations of each other.  With a term of order zero that is smooth up to the faces
  the notion is that of the combinations of these fields with coefficients smooth on the blow-up and
  an invertible symbol.
* In coordinates that are only continuous no operator is elliptic iterated-edge.
* A factor `1 + |x⁰|` or `1 + √(y/R)` (leading coefficients not smooth in the interior, or not up to
  the side face) and a term `|x⁰| u` are not allowed, a term `√(y/R) u` is.
* On a manifold with a link, too, the case `k = ∞` is that of the combinations of these fields with
  smooth coefficients.  The notion gets stronger with `k`, and `k = 0` asks nothing of the term of
  order zero that the notion in charts does not ask.
* The expressions on a pair of sections, divided by `y`, are those of a two-form and two scalars:
  they obey the rules of change between charts and between trivialisations.  Expressions that are
  elliptic in every chart but belong to different operators are rejected.
* For the Higgs field `R⁻¹ i dx⁰`, singular like the model at the knot, at the knot solution of
  charge one for `SO(3)`, and at the zero fields on the closed four-ball with a circle in its
  boundary, the linearisation is elliptic in the iterated-edge calculus of the knot with `k = ∞`.
  For the first of these it is not uniformly degenerate.
* For `yᵃ Rᵇ i dx⁰` it is not elliptic when `a + b = -2`, with the axis as the link or with none,
  and not with `k = 1` when `a + b = -1/2`.
* A solution on the closed four-ball that oscillates at the boundary has a linearisation that is
  elliptic in the calculus of the circle with `k = 0` and not with `k = 1`.  So has, for every
  compact simple group, a solution with the Nahm pole condition modified along the axis.
* At fields with the knot condition along a link the charts that are looked at cover.
* Away from the axis, and for the empty link, the notion is that of uniformly degenerate
  operators, which are iterated-edge for every link; the link lies in the boundary.
-/

noncomputable section

namespace KapustinWitten.IteratedEdgeSanity

open Set Filter HalfSpace UniformlyDegenerateSanity
open scoped Topology Quaternion Manifold ContDiff Matrix.Norms.Frobenius

open ComparisonTheorems.IteratedEdge

set_option maxSynthPendingDepth 3

universe w

/-- The normal coordinate of a point of the blow-up is `R s`. -/
theorem knotBlowDown_three (p : ℝ × ℝ × (Fin 3 → ℝ)) :
    knotBlowDown p 3 = p.2.1 * p.2.2 2 :=
  rfl

/-- The distance from the axis of a point of the blow-up is its second coordinate. -/
theorem radius_knotBlowDown {p : ℝ × ℝ × (Fin 3 → ℝ)} (hR : 0 ≤ p.2.1)
    (hθ : ∑ a, p.2.2 a ^ 2 = 1) : radius (knotBlowDown p) = p.2.1 := by
  rw [Fin.sum_univ_three] at hθ
  have h : knotBlowDown p 1 ^ 2 + knotBlowDown p 2 ^ 2 + knotBlowDown p 3 ^ 2 = p.2.1 ^ 2 := by
    change (p.2.1 * p.2.2 0) ^ 2 + (p.2.1 * p.2.2 1) ^ 2 + (p.2.1 * p.2.2 2) ^ 2 = p.2.1 ^ 2
    linear_combination p.2.1 ^ 2 * hθ
  rw [radius, h, Real.sqrt_sq hR]

/-- The blow-down map is smooth. -/
theorem contDiff_knotBlowDown : ContDiff ℝ ∞ knotBlowDown := by
  refine contDiff_pi.2 fun μ => ?_
  fin_cases μ <;> simp [knotBlowDown] <;> fun_prop

/-- The blow-down map is continuous. -/
theorem continuous_knotBlowDown : Continuous knotBlowDown :=
  contDiff_knotBlowDown.continuous

/-- The distance from the axis is continuous. -/
theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

/-- Off the axis it is smooth. -/
theorem contDiffAt_radius {z : Coord} (hz : radius z ≠ 0) : ContDiffAt ℝ ∞ radius z := by
  refine ContDiffAt.sqrt (by fun_prop) fun h => hz ?_
  rw [radius, h, Real.sqrt_zero]

/-- A continuous function on a set has its limit along paths in it. -/
theorem tendsto_of_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {s : Set X} (hf : ContinuousOn f s) {c : ℝ → X} (hc : Continuous c) (h0 : c 0 ∈ s)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ s) :
    Tendsto (fun t => f (c t)) (𝓝[>] 0) (𝓝 (f (c 0))) :=
  (hf (c 0) h0).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left nhdsWithin_le_nhds, hev⟩)

/-- A function that is `1/t` times something continuous cannot be `1` in the limit. -/
theorem false_of_smul_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Nontrivial A]
    {f : ℝ → A} {v : A} (hf : Tendsto f (𝓝[>] 0) (𝓝 v)) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, t • f t = 1) :
    False := by
  have h1 : Tendsto (fun t : ℝ => t • f t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul hf
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (h.mono fun _ => Eq.symm)) h1)

section General

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {L : (Coord → V) → Coord → F}

/-- An argument on which the formula at a point gives `y` times one coefficient. -/
theorem exists_jet (z : Coord) (μ : Fin 4) (v : V) :
    ∃ u : Coord → V, DifferentiableAt ℝ u z ∧
      (∀ ν, fderiv ℝ u z (Pi.single ν 1) = (Pi.single μ v : Fin 4 → V) ν) ∧
      ∀ (a : Fin 4 → V →L[ℝ] F) (b : V →L[ℝ] F),
        ∑ ν, a ν (z 3 • fderiv ℝ u z (Pi.single ν 1)) + b (u z) = z 3 • a μ v := by
  obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet z (0 : V) (Pi.single μ v)
  refine ⟨u, hu, hu1, fun a b => ?_⟩
  simp only [hu0, hu1, map_zero, add_zero]
  rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
  simp

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The coefficients of the derivatives are determined by the operator on the whole blow-up, on
both faces and at their corner too. -/
theorem coefficient_unique {a a' : Fin 4 → ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F}
    {b b' : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F}
    (ha : ∀ μ, ContinuousOn (a μ) (knotBlowUp φ)) (ha' : ∀ μ, ContinuousOn (a' μ) (knotBlowUp φ))
    (h : ∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
      DifferentiableAt ℝ u (knotBlowDown p) →
        L u (knotBlowDown p) =
          ∑ μ, a μ p (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single μ 1)) +
            b p (u (knotBlowDown p)))
    (h' : ∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
      DifferentiableAt ℝ u (knotBlowDown p) →
        L u (knotBlowDown p) =
          ∑ μ, a' μ p (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single μ 1)) +
            b' p (u (knotBlowDown p)))
    {p : ℝ × ℝ × (Fin 3 → ℝ)} (hp : p ∈ knotBlowUp φ) (μ : Fin 4) (v : V) :
    a μ p v = a' μ p v := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  obtain ⟨x, R, θ⟩ := p
  obtain ⟨hR, hθ, hs, hdom⟩ := hp
  simp only at hR hθ hs
  rw [Fin.sum_univ_three] at hθ
  set N : ℝ → ℝ := fun t => Real.sqrt (1 + 2 * |t| * θ 2 + t ^ 2) with hN
  have hN1 : ∀ t, 1 ≤ N t := fun t => by
    rw [hN, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg t, sq_nonneg t, Real.sqrt_one])
  set c : ℝ → ℝ × ℝ × (Fin 3 → ℝ) := fun t =>
    (x, R + |t|, (N t)⁻¹ • ![θ 0, θ 1, θ 2 + |t|]) with hc
  have hcc : Continuous c := by
    have hNc : Continuous fun t => (N t)⁻¹ :=
      Continuous.inv₀ (by rw [hN]; fun_prop) fun t => (zero_lt_one.trans_le (hN1 t)).ne'
    refine continuous_const.prodMk ((continuous_const.add continuous_abs).prodMk (hNc.smul ?_))
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hc0 : c 0 = (x, R, θ) := by
    have : N 0 = 1 := by simp [hN]
    simp only [hc, this, inv_one, one_smul, abs_zero, add_zero]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i
    fin_cases i <;> rfl
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ knotBlowUp φ ∧ 0 < knotBlowDown (c t) 3 := by
    have hU0 : knotBlowDown (c 0) ∈ U := by
      rw [hUe] at hdom
      rw [hc0]
      exact hdom.1
    filter_upwards [((continuous_knotBlowDown.comp hcc).tendsto 0).mono_left
      nhdsWithin_le_nhds (hU.mem_nhds hU0), self_mem_nhdsWithin] with t htU (ht : 0 < t)
    have hNp : 0 < N t := zero_lt_one.trans_le (hN1 t)
    have hy : 0 < knotBlowDown (c t) 3 := by
      rw [knotBlowDown_three]
      simp only [hc, Pi.smul_apply, smul_eq_mul, abs_of_pos ht]
      exact mul_pos (by linarith)
        (mul_pos (inv_pos.2 hNp) (by simpa using add_pos_of_nonneg_of_pos hs ht))
    refine ⟨⟨?_, ?_, ?_, hUe ▸ ⟨htU, hy.le⟩⟩, hy⟩
    · simp only [hc]
      positivity
    · have hN2 : N t ^ 2 = 1 + 2 * |t| * θ 2 + t ^ 2 :=
        Real.sq_sqrt (by nlinarith [abs_nonneg t, sq_nonneg t])
      simp only [hc, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hN2]
      rw [← mul_add, ← mul_add, inv_mul_eq_iff_eq_mul₀ (by nlinarith [abs_nonneg t, sq_nonneg t])]
      simp [abs_of_pos ht]
      linear_combination hθ
    · simp only [hc, Pi.smul_apply, smul_eq_mul, abs_of_pos ht]
      exact mul_nonneg (inv_nonneg.2 hNp.le) (by simpa using add_nonneg hs ht.le)
  have hmem : c 0 ∈ knotBlowUp φ := by
    rw [hc0]
    exact ⟨hR, by simpa [Fin.sum_univ_three] using hθ, hs, hdom⟩
  have l := tendsto_of_path ((ha μ).clm_apply (continuousOn_const (c := v))) hcc hmem
    (hev.mono fun t ht => ht.1)
  have l' := tendsto_of_path ((ha' μ).clm_apply (continuousOn_const (c := v))) hcc hmem
    (hev.mono fun t ht => ht.1)
  rw [hc0] at l l'
  refine tendsto_nhds_unique l (l'.congr' ?_)
  filter_upwards [hev] with t ⟨htp, hty⟩
  obtain ⟨u, hu, -, e⟩ := exists_jet (F := F) (knotBlowDown (c t)) μ v
  have e' := (h u _ htp hty hu).symm.trans (h' u _ htp hty hu)
  rw [e (fun ν => a ν (c t)) (b (c t)), e (fun ν => a' ν (c t)) (b' (c t))] at e'
  exact (smul_right_injective F hty.ne' e').symm

variable [IsManifold (𝓡∂ 4) ∞ W]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A uniformly degenerate operator is iterated-edge. -/
theorem isEllipticIteratedEdgeOn_of_uniformlyDegenerate {k : ℕ∞ω}
    (h : IsEllipticUniformlyDegenerateOn φ L k) : IsEllipticIteratedEdgeOn φ L := by
  obtain ⟨hφ, a, b, ha, hb, hb', heq, hbij⟩ := h
  exact ⟨hφ, fun μ p => a μ (knotBlowDown p), fun p => b (knotBlowDown p),
    fun μ => (ha μ).comp contDiff_knotBlowDown.contDiffOn fun p hp => hp.2.2.2,
    hb.continuousOn.comp continuous_knotBlowDown.continuousOn fun p hp => hp.2.2.2,
    hb'.comp contDiff_knotBlowDown.contDiffOn fun p hp => ⟨hp.1.2.2.2, hp.2⟩,
    fun u p hp hy hu => heq u _ hp.2.2.2 hy hu, fun p hp ξ hξ => hbij _ hp.2.2.2 ξ hξ⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- On the blow-up its zero order coefficient is as smooth as on the chart. -/
theorem exists_zeroOrder_of_uniformlyDegenerate {k : ℕ∞ω}
    (h : IsEllipticUniformlyDegenerateOn φ L k) :
    ∃ b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F, ContDiffOn ℝ k b (knotBlowUp φ) ∧
      ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
        L (fun _ => v) (knotBlowDown p) = b p v := by
  obtain ⟨-, a, b, -, hb, -, heq, -⟩ := h
  have hd : ContDiff ℝ k knotBlowDown := contDiff_pi.2 fun μ => by
    fin_cases μ <;> simp [knotBlowDown] <;> fun_prop
  exact ⟨fun p => b (knotBlowDown p), hb.comp hd.contDiffOn fun p hp => hp.2.2.2,
    fun v p hp hy => by simpa using heq (fun _ => v) _ hp.2.2.2 hy (differentiableAt_const v)⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- In a chart that does not meet the axis the notion is that of uniformly degenerate operators. -/
theorem isEllipticIteratedEdgeOn_iff (hax : ∀ z ∈ domain φ, radius z ≠ 0) :
    IsEllipticIteratedEdgeOn φ L ↔ IsEllipticUniformlyDegenerateOn φ L := by
  refine ⟨?_, isEllipticIteratedEdgeOn_of_uniformlyDegenerate⟩
  rintro ⟨hφ, a, b, ha, hb, hb', heq, hbij⟩
  set σ : Coord → ℝ × ℝ × (Fin 3 → ℝ) := fun z =>
    (z 0, radius z, (radius z)⁻¹ • ![z 1, z 2, z 3]) with hσ
  have hsc : ContDiffOn ℝ ∞ σ (domain φ) := fun z hz => by
    have hr : ContDiffAt ℝ ∞ radius z := contDiffAt_radius (hax z hz)
    refine ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.prodMk
      (hr.prodMk ((hr.inv (hax z hz)).smul ?_))).contDiffWithinAt
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hdown : ∀ z ∈ domain φ, knotBlowDown (σ z) = z := fun z hz => by
    have := hax z hz
    ext μ
    fin_cases μ <;> simp [knotBlowDown, hσ] <;> field_simp
  have hmem : ∀ z ∈ domain φ, σ z ∈ knotBlowUp φ := fun z hz => by
    refine ⟨Real.sqrt_nonneg _, ?_, mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
      (nonneg_of_mem_domain hz), by rw [hdown z hz]; exact hz⟩
    have h2 : radius z ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := Real.sq_sqrt (by positivity)
    have h0 := pow_ne_zero 2 (hax z hz)
    simp only [hσ, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
      Matrix.cons_val]
    rw [← mul_add, ← mul_add, ← h2, inv_mul_cancel₀ h0]
  refine ⟨hφ, fun μ z => a μ (σ z), fun z => b (σ z), fun μ => (ha μ).comp hsc hmem,
    contDiffOn_zero.2 (hb.comp hsc.continuousOn hmem),
    hb'.comp (hsc.mono inter_subset_left) fun z hz =>
      ⟨hmem z hz.1, by simpa only [mem_ofPred_eq, hdown z hz.1] using hz.2⟩,
    fun u z hz hy hu => ?_, fun z hz ξ hξ => hbij _ (hmem z hz) ξ hξ⟩
  have := heq u (σ z) (hmem z hz) (by rw [hdown z hz]; exact hy) (by rw [hdown z hz]; exact hu)
  rwa [hdown z hz] at this

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Where `y > 0` the values of the operator depend only on the first jets of the argument. -/
theorem eq_of_jet_eq (h : IsEllipticIteratedEdgeOn φ L) {p : ℝ × ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ knotBlowUp φ) (hy : 0 < knotBlowDown p 3) {u u' : Coord → V}
    (hu : DifferentiableAt ℝ u (knotBlowDown p)) (hu' : DifferentiableAt ℝ u' (knotBlowDown p))
    (h0 : u (knotBlowDown p) = u' (knotBlowDown p))
    (h1 : fderiv ℝ u (knotBlowDown p) = fderiv ℝ u' (knotBlowDown p)) :
    L u (knotBlowDown p) = L u' (knotBlowDown p) := by
  obtain ⟨-, a, b, -, -, -, heq, -⟩ := h
  rw [heq u p hp hy hu, heq u' p hp hy hu', h0, h1]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- With a factor that is a smooth non-vanishing function of the direction it is still
iterated-edge: `(1 + y/R) L` is. -/
theorem isEllipticIteratedEdgeOn_angular (h : IsEllipticUniformlyDegenerateOn φ L) :
    IsEllipticIteratedEdgeOn φ (fun u z => (1 + z 3 / radius z) • L u z) := by
  obtain ⟨hφ, a, b, ha, hb, hb', heq, hbij⟩ := h
  have hd : ∀ p ∈ knotBlowUp φ, knotBlowDown p ∈ domain φ := fun p hp => hp.2.2.2
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => 1 + p.2.2 2 := by fun_prop
  refine ⟨hφ, fun μ p => (1 + p.2.2 2) • a μ (knotBlowDown p),
    fun p => (1 + p.2.2 2) • b (knotBlowDown p),
    fun μ => hw.contDiffOn.smul ((ha μ).comp contDiff_knotBlowDown.contDiffOn hd),
    hw.continuous.continuousOn.smul (hb.continuousOn.comp continuous_knotBlowDown.continuousOn hd),
    hw.contDiffOn.smul (hb'.comp contDiff_knotBlowDown.contDiffOn fun p hp => ⟨hd p hp.1, hp.2⟩),
    fun u p hp hy hu => ?_, fun p hp ξ hξ => ?_⟩
  · have hR : p.2.1 ≠ 0 := by
      rintro h0
      simp [knotBlowDown_three, h0] at hy
    simp only [radius_knotBlowDown hp.1 hp.2.1, knotBlowDown_three, mul_div_cancel_left₀ _ hR,
      heq u _ (hd p hp) hy hu, smul_add, Finset.smul_sum, smul_apply]
  · have hne : (1 : ℝ) + p.2.2 2 ≠ 0 := by linarith [hp.2.2.1]
    have hfun : (fun v => ∑ μ, ξ μ • ((1 + p.2.2 2) • a μ (knotBlowDown p)) v) =
        (fun w : F => (1 + p.2.2 2) • w) ∘ fun v => ∑ μ, ξ μ • a μ (knotBlowDown p) v := by
      funext v
      simp [Finset.smul_sum, smul_comm (ξ _)]
    rw [hfun]
    refine Function.Bijective.comp ⟨smul_right_injective F hne, fun w => ?_⟩ (hbij _ (hd p hp) ξ hξ)
    exact ⟨(1 + p.2.2 2)⁻¹ • w, smul_inv_smul₀ hne w⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Two uniformly degenerate operators with the same symbol, weighted with `1 - y/R` and `y/R`,
add up to an iterated-edge operator. -/
theorem isEllipticIteratedEdgeOn_combination {L₁ : (Coord → V) → Coord → F}
    (h : IsEllipticUniformlyDegenerateOn φ L) (h₁ : IsEllipticUniformlyDegenerateOn φ L₁)
    (hsame : ∀ z ∈ domain φ, 0 < z 3 → ∀ u : Coord → V, DifferentiableAt ℝ u z → u z = 0 →
      L₁ u z = L u z) :
    IsEllipticIteratedEdgeOn φ
      (fun u z => (1 - z 3 / radius z) • L u z + (z 3 / radius z) • L₁ u z) := by
  obtain ⟨hm, a, b, ha, hb, hs, heq, hbij⟩ := h
  obtain ⟨-, a₁, b₁, -, hb₁, hs₁, heq₁, -⟩ := h₁
  have e : ∀ z ∈ domain φ, 0 < z 3 → ∀ μ v, a₁ μ z v = a μ z v := fun z hz hy μ v => by
    obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet z (0 : V) (Pi.single μ v)
    have e := hsame z hz hy u hu hu0
    rw [heq₁ u z hz hy hu, heq u z hz hy hu] at e
    simp only [hu0, hu1, map_zero, add_zero] at e
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp),
      Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)] at e
    exact smul_right_injective _ hy.ne' (by simpa using e)
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => 1 - p.2.2 2 := by fun_prop
  have hw₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => p.2.2 2 := by fun_prop
  have hd : ∀ p ∈ knotBlowUp φ, knotBlowDown p ∈ domain φ := fun p hp => hp.2.2.2
  have hd' : ∀ p ∈ knotBlowUp φ ∩ {p | 0 < knotBlowDown p 3},
      knotBlowDown p ∈ domain φ ∩ {z | 0 < z 3} := fun p hp => ⟨hd p hp.1, hp.2⟩
  refine ⟨hm, fun μ p => a μ (knotBlowDown p),
    fun p => (1 - p.2.2 2) • b (knotBlowDown p) + p.2.2 2 • b₁ (knotBlowDown p),
    fun μ => (ha μ).comp contDiff_knotBlowDown.contDiffOn hd,
    (hw.continuous.continuousOn.smul
      (hb.continuousOn.comp continuous_knotBlowDown.continuousOn hd)).add
      (hw₁.continuous.continuousOn.smul
        (hb₁.continuousOn.comp continuous_knotBlowDown.continuousOn hd)),
    (hw.contDiffOn.smul (hs.comp contDiff_knotBlowDown.contDiffOn hd')).add
      (hw₁.contDiffOn.smul (hs₁.comp contDiff_knotBlowDown.contDiffOn hd')),
    fun u p hp hy hu => ?_, fun p hp ξ hξ => hbij _ (hd p hp) ξ hξ⟩
  have hR : p.2.1 ≠ 0 := by
    rintro h0
    simp [knotBlowDown_three, h0] at hy
  simp only [heq u _ (hd p hp) hy hu, heq₁ u _ (hd p hp) hy hu, e _ (hd p hp) hy,
    radius_knotBlowDown hp.1 hp.2.1, add_apply, smul_apply]
  rw [knotBlowDown_three, mul_div_cancel_left₀ _ hR]
  module

end General

section Frame

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Coord → F}
  {p : ℝ × ℝ × (Fin 3 → ℝ)}

/-- The differential of the blow-down map. -/
theorem hasFDerivAt_knotBlowDown (p : ℝ × ℝ × (Fin 3 → ℝ)) :
    ∃ D : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] Coord, HasFDerivAt knotBlowDown D p ∧
      ∀ q, D q = ![q.1, q.2.1 * p.2.2 0 + p.2.1 * q.2.2 0, q.2.1 * p.2.2 1 + p.2.1 * q.2.2 1,
        q.2.1 * p.2.2 2 + p.2.1 * q.2.2 2] := by
  let t : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ := .fst ℝ ℝ (ℝ × (Fin 3 → ℝ))
  let r : (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp (.snd ℝ ℝ (ℝ × (Fin 3 → ℝ)))
  let o : Fin 3 → (ℝ × ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun a =>
    (ContinuousLinearMap.proj a).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp (.snd ℝ ℝ (ℝ × (Fin 3 → ℝ))))
  have h : ∀ a, HasFDerivAt (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1 * q.2.2 a)
      (p.2.1 • o a + p.2.2 a • r) p := fun a => r.hasFDerivAt.mul (o a).hasFDerivAt
  refine ⟨ContinuousLinearMap.pi ![t, p.2.1 • o 0 + p.2.2 0 • r, p.2.1 • o 1 + p.2.2 1 • r,
    p.2.1 • o 2 + p.2.2 2 • r], hasFDerivAt_pi.2 fun μ => ?_, fun q => ?_⟩
  · fin_cases μ
    exacts [t.hasFDerivAt, h 0, h 1, h 2]
  · ext μ
    fin_cases μ <;> simp [t, r, o] <;> ring

/-- The derivative along a vector of coordinates is the sum of the partial derivatives. -/
theorem fderiv_eq_sum (z v : Coord) :
    fderiv ℝ u z v = ∑ μ, v μ • fderiv ℝ u z (Pi.single μ 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp [map_smul]

/-- The field `s R ∂_R` of the blow-up is `∑ ω_a y ∂_a`. -/
theorem fderiv_comp_radial (hu : DifferentiableAt ℝ u (knotBlowDown p)) :
    (p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0) =
      ∑ a : Fin 3, p.2.2 a •
        (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, smul_smul]
  ring_nf

/-- The field `s R ∂₀` is `y ∂₀`. -/
theorem fderiv_comp_axial (hu : DifferentiableAt ℝ u (knotBlowDown p)) :
    (p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (1, 0, 0) =
      knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single 0 1) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, mul_comm p.2.1]

/-- The field `s ∂_ω` in a direction `v` is `∑ v_a y ∂_a`. -/
theorem fderiv_comp_angular (hu : DifferentiableAt ℝ u (knotBlowDown p)) (v : Fin 3 → ℝ) :
    p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p (0, 0, v) =
      ∑ a : Fin 3, v a • (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) := by
  obtain ⟨D, hD, hDq⟩ := hasFDerivAt_knotBlowDown p
  rw [(hu.hasFDerivAt.comp p hD).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_sum, hDq,
    knotBlowDown_three]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, smul_smul]
  ring_nf

/-- So `y ∂_a` is the radial field with coefficient `ω_a` plus the angular one along the tangent
part `e_a - ω_a ω` of the direction `e_a`. -/
theorem fderiv_coord_eq (hu : DifferentiableAt ℝ u (knotBlowDown p)) (hθ : ∑ a, p.2.2 a ^ 2 = 1)
    (a : Fin 3) :
    knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1) =
        p.2.2 a • ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) +
          p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p (0, 0, Pi.single a 1 - p.2.2 a • p.2.2) ∧
      ∑ b, p.2.2 b * (Pi.single a 1 - p.2.2 a • p.2.2 : Fin 3 → ℝ) b = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fderiv_comp_radial hu, fderiv_comp_angular hu, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · simp [smul_smul, ← add_smul]
      ring_nf
    · simp [hb, smul_smul, mul_assoc]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_congr rfl (fun b _ => by ring : ∀ b ∈ Finset.univ,
      p.2.2 b * (p.2.2 a * p.2.2 b) = p.2.2 a * p.2.2 b ^ 2), ← Finset.mul_sum, hθ]
    simp

end Frame

section Fields

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {L : (Coord → V) → Coord → F}

/-- On the blow-up of the chart along its axis the operator is a combination of `s R ∂₀`, `s R ∂_R`,
`s` times the fields of the hemisphere, which are spanned by the tangent parts of the `e_a`, and a
term of order zero, with coefficients smooth up to the faces and with a symbol that is invertible at
the non-zero `(τ, ρ, η)`, `η` tangent to the hemisphere. -/
def IsFieldCombination (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (L : (Coord → V) → Coord → F) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
  ∃ (c₀ c₁ : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F)
    (d : Fin 3 → ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F) (b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F),
    ContDiffOn ℝ ∞ c₀ (knotBlowUp φ) ∧ ContDiffOn ℝ ∞ c₁ (knotBlowUp φ) ∧
    (∀ a, ContDiffOn ℝ ∞ (d a) (knotBlowUp φ)) ∧ ContDiffOn ℝ ∞ b (knotBlowUp φ) ∧
    (∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
      DifferentiableAt ℝ u (knotBlowDown p) →
        L u (knotBlowDown p) =
          c₀ p ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (1, 0, 0)) +
            c₁ p ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) +
            ∑ a, d a p (p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p
              (0, 0, Pi.single a 1 - p.2.2 a • p.2.2)) +
            b p (u (knotBlowDown p))) ∧
    ∀ p ∈ knotBlowUp φ, ∀ (τ ρ : ℝ) (η : Fin 3 → ℝ), ∑ a, η a * p.2.2 a = 0 →
      (τ, ρ, η) ≠ 0 →
        Function.Bijective fun v => τ • c₀ p v + ρ • c₁ p v + ∑ a, η a • d a p v

/-- **In the fields of the blow-up.**  The operators of this kind whose term of order zero is smooth
up to the faces are the combinations of these fields. -/
theorem isEllipticIteratedEdgeOn_iff_fields :
    (IsEllipticIteratedEdgeOn φ L ∧ ∃ b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F,
        ContDiffOn ℝ ∞ b (knotBlowUp φ) ∧ ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
          L (fun _ => v) (knotBlowDown p) = b p v) ↔ IsFieldCombination φ L := by
  have hω : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => p.2.2 a := fun a => by fun_prop
  constructor
  · rintro ⟨⟨hφ, a, b, ha, -, -, heq, hbij⟩, b₀, hb₀, hL⟩
    refine ⟨hφ, a 0, fun p => ∑ c : Fin 3, p.2.2 c • a c.succ p, fun c => a c.succ, b₀, ha 0,
      ContDiffOn.sum fun c _ => (hω c).contDiffOn.smul (ha _), fun c => ha _, hb₀,
      fun u p hp hy hu => ?_, fun p hp τ ρ η hη h0 => ?_⟩
    · have e : b p (u (knotBlowDown p)) = b₀ p (u (knotBlowDown p)) := by
        rw [← hL _ p hp hy, heq _ p hp hy (differentiableAt_const _)]
        simp
      rw [heq u p hp hy hu, e, Fin.sum_univ_succ, fderiv_comp_axial hu]
      simp only [fun c => (fderiv_coord_eq hu hp.2.1 c).1, map_add, map_smul, Fin.sum_univ_three,
        add_apply, smul_apply]
      module
    · convert hbij p hp (Fin.cons τ fun c => ρ * p.2.2 c + η c) (fun h => h0 ?_) using 2 with v
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_apply, smul_apply]
        simp
        module
      · have h1 : ∀ c, ρ * p.2.2 c + η c = 0 := fun c => congrFun h c.succ
        have hρ : ρ = 0 := by
          have h2 := hp.2.1
          rw [Fin.sum_univ_three] at hη h2
          linear_combination p.2.2 0 * h1 0 + p.2.2 1 * h1 1 + p.2.2 2 * h1 2 - hη - ρ * h2
        subst hρ
        exact Prod.ext (congrFun h 0) (Prod.ext rfl (funext fun c => by simpa using h1 c))
  · rintro ⟨hφ, c₀, c₁, d, b, hc₀, hc₁, hd, hb, heq, hbij⟩
    have hfun : ∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
        DifferentiableAt ℝ u (knotBlowDown p) → L u (knotBlowDown p) =
          c₀ p (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single 0 1)) +
            ∑ a : Fin 3, (p.2.2 a • c₁ p + d a p - p.2.2 a • ∑ e, p.2.2 e • d e p)
              (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1)) +
            b p (u (knotBlowDown p)) := fun u p hp hy hu => by
      have h1 : ∀ a : Fin 3, p.2.2 2 • fderiv ℝ (u ∘ knotBlowDown) p
          (0, 0, Pi.single a 1 - p.2.2 a • p.2.2) =
            knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single a.succ 1) -
              p.2.2 a • ((p.2.2 2 * p.2.1) • fderiv ℝ (u ∘ knotBlowDown) p (0, 1, 0)) := fun a =>
        eq_sub_of_add_eq' (fderiv_coord_eq hu hp.2.1 a).1.symm
      rw [heq u p hp hy hu, fderiv_comp_axial hu]
      simp only [h1, fderiv_comp_radial hu, Fin.sum_univ_three, map_add, map_sub, map_smul,
        add_apply, sub_apply, smul_apply]
      module
    refine ⟨⟨hφ, Fin.cons c₀ fun a p =>
        p.2.2 a • c₁ p + d a p - p.2.2 a • ∑ e, p.2.2 e • d e p, b, fun μ => ?_, hb.continuousOn,
      hb.mono inter_subset_left, fun u p hp hy hu => ?_, fun p hp ξ hξ => ?_⟩, b, hb,
      fun v p hp hy => ?_⟩
    · cases μ using Fin.cases with
      | zero => exact hc₀
      | succ a => exact (((hω a).contDiffOn.smul hc₁).add (hd a)).sub ((hω a).contDiffOn.smul
          (ContDiffOn.sum fun e _ => (hω e).contDiffOn.smul (hd e)))
    · rw [hfun u p hp hy hu, Fin.sum_univ_succ]
      rfl
    · set ρ := ∑ a : Fin 3, ξ a.succ * p.2.2 a with hρ
      convert hbij p hp (ξ 0) ρ (fun a => ξ a.succ - ρ * p.2.2 a) ?_ (fun h => hξ ?_) using 2 with v
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp [hρ, Fin.sum_univ_three]
        module
      · have h2 := hp.2.1
        simp only [Fin.sum_univ_three] at hρ h2 ⊢
        linear_combination -ρ * h2 - hρ
      · have h1 := congrArg (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1) h
        have h2 := congrArg (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.2) h
        simp only [Prod.snd_zero, Prod.fst_zero] at h1 h2
        ext μ
        cases μ using Fin.cases with
        | zero => exact congrArg Prod.fst h
        | succ a => simpa [h1] using congrFun h2 a
    · rw [hfun _ p hp hy (differentiableAt_const _)]
      simp

end Fields

section HalfSpace

/-- A point of the blow-up of the standard chart. -/
theorem mem_knotBlowUp_chart {p : ℝ × ℝ × (Fin 3 → ℝ)} (hR : 0 ≤ p.2.1)
    (hθ : ∑ a, p.2.2 a ^ 2 = 1) (hs : 0 ≤ p.2.2 2) : p ∈ knotBlowUp chart :=
  ⟨hR, hθ, hs, mem_domain_chart.2 (mul_nonneg hR hs)⟩

/-- The blow-up lies over the whole chart. -/
theorem exists_mem_knotBlowUp : ∀ z ∈ domain chart, ∃ p ∈ knotBlowUp chart, knotBlowDown p = z := by
  intro z hz
  by_cases h : radius z = 0
  · have h0 := (Real.sqrt_eq_zero (by positivity)).1 h
    have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have h2 : z 2 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have h3 : z 3 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    refine ⟨(z 0, 0, Pi.single 2 1),
      mem_knotBlowUp_chart le_rfl (by simp [Fin.sum_univ_three]) (by simp), ?_⟩
    ext μ
    fin_cases μ <;> simp [knotBlowDown, h1, h2, h3]
  · refine ⟨(z 0, radius z, (radius z)⁻¹ • ![z 1, z 2, z 3]),
      mem_knotBlowUp_chart (Real.sqrt_nonneg _) ?_
        (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (nonneg_of_mem_domain hz)), ?_⟩
    · have h2 : radius z ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := Real.sq_sqrt (by positivity)
      simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Matrix.cons_val]
      rw [← mul_add, ← mul_add, ← h2, inv_mul_cancel₀ (pow_ne_zero 2 h)]
    · ext μ
      fin_cases μ <;> simp [knotBlowDown] <;> field_simp

/-- The operator `(1 + y/R) (y D + k)` is elliptic iterated-edge. -/
theorem isElliptic_angular_dirac :
    IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z =>
        (1 + z 3 / radius z) • (z 3 • dirac u z + quatUnit 3 * u z)) :=
  isEllipticIteratedEdgeOn_angular isElliptic_dirac

/-- The factor `1 + y/R` makes any elliptic uniformly degenerate operator on the half space one
that is not. -/
theorem not_isEllipticUniformlyDegenerateOn_angular {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial V]
    {L : (Coord → V) → Coord → F} (h : IsEllipticUniformlyDegenerateOn chart L) :
    ¬ IsEllipticUniformlyDegenerateOn chart (fun u z => (1 + z 3 / radius z) • L u z) := by
  rintro ⟨-, a', b', ha', -, -, heq', -⟩
  obtain ⟨-, a, b, ha, -, -, heq, hbij⟩ := h
  have key : ∀ (μ : Fin 4) (v : V) (e : Coord), 0 < e 3 →
      a' μ 0 v = (1 + e 3 / radius e) • a μ 0 v := fun μ v e he => by
    have hp : ∀ t : ℝ, 0 < t → 0 < (t • e) 3 := fun t ht => mul_pos ht he
    have hc : Continuous fun t : ℝ => t • e := continuous_id.smul continuous_const
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • e ∈ domain chart := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mem_domain_chart.2 (hp t ht).le
    have h0 : (0 : ℝ) • e ∈ domain chart := mem_domain_chart.2 (by simp)
    have l := tendsto_of_path
      ((ha μ).continuousOn.clm_apply (continuousOn_const (c := v))) hc h0 hev
    have l' := tendsto_of_path
      ((ha' μ).continuousOn.clm_apply (continuousOn_const (c := v))) hc h0 hev
    rw [zero_smul] at l l'
    refine tendsto_nhds_unique l' ((l.const_smul (1 + e 3 / radius e)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet (t • e) (0 : V) (Pi.single μ v)
    have hd := mem_domain_chart.2 (hp t ht).le
    have e1 := heq' u _ hd (hp t ht) hu
    simp only at e1
    rw [heq u _ hd (hp t ht) hu] at e1
    simp only [hu0, hu1, map_zero, add_zero] at e1
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp),
      Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)] at e1
    have hr : radius (t • e) = t * radius e := by
      simp only [radius, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    simp only [Pi.single_eq_same, map_smul, hr, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ ht.ne', smul_comm (1 + e 3 / radius e)] at e1
    exact smul_right_injective F (hp t ht).ne' (by simpa using e1)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hv ((hbij 0 (mem_domain_chart.2 le_rfl) (Pi.single 0 1) (by simp)).injective ?_)
  have h1 := key 0 v ![0, 0, 0, 1] (by simp)
  have h2 := key 0 v ![0, 0, 4, 3] (by simp)
  have r1 : radius ![0, 0, 0, 1] = 1 := by simp [radius]
  have r2 : radius ![0, 0, 4, 3] = 5 := by
    rw [radius, show (![0, 0, 4, 3] : Coord) 1 ^ 2 + (![0, 0, 4, 3] : Coord) 2 ^ 2 +
      (![0, 0, 4, 3] : Coord) 3 ^ 2 = 5 ^ 2 by simp [Matrix.cons_val]; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h1, r1, r2, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
  simpa [Fin.sum_univ_four] using h2.resolve_left (by simp [Matrix.cons_val]; norm_num)

/-- The chart must be smooth: in the coordinates with `(3 x⁰ + |x⁰|) / 2` in the place of `x⁰` the
operator is none, although it has the same form there. -/
theorem not_isElliptic_kinkedChart :
    ¬ IsEllipticIteratedEdgeOn kinkedChart
      (fun (u : Coord → ℍ[ℝ]) z =>
        (1 + z 3 / radius z) • (z 3 • dirac u z + quatUnit 3 * u z)) :=
  fun h => kinkedChart_notMem h.1

/-- It is not uniformly degenerate: its coefficients have no limit at the knot. -/
theorem not_isUniformlyDegenerate_angular_dirac :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z =>
        (1 + z 3 / radius z) • (z 3 • dirac u z + quatUnit 3 * u z)) :=
  not_isEllipticUniformlyDegenerateOn_angular isElliptic_dirac

/-- Multiplying `y D` by a weight that tends to zero somewhere on the blow-up destroys
ellipticity. -/
theorem not_isElliptic_weighted {f : Coord → ℝ} {c : ℝ → ℝ × ℝ × (Fin 3 → ℝ)} (hc : Continuous c)
    (h0 : c 0 ∈ knotBlowUp chart)
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ knotBlowUp chart ∧ 0 < knotBlowDown (c t) 3)
    (hf : Tendsto (fun t => f (knotBlowDown (c t))) (𝓝[>] 0) (𝓝 0)) :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => f z • z 3 • dirac u z) := by
  rintro ⟨-, a, b, ha, -, -, heq, hbij⟩
  have h1 := tendsto_of_path ((ha 0).continuousOn.clm_apply
    (continuousOn_const (c := (1 : ℍ[ℝ])))) hc h0 (hev.mono fun t ht => ht.1)
  have h2 : Tendsto (fun t => a 0 (c t) 1) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun t => f (knotBlowDown (c t)) • (1 : ℍ[ℝ])) (𝓝[>] 0) (𝓝 0) := by
      simpa using hf.smul_const (1 : ℍ[ℝ])
    refine h3.congr' ?_
    filter_upwards [hev] with t ⟨htp, hty⟩
    obtain ⟨u, hu, hu1, e⟩ := exists_jet (F := ℍ[ℝ]) (knotBlowDown (c t)) 0 (1 : ℍ[ℝ])
    replace e := (heq u _ htp hty hu).trans (e (fun ν => a ν (c t)) (b (c t)))
    simp [dirac, hu1, quatUnit_zero, Fin.sum_univ_four, smul_comm (f _)] at e
    exact smul_right_injective _ hty.ne' e
  have h4 : a 0 (c 0) 1 = 0 := tendsto_nhds_unique h1 h2
  exact one_ne_zero ((hbij _ h0 (Pi.single 0 1) (by simp)).injective
    (a₁ := (1 : ℍ[ℝ])) (a₂ := 0) (by simp [h4]))

/-- The direction `(√(1 - t²), 0, t)`, tending to the side `s = 0` of the hemisphere. -/
def direction (t : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (1 - t ^ 2), 0, t]

/-- It depends continuously on `t`. -/
theorem continuous_direction : Continuous direction := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [direction] <;> fun_prop

/-- For small `t ≥ 0` it is in the hemisphere. -/
theorem direction_mem {t R : ℝ} (x : ℝ) (hR : 0 ≤ R) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (x, R, direction t) ∈ knotBlowUp chart :=
  mem_knotBlowUp_chart hR
    (by simp [direction, Fin.sum_univ_three, Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)])
    (by simpa [direction] using ht)

/-- On the side `s = 0` the points of small height. -/
theorem eventually_direction {r : ℝ → ℝ} (hr : ∀ t, 0 < t → 0 < r t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((0 : ℝ), r t, direction t) ∈ knotBlowUp chart ∧
      0 < knotBlowDown ((0 : ℝ), r t, direction t) 3 := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact ⟨direction_mem 0 (hr t ht.1).le ht.1.le ht.2,
    mul_pos (hr t ht.1) (by simpa [direction] using ht.1)⟩

/-- The points over the knot approached along the normal. -/
theorem eventually_normal :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((0 : ℝ), t, (Pi.single 2 1 : Fin 3 → ℝ)) ∈ knotBlowUp chart ∧
      0 < knotBlowDown ((0 : ℝ), t, (Pi.single 2 1 : Fin 3 → ℝ)) 3 := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨mem_knotBlowUp_chart ht.le (by simp [Fin.sum_univ_three]) (by simp),
    by simp [knotBlowDown_three, ht]⟩

/-- With the weight `R` the symbol vanishes on the front face over the knot. -/
theorem not_isElliptic_frontFace :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => radius z • z 3 • dirac u z) := by
  refine not_isElliptic_weighted (c := fun t => (0, t, Pi.single 2 1)) (by fun_prop)
    (mem_knotBlowUp_chart le_rfl (by simp [Fin.sum_univ_three]) (by simp)) eventually_normal ?_
  refine ((continuous_radius.comp (continuous_knotBlowDown.comp
    (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t, (Pi.single 2 1 : Fin 3 → ℝ))))).tendsto'
      0 0 ?_).mono_left nhdsWithin_le_nhds
  exact radius_knotBlowDown le_rfl (by simp [Fin.sum_univ_three])

/-- With the weight `y/R` it vanishes on the side face. -/
theorem not_isElliptic_sideFace :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => (z 3 / radius z) • z 3 • dirac u z) := by
  refine not_isElliptic_weighted (c := fun t => (0, 1, direction t))
    (continuous_const.prodMk (continuous_const.prodMk continuous_direction))
    (direction_mem 0 zero_le_one le_rfl zero_le_one) (eventually_direction fun _ _ => one_pos) ?_
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_direction (r := fun _ => 1) fun _ _ => one_pos] with t ht
  rw [radius_knotBlowDown ht.1.1 ht.1.2.1]
  simp [knotBlowDown_three, direction]

/-- With the weight `R + y/R` it vanishes at the corner alone. -/
theorem not_isElliptic_corner :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => (radius z + z 3 / radius z) • z 3 • dirac u z) := by
  refine not_isElliptic_weighted (c := fun t => (0, t, direction t))
    (continuous_const.prodMk (continuous_id.prodMk continuous_direction))
    (direction_mem 0 le_rfl le_rfl zero_le_one) (eventually_direction fun _ h => h) ?_
  have h : Tendsto (fun t : ℝ => t + t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
  refine h.congr' ?_
  filter_upwards [eventually_direction (r := fun t => t) fun _ h => h, self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  rw [radius_knotBlowDown ht.1.1 ht.1.2.1]
  simp [knotBlowDown_three, direction, ht0.ne']

/-- The edge operator `R D`, whose fields do not vanish on the side face, is none. -/
theorem not_isElliptic_edge :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => radius z • dirac u z) := by
  rintro ⟨-, a, b, ha, -, -, heq, -⟩
  have hev := eventually_direction (r := fun _ => (1 : ℝ)) fun _ _ => one_pos
  refine false_of_smul_eq_one (tendsto_of_path ((ha 0).continuousOn.clm_apply
    (continuousOn_const (c := (1 : ℍ[ℝ]))))
    (continuous_const.prodMk (continuous_const.prodMk continuous_direction))
    (direction_mem 0 zero_le_one le_rfl zero_le_one) (hev.mono fun t ht => ht.1)) ?_
  filter_upwards [hev] with t ⟨htp, hty⟩
  obtain ⟨u, hu, hu1, e⟩ := exists_jet (F := ℍ[ℝ]) (knotBlowDown (0, 1, direction t)) 0 (1 : ℍ[ℝ])
  replace e := (heq u _ htp hty hu).trans
    (e (fun ν => a ν (0, 1, direction t)) (b (0, 1, direction t)))
  simp only [radius_knotBlowDown htp.1 htp.2.1] at e
  simp [dirac, hu1, quatUnit_zero, Fin.sum_univ_four, knotBlowDown_three] at e
  simpa [direction] using e.symm

/-- When `f y D` is elliptic iterated-edge, `f` is smooth along the smooth paths of the blow-up, up
to its faces. -/
theorem exists_differentiableWithinAt {f : Coord → ℝ} {c : ℝ → ℝ × ℝ × (Fin 3 → ℝ)} {S : Set ℝ}
    (h : IsEllipticIteratedEdgeOn chart (fun (u : Coord → ℍ[ℝ]) z => f z • z 3 • dirac u z))
    (hc : DifferentiableWithinAt ℝ c S 0) (h0 : (0 : ℝ) ∈ S)
    (hS : ∀ t ∈ S, c t ∈ knotBlowUp chart) : ∃ g : ℝ → ℝ, DifferentiableWithinAt ℝ g S 0 ∧
      ∀ t ∈ S, 0 < knotBlowDown (c t) 3 → f (knotBlowDown (c t)) = g t := by
  obtain ⟨-, a, b, ha, -, -, heq, -⟩ := h
  refine ⟨fun t => rePart (a 0 (c t) 1), rePart.differentiableAt.comp_differentiableWithinAt _
    (((((ha 0).differentiableOn (by simp)) _ (hS 0 h0)).comp 0 hc hS).clm_apply
      (differentiableWithinAt_const _)), fun t ht hy => ?_⟩
  obtain ⟨u, hu, hu1, e⟩ := exists_jet (F := ℍ[ℝ]) (knotBlowDown (c t)) 0 (1 : ℍ[ℝ])
  replace e := (heq u _ (hS t ht) hy hu).trans (e (fun ν => a ν (c t)) (b (c t)))
  simp [dirac, hu1, quatUnit_zero, Fin.sum_univ_four, smul_comm (f _)] at e
  simp [← smul_right_injective _ hy.ne' e, rePart_apply]

/-- The leading coefficients are smooth in the interior: a factor `1 + |x⁰|` is not allowed. -/
theorem not_isElliptic_abs_leading :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => (1 + |z 0|) • z 3 • dirac u z) := fun h => by
  obtain ⟨g, hg, he⟩ := exists_differentiableWithinAt (f := fun z => 1 + |z 0|)
    (c := fun t => (t, 1, Pi.single 2 1)) (S := univ) h (by fun_prop) (mem_univ _) fun t _ =>
      mem_knotBlowUp_chart zero_le_one (by simp [Fin.sum_univ_three]) (by simp)
  refine not_differentiableAt_abs_zero (((differentiableWithinAt_univ.1 hg).sub_const
    1).congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp [← he t (mem_univ _) (by simp [knotBlowDown_three]), knotBlowDown]

/-- They are smooth up to the side face: a factor `1 + √(y/R)` is not allowed. -/
theorem not_isElliptic_sqrt_leading :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => (1 + √(z 3 / radius z)) • z 3 • dirac u z) := fun h => by
  have hc : DifferentiableAt ℝ direction 0 := differentiableAt_pi.2 fun i => by
    fin_cases i <;> simp [direction]
    exact DifferentiableAt.sqrt (by fun_prop) (by simp)
  obtain ⟨g, hg, he⟩ := exists_differentiableWithinAt (f := fun z => 1 + √(z 3 / radius z))
    (c := fun t => (0, 1, direction t)) (S := Icc 0 1) h
    ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
      hc)).differentiableWithinAt ⟨le_rfl, zero_le_one⟩ fun t ht =>
        direction_mem 0 zero_le_one ht.1 ht.2
  refine not_differentiableWithinAt_sqrt (fun t ht => ?_) hg
  have hm := direction_mem 0 zero_le_one ht.1.le ht.2
  have e := he t (Ioc_subset_Icc_self ht) (by simpa [knotBlowDown_three, direction] using ht.1)
  simp only [radius_knotBlowDown hm.1 hm.2.1, div_one, knotBlowDown_three, one_mul] at e
  exact e.symm

/-- A term `(y/R²) u`, which `L` may have and `y L` must not, is not allowed. -/
theorem not_isElliptic_singular_term :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + (z 3 / radius z ^ 2) • u z) := by
  rintro ⟨-, a, b, -, hb, -, heq, -⟩
  refine false_of_smul_eq_one (tendsto_of_path (hb.clm_apply
    (continuousOn_const (c := (1 : ℍ[ℝ]))))
    (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t, (Pi.single 2 1 : Fin 3 → ℝ)))
    (mem_knotBlowUp_chart le_rfl (by simp [Fin.sum_univ_three]) (by simp))
    (eventually_normal.mono fun t ht => ht.1)) ?_
  filter_upwards [eventually_normal, self_mem_nhdsWithin] with t ⟨htp, hty⟩ (ht : 0 < t)
  have e := heq (fun _ => (1 : ℍ[ℝ])) _ htp hty (differentiableAt_const _)
  simp [dirac, radius_knotBlowDown htp.1 htp.2.1, knotBlowDown_three] at e
  rw [← e, smul_smul, show t * (t / t ^ 2) = 1 by field_simp, one_smul]

/-- The zero order coefficient is smooth in the interior: a term `|x⁰| u` is not allowed. -/
theorem not_isElliptic_abs_term :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + |z 0| • u z) := by
  rintro ⟨-, a, b, -, -, hb, heq, -⟩
  set c : ℝ → ℝ × ℝ × (Fin 3 → ℝ) := fun t => (t, 1, Pi.single 2 1) with hc
  have hy : ∀ t, 0 < knotBlowDown (c t) 3 := fun t => by simp [hc, knotBlowDown_three]
  have hm : ∀ t, c t ∈ knotBlowUp chart := fun t =>
    mem_knotBlowUp_chart zero_le_one (by simp [hc, Fin.sum_univ_three]) (by simp [hc])
  have hd : DifferentiableWithinAt ℝ (fun t => b (c t) 1) univ 0 :=
    (((hb.differentiableOn (by simp)) _ ⟨hm 0, hy 0⟩).comp 0 (by fun_prop)
      fun t _ => ⟨hm t, hy t⟩).clm_apply (differentiableWithinAt_const (1 : ℍ[ℝ]))
  refine not_differentiableAt_abs_zero ((rePart.differentiableAt.comp _
    (differentiableWithinAt_univ.1 hd)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  have e : b (c t) 1 = |t| • (1 : ℍ[ℝ]) := by
    simpa [dirac, hc, knotBlowDown] using
      (heq (fun _ => (1 : ℍ[ℝ])) _ (hm t) (hy t) (differentiableAt_const _)).symm
  simp [e, rePart_apply]

/-- At the faces it need only be continuous: a term `√(y/R) u` is allowed. -/
theorem isElliptic_sqrt_term :
    IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + √(z 3 / radius z) • u z) := by
  refine ⟨chart_mem_maximalAtlas, fun μ _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit μ),
    fun p => √(p.2.2 2) • ContinuousLinearMap.id ℝ ℍ[ℝ], fun _ => contDiffOn_const,
    (by fun_prop : Continuous fun p : ℝ × ℝ × (Fin 3 → ℝ) => √(p.2.2 2)).continuousOn.smul
      continuousOn_const, fun p hp => ?_, fun u p hp hy _ => ?_, fun z _ ξ hξ => ?_⟩
  · have h2 : p.2.2 2 ≠ 0 := fun h => by simpa [knotBlowDown_three, h] using hp.2
    exact (ContDiffAt.sqrt (f := fun p : ℝ × ℝ × (Fin 3 → ℝ) => p.2.2 2) (by fun_prop)
      h2).contDiffWithinAt.smul contDiffWithinAt_const
  · have hR : p.2.1 ≠ 0 := fun h => by simp [knotBlowDown_three, h] at hy
    simp [dirac, Finset.smul_sum, radius_knotBlowDown hp.1 hp.2.1, knotBlowDown_three, hR]
  · simpa using bijective_symbol hξ

/-- The operator `y ∂_y` alone is not elliptic. -/
theorem not_isElliptic_normal_only :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • fderiv ℝ u z (Pi.single 3 1)) := by
  rintro ⟨-, a, b, -, -, -, heq, hbij⟩
  have hp : ((0 : ℝ), (1 : ℝ), (Pi.single 2 1 : Fin 3 → ℝ)) ∈ knotBlowUp chart :=
    mem_knotBlowUp_chart zero_le_one (by simp [Fin.sum_univ_three]) (by simp)
  obtain ⟨u, hu, hu1, e⟩ :=
    exists_jet (F := ℍ[ℝ]) (knotBlowDown (0, 1, Pi.single 2 1)) 0 (1 : ℍ[ℝ])
  replace e := (heq u _ hp (by simp [knotBlowDown_three]) hu).trans
    (e (fun ν => a ν (0, 1, Pi.single 2 1)) (b (0, 1, Pi.single 2 1)))
  simp [knotBlowDown_three, hu1] at e
  exact one_ne_zero ((hbij _ hp (Pi.single 0 1) (by simp)).injective
    (a₁ := (1 : ℍ[ℝ])) (a₂ := 0) (by simp [← e]))

/-- Followed by an inclusion that is not onto the operator is not elliptic. -/
theorem not_isElliptic_overdetermined :
    ¬ IsEllipticIteratedEdgeOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • (dirac u z, (0 : ℝ))) := by
  rintro ⟨-, a, b, -, -, -, heq, hbij⟩
  have hp : ((0 : ℝ), (1 : ℝ), (Pi.single 2 1 : Fin 3 → ℝ)) ∈ knotBlowUp chart :=
    mem_knotBlowUp_chart zero_le_one (by simp [Fin.sum_univ_three]) (by simp)
  obtain ⟨v, hv⟩ := (hbij _ hp (Pi.single 0 1) (by simp)).surjective ((0, 1) : ℍ[ℝ] × ℝ)
  obtain ⟨u, hu, hu1, e⟩ :=
    exists_jet (F := ℍ[ℝ] × ℝ) (knotBlowDown (0, 1, Pi.single 2 1)) 0 v
  replace e := (heq u _ hp (by simp [knotBlowDown_three]) hu).trans
    (e (fun ν => a ν (0, 1, Pi.single 2 1)) (b (0, 1, Pi.single 2 1)))
  simp [knotBlowDown_three, dirac, hu1, Fin.sum_univ_four] at hv e
  rw [hv] at e
  simpa using congrArg Prod.snd e

end HalfSpace

/-- The values of a two-form on combinations of vectors. -/
theorem twoForm_sum {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup 𝔸]
    [NormedSpace ℝ 𝔸] (τ : E [⋀^Fin 2]→L[ℝ] 𝔸) (c d : Fin 4 → ℝ) (f : Fin 4 → E) :
    τ ![∑ κ, c κ • f κ, ∑ l, d l • f l] = ∑ κ, ∑ l, (c κ * d l) • τ ![f κ, f l] := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] 𝔸 := LinearMap.mk₂ ℝ (fun a b => τ ![a, b])
    (fun a a' b => τ.vecCons_add ![b] a a') (fun r a b => τ.vecCons_smul ![b] r a)
    (fun a b b' => (τ.toAlternatingMap.curryLeft a).map_vecCons_add ![] b b')
    fun r a b => (τ.toAlternatingMap.curryLeft a).map_vecCons_smul ![] r b
  change B _ _ = ∑ κ, ∑ l, (c κ * d l) • B _ _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, mul_comm]

section Bundle

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
    (Coord → fieldValues G) → Coord → Target 𝔸} {K : Set W} {k : ℕ∞ω}

/-- An operator that is elliptic in the calculus of the empty link is so in that of every link. -/
theorem isEllipticIteratedEdge_of_empty (h : IsEllipticIteratedEdge P o ∅ L₀ k)
    (hclosed : IsClosed K) (hK : ∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧
      (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧ IsStraightAlong φ K) :
    IsEllipticIteratedEdge P o K L₀ k := by
  refine ⟨hclosed, hK, h.2.2.1, fun φ hφ i hi => ?_⟩
  obtain ⟨L, hL, hLe⟩ := (h.2.2.2 φ hφ i hi).1 (disjoint_empty _)
  exact ⟨fun _ => ⟨L, hL, hLe⟩, fun _ _ => ⟨L, isEllipticIteratedEdgeOn_of_uniformlyDegenerate hL,
    exists_zeroOrder_of_uniformlyDegenerate hL, hLe⟩⟩

/-- The smoother the term of order zero is asked to be, the stronger is the notion. -/
theorem isEllipticIteratedEdge_of_le {l : ℕ∞ω} (hkl : k ≤ l)
    (h : IsEllipticIteratedEdge P o K L₀ l) : IsEllipticIteratedEdge P o K L₀ k := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun φ hφ i hi => ⟨fun hd => ?_, fun hd hs => ?_⟩⟩
  · obtain ⟨L, ⟨hm, a, b, ha, hb, hL⟩, hLe⟩ := (h.2.2.2 φ hφ i hi).1 hd
    exact ⟨L, ⟨hm, a, b, ha, hb.of_le hkl, hL⟩, hLe⟩
  · obtain ⟨L, hL, ⟨b, hb, hLb⟩, hLe⟩ := (h.2.2.2 φ hφ i hi).2 hd hs
    exact ⟨L, hL, ⟨b, hb.of_le hkl, hLb⟩, hLe⟩

/-- The calculus is only that of a link in the boundary. -/
theorem subset_boundary (h : IsEllipticIteratedEdge P o K L₀ k) : K ⊆ (𝓡∂ 4).boundary W := by
  intro x hx
  obtain ⟨φ, hφ, hxφ, -, hs⟩ := h.2.1 x hx
  rw [← ModelWithCorners.compl_interior]
  intro hint
  have h3 := ((hs x hxφ).1 hx).2.2
  have := (param_mem_interior_iff hφ.1 (coords_mem_domain hxφ)).1 (by rwa [param_coords hxφ])
  exact this.ne' h3

variable {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι}
  {η : (interiorBundle P).adjointForms 1 × (interiorBundle P).adjointForms 1}
  {u v : Coord → fieldValues G} {z : Coord}

/-- **In two charts** the expressions of the operator on a pair of sections, each divided by the
normal coordinate of its chart, are those of one two-form and two scalars. -/
theorem smul_eq_pullTarget (h : IsEllipticIteratedEdge P o K L₀ k) (hφ : IsOrientedChart o φ)
    (hψ : IsOrientedChart o ψ) (hi : φ.source ⊆ P.baseSet i) (hi' : ψ.source ⊆ P.baseSet i)
    (hu : ∀ z, (u z).1 = (component φ (η.1.1 i) z, component φ (η.2.1 i) z))
    (hv : ∀ z, (v z).1 = (component ψ (η.1.1 i) z, component ψ (η.2.1 i) z))
    (hz : z ∈ domain φ) (hz3 : 0 < z 3) (hzψ : param φ z ∈ ψ.source) :
    coords ψ (param φ z) 3 • L₀ φ i u z = z 3 • pullTarget (jacobianOf (coords ψ ∘ param φ) z)
      (L₀ ψ i v (coords ψ (param φ z))) := by
  obtain ⟨D, hD⟩ := h.2.2.1
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ.1 hz).2 hz3
  have hm' : param ψ (coords ψ (param φ z)) ∈ interiorOpens W := by rwa [param_coords hzψ]
  have hx : ∀ {n} (τ : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin n]→L[ℝ] 𝔸)
      (e : Fin n → EuclideanSpace ℝ (Fin 4)), τ ⟨_, hm'⟩ e = τ ⟨_, hm⟩ e := fun τ e => by
    have : ∀ {x y : interiorOpens W}, (x : W) = y → τ x e = τ y e := fun h => by
      obtain rfl := Subtype.ext h
      rfl
    exact this (param_coords hzψ)
  have hf := frame_eq_sum hφ.1 hψ.1 hz hzψ
  rw [hD φ hφ i hi η u hu z hz hm, hD ψ hψ i hi' η v hv _ (coords_mem_domain hzψ) hm',
    ← chartJacobian_eq_jacobianOf hφ.1 hz hz3 hzψ]
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · let τ : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] 𝔸 := (D η).1.1 i ⟨_, hm⟩
    let τ' : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] 𝔸 := (D η).1.1 i ⟨_, hm'⟩
    let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := frame ψ (coords ψ (param φ z))
    have hτ : τ' = τ := ContinuousAlternatingMap.ext fun e => hx _ e
    have e : τ ![frame φ z μ, frame φ z ν] = ∑ κ, ∑ l,
        (chartJacobian φ ψ z μ κ * chartJacobian φ ψ z ν l) • τ ![f κ, f l] :=
      (congrArg₂ (fun a b => τ ![a, b]) (hf μ) (hf ν)).trans (twoForm_sum τ _ _ _)
    change coords ψ (param φ z) 3 • z 3 • τ ![frame φ z μ, frame φ z ν] = z 3 • ∑ κ, ∑ l,
      (chartJacobian φ ψ z μ κ * chartJacobian φ ψ z ν l) • coords ψ (param φ z) 3 • τ' ![f κ, f l]
    rw [e, hτ]
    simp only [Finset.smul_sum, smul_comm (coords ψ (param φ z) 3)]
  all_goals
    exact (smul_comm _ _ _).trans
      (congrArg (fun w => z 3 • coords ψ (param φ z) 3 • w) (hx _ _).symm)

/-- **In two trivialisations** they are related by the change of trivialisation. -/
theorem eq_conjTarget (h : IsEllipticIteratedEdge P o K L₀ k) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (hj : φ.source ⊆ P.baseSet j)
    (hu : ∀ z, (u z).1 = (component φ (η.1.1 i) z, component φ (η.2.1 i) z))
    (hv : ∀ z, (v z).1 = (component φ (η.1.1 j) z, component φ (η.2.1 j) z))
    (hz : z ∈ domain φ) (hz3 : 0 < z 3) :
    L₀ φ i u z = conjTarget (LinearMap.mulLeftRight ℝ
      (P.transition i j (param φ z), P.transition j i (param φ z))) (L₀ φ j v z) := by
  obtain ⟨D, hD⟩ := h.2.2.1
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ.1 hz).2 hz3
  have hc : ∀ {n} (τ : (interiorBundle P).adjointForms n) e, τ.1 i ⟨param φ z, hm⟩ e =
      P.transition i j (param φ z) * τ.1 j ⟨param φ z, hm⟩ e * P.transition j i (param φ z) :=
    fun τ => τ.2.2.2.2 j i ⟨_, hm⟩ ⟨hj (param_mem_source hz), hi (param_mem_source hz)⟩
  rw [hD φ hφ i hi η u hu z hz hm, hD φ hφ j hj η v hv z hz hm]
  simp only [conjTarget, hc, LinearMap.mulLeftRight_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  rfl

variable [FiniteDimensional ℝ 𝔸] {F : Fields P}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}

/-- For the linearisation at some fields, an operator between sections, it is enough to look at the
charts that miss the link and at those that straighten it. -/
theorem isEllipticIteratedEdge_iff :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) k ↔ IsClosed K ∧
      (∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧ (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧
        IsStraightAlong φ K) ∧
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        (Disjoint φ.source K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsEllipticUniformlyDegenerateOn φ L k ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) ∧
        (IsStraightAlong φ K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          (IsEllipticIteratedEdgeOn φ L ∧
            ∃ b : ℝ × ℝ × (Fin 3 → ℝ) → fieldValues G →L[ℝ] equationValues G,
              ContDiffOn ℝ k b (knotBlowUp φ) ∧ ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
                L (fun _ => v) (knotBlowDown p) = b p v) ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    (and_iff_right (exists_sectionOperator_scaled o g F)).trans <| forall₄_congr fun φ _ i _ =>
      and_congr_right fun h => ⟨fun h' hs => ?_, fun h' _ hs => ?_⟩
  · by_cases hd : Disjoint φ.source K
    · obtain ⟨L, hL, hLe⟩ := h hd
      exact ⟨L, ⟨isEllipticIteratedEdgeOn_of_uniformlyDegenerate hL,
        exists_zeroOrder_of_uniformlyDegenerate hL⟩, hLe⟩
    · obtain ⟨L, hL, hb, hLe⟩ := h' hd hs
      exact ⟨L, ⟨hL, hb⟩, hLe⟩
  · obtain ⟨L, ⟨hL, hb⟩, hLe⟩ := h' hs
    exact ⟨L, hL, hb, hLe⟩

/-- By default nothing is asked of the term of order zero that is not already in
`KapustinWitten.IsEllipticIteratedEdgeOn`. -/
theorem isEllipticIteratedEdge_iff_on :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) ↔ IsClosed K ∧
      (∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧ (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧
        IsStraightAlong φ K) ∧
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        (Disjoint φ.source K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsEllipticUniformlyDegenerateOn φ L ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) ∧
        (IsStraightAlong φ K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsEllipticIteratedEdgeOn φ L ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) := by
  refine isEllipticIteratedEdge_iff.trans <| and_congr_right fun _ => and_congr_right fun _ =>
    forall₄_congr fun φ _ i _ => and_congr_right fun _ => imp_congr_right fun _ =>
      exists_congr fun L => and_congr_left fun _ => and_iff_left_of_imp ?_
  rintro ⟨-, a, b, -, hb, -, heq, -⟩
  exact ⟨b, contDiffOn_zero.2 hb, fun v p hp hy => by
    simpa using heq (fun _ => v) p hp hy (differentiableAt_const v)⟩

/-- **The calculus with smooth coefficients** is the case `k = ∞`: along the link the operator is a
combination of the fields of the blow-up, and away from it it is uniformly degenerate, with all
coefficients smooth up to the faces. -/
theorem isEllipticIteratedEdge_smooth_iff :
    IsEllipticIteratedEdge P o K (scaledLinearization g F) ∞ ↔ IsClosed K ∧
      (∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧ (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧
        IsStraightAlong φ K) ∧
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        (Disjoint φ.source K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsEllipticUniformlyDegenerateOn φ L ∞ ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) ∧
        (IsStraightAlong φ K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsFieldCombination φ L ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target 𝔸) = scaledLinearization g F φ i u z) := by
  simp only [isEllipticIteratedEdge_iff, isEllipticIteratedEdgeOn_iff_fields]

/-- For the empty link the notion is that of uniformly degenerate operators, by default that of
`KapustinWitten.IsEllipticUniformlyDegenerate`. -/
theorem isEllipticIteratedEdge_empty :
    IsEllipticIteratedEdge P o ∅ (scaledLinearization g F) ↔
      IsEllipticUniformlyDegenerate P o (scaledLinearization g F) :=
  ⟨fun h φ hφ i hi => (h.2.2.2 φ hφ i hi).1 (disjoint_empty _), fun h =>
    ⟨isClosed_empty, fun _ hx => hx.elim, exists_sectionOperator_scaled o g F, fun φ hφ i hi =>
      ⟨fun _ => h φ hφ i hi, fun hd => absurd (disjoint_empty _) hd⟩⟩⟩

end Bundle

section Cover

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- At fields with the knot condition along a link the charts that are looked at cover: every point
has an oriented chart inside a member of the cover that misses the link or straightens it. -/
theorem exists_chart_of_isKnotPole
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {k : ℕ} {K : Fin k → Set W}
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ} {F : Fields P}
    (hK : IsBoundaryLink K) (hF : IsKnotPole g o t K d H F) (x : W) :
    ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι),
      IsOrientedChart o φ ∧ x ∈ φ.source ∧ φ.source ⊆ P.baseSet i ∧
        (Disjoint φ.source (⋃ j, K j) ∨ IsStraightAlong φ (⋃ j, K j)) := by
  by_cases hx : x ∈ ⋃ j, K j
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨-, ε, -, -, hknot⟩ := hF
    obtain ⟨φ, i, e, A₀, Φ₀, hxφ, hs, hdisj, -, -, -, ⟨ho, -, hi⟩, -⟩ := hknot j x hj
    refine ⟨φ, i, ho, hxφ, hi, .inr fun y hy => ?_⟩
    rw [← hs y hy, mem_iUnion]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨j, h⟩⟩
    by_cases hlj : l = j
    · exact hlj ▸ hl
    · exact absurd hl (Set.disjoint_left.1 (hdisj l hlj) hy)
  · obtain ⟨i, hi⟩ := P.exists_mem x
    have hcl : IsClosed (⋃ j, K j) := isClosed_iUnion_of_finite fun j => (hK.2 j).1
    obtain ⟨φ, hxφ, hsub, ho⟩ := exists_isOrientedChart_subset o
      ((hcl.isOpen_compl.inter (P.isOpen_baseSet i)).mem_nhds ⟨hx, hi⟩)
    exact ⟨φ, i, ho, hxφ, fun y hy => (hsub hy).2,
      .inl (Set.disjoint_left.2 fun y hy => (hsub hy).1)⟩

end Cover

section Link

open LinearisationSanity

/-- The standard chart straightens the axis. -/
theorem isStraightAlong_axisSet : IsStraightAlong chart axisSet := fun _ _ => Iff.rfl

/-- It meets the axis. -/
theorem not_disjoint_axisSet : ¬ Disjoint chart.source axisSet := fun h =>
  Set.disjoint_left.1 h (mem_source_chart (param chart 0)) <| by
    rw [axisSet, mem_ofPred_eq, coords_param (mem_domain_chart.2 (le_refl ((0 : Coord) 3)))]
    simp

/-- Round each of its points the standard chart straightens the axis. -/
theorem exists_chart_axisSet {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸)
    (x : Half) (_ : x ∈ axisSet) : ∃ φ, IsOrientedChart HalfSpace.orientation φ ∧ x ∈ φ.source ∧
      (∃ i : (bundle G).ι, φ.source ⊆ (bundle G).baseSet i) ∧ IsStraightAlong φ axisSet :=
  ⟨chart, isOrientedChart_chart, mem_source_chart x, ⟨PUnit.unit, subset_univ _⟩,
    isStraightAlong_axisSet⟩

/-- The linearisation at the pole, which is the knot solution with the label zero, is elliptic
in the iterated-edge calculus of the axis. -/
theorem isEllipticIteratedEdge_poleFields :
    IsEllipticIteratedEdge (bundle group) HalfSpace.orientation axisSet
      (scaledLinearization metric poleFields) :=
  isEllipticIteratedEdge_of_empty
    (isEllipticIteratedEdge_empty.2 isEllipticUniformlyDegenerate_poleFields)
    isClosed_axisSet (exists_chart_axisSet group)

/-- In the calculus of the whole half space, which is no link, nothing is elliptic. -/
theorem not_isEllipticIteratedEdge_univ :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation univ
      (scaledLinearization metric (powerFields 0 0)) := fun h => by
  have hd : (Pi.single 3 1 : Coord) ∈ domain chart := mem_domain_chart.2 (by simp)
  have hb := subset_boundary h (mem_univ (param chart (Pi.single 3 1)))
  rw [← ModelWithCorners.compl_interior] at hb
  exact hb ((param_mem_interior_iff chart_mem_maximalAtlas hd).2 (by simp))

/-- The half of the axis with `x⁰ > 0`. -/
def halfAxisSet : Set Half :=
  axisSet ∩ {x | 0 < coords chart x 0}

/-- **The link is closed**: in the calculus of the half axis, which charts straighten round each of
its points, nothing is elliptic. -/
theorem not_isEllipticIteratedEdge_halfAxisSet :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation halfAxisSet
      (scaledLinearization metric (powerFields 0 0)) := fun h => by
  have hd : ∀ r : ℝ, (Pi.single 0 r : Coord) ∈ domain chart := fun r => mem_domain_chart.2 (by simp)
  have hc : Tendsto (fun r : ℝ => param chart (Pi.single 0 r)) (𝓝[>] 0)
      (𝓝 (param chart (Pi.single 0 0))) :=
    tendsto_of_path (contMDiffOn_param chart_mem_maximalAtlas).continuousOn
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0).continuous (hd 0) (.of_forall hd)
  have hm : param chart (Pi.single 0 0) ∈ halfAxisSet := h.1.mem_of_tendsto hc <| by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [halfAxisSet, axisSet, coords_param (hd r), hr]
  have h0 : 0 < coords chart (param chart (Pi.single 0 0)) 0 := hm.2
  rw [coords_param (hd 0)] at h0
  simp at h0

/-- The pair `a = 0`, `ϕ = t₂ dx⁰` is not zero. -/
theorem constantPair_ne_zero : constantPair ≠ 0 := fun h => by
  have h1 := congrFun (congrArg (fun v : fieldValues group => v.1.2) h) 0
  have h2 : triple 1 = 0 := by simpa [constantPair] using h1
  exact triple_two_ne_zero (by rw [← triple_relations.1, h2]; simp)

/-- The zero operator is not elliptic along the axis. -/
theorem not_isEllipticIteratedEdge_zero :
    ¬ IsEllipticIteratedEdge (bundle group) HalfSpace.orientation axisSet
      (fun _ _ _ _ => 0) := by
  intro h
  obtain ⟨L, ⟨-, a, b, -, -, -, heq, hbij⟩, -, hL⟩ := (h.2.2.2 chart isOrientedChart_chart
    PUnit.unit (subset_univ _)).2 not_disjoint_axisSet isStraightAlong_axisSet
  have hp : ((0 : ℝ), (1 : ℝ), (Pi.single 2 1 : Fin 3 → ℝ)) ∈ knotBlowUp chart :=
    mem_knotBlowUp_chart zero_le_one (by simp [Fin.sum_univ_three]) (by simp)
  obtain ⟨u, hu, -, e⟩ :=
    exists_jet (F := equationValues group) (knotBlowDown (0, 1, Pi.single 2 1)) 0 constantPair
  replace e := (heq u _ hp (by simp [knotBlowDown_three]) hu).trans
    (e (fun ν => a ν (0, 1, Pi.single 2 1)) (b (0, 1, Pi.single 2 1)))
  have h0 : L u (knotBlowDown (0, 1, Pi.single 2 1)) = 0 :=
    Subtype.ext (hL u _ hp.2.2.2 (by simp [knotBlowDown_three]) hu)
  rw [h0] at e
  simp [knotBlowDown_three] at e
  exact constantPair_ne_zero ((hbij _ hp (Pi.single 0 1) (by simp)).injective
    (by simpa [Fin.sum_univ_four] using e.symm))

/-- A value that is no skew two-form. -/
def illValue : Target ℝ :=
  (fun _ _ => 1, 0, 0)

open Classical in
/-- Along the axis, too, the values are in the bundle: with another value in the charts that meet
it an operator is not elliptic. -/
theorem not_isEllipticIteratedEdge_illValued :
    ¬ IsEllipticIteratedEdge (bundle (⊥ : Submonoid ℝ)) HalfSpace.orientation axisSet
      (fun φ _ _ _ => if Disjoint φ.source axisSet then 0 else illValue) := by
  intro h
  obtain ⟨L, -, -, hL⟩ := (h.2.2.2 chart isOrientedChart_chart PUnit.unit (subset_univ _)).2
    not_disjoint_axisSet isStraightAlong_axisSet
  have e := hL 0 (Pi.single 3 1) (mem_domain_chart.2 (by simp)) (by simp) (differentiableAt_const 0)
  simp only [if_neg not_disjoint_axisSet] at e
  have := ((e ▸ (L 0 _).2 : illValue ∈ equationValues (⊥ : Submonoid ℝ)).1 0 0).1
  norm_num [illValue] at this

/-- Along the normal through the knot the term of order zero at `yᵃ Rᵇ i dx⁰` is a function of the
class asked for. -/
theorem exists_contDiffOn_normal {a b : ℝ} {k : ℕ∞ω}
    (h : IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation axisSet
      (scaledLinearization metric (powerFields a b)) k) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ k f (Icc 0 1) ∧ ∀ t ∈ Ioc (0 : ℝ) 1, f t = t * (t ^ a * t ^ b) := by
  obtain ⟨L, -, ⟨B, hB, hLB⟩, hL⟩ := (h.2.2.2 chart isOrientedChart_chart PUnit.unit
    (subset_univ _)).2 not_disjoint_axisSet isStraightAlong_axisSet
  have hm : ∀ t : ℝ, 0 ≤ t → ((0 : ℝ), t, (Pi.single 2 1 : Fin 3 → ℝ)) ∈ knotBlowUp chart :=
    fun t ht => mem_knotBlowUp_chart ht (by simp [Fin.sum_univ_three]) (by simp)
  refine ⟨fun t => -(1 / 2) * gaugePart (B (0, t, Pi.single 2 1) testPair),
    contDiffOn_const.mul (gaugePart.contDiff.comp_contDiffOn ((hB.comp (by fun_prop)
      fun t ht => hm t ht.1).clm_apply contDiffOn_const)), fun t ht => ?_⟩
  have ht3 : 0 < knotBlowDown (0, t, Pi.single 2 1) 3 := by simp [knotBlowDown_three, ht.1]
  have e := scaledLinearization_powerFields a b ht3
  rw [← hL _ _ (hm t ht.1.le).2.2.2 ht3 (differentiableAt_const _), hLB _ _ (hm t ht.1.le) ht3,
    radius_knotBlowDown ht.1.le (by simp [Fin.sum_univ_three]), knotBlowDown_three] at e
  refine (congrArg (-(1 / 2) * ·) e).trans ?_
  simp only [Pi.single_eq_same, mul_one]
  ring

/-- **Too singular fields**: at `yᵃ Rᵇ i dx⁰` with `a + b = -2` the linearisation is elliptic in the
calculus neither of the axis nor of the empty link. -/
theorem not_isEllipticIteratedEdge_powerFields {a b : ℝ} (hab : a + b = -2) :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation axisSet
        (scaledLinearization metric (powerFields a b)) ∧
      ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation ∅
        (scaledLinearization metric (powerFields a b)) := by
  refine ⟨?_, mt (isEllipticIteratedEdge_of_empty · isClosed_axisSet (exists_chart_axisSet _)) ?_⟩
  all_goals
    intro h
    obtain ⟨f, hf, he⟩ := exists_contDiffOn_normal h
    refine false_of_smul_eq_one (tendsto_of_path hf.continuousOn continuous_id ⟨le_rfl, zero_le_one⟩
      ?_) ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using Ioc_subset_Icc_self ht
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [id, he t ht, ← Real.rpow_add ht.1, hab, Real.rpow_neg ht.1.le, Real.rpow_two, smul_eq_mul]
      field_simp [ht.1.ne']

/-- **Terms that are not `C¹`**: at `yᵃ Rᵇ i dx⁰` with `a + b = -1/2` the term of order zero has no
derivative at the faces. -/
theorem not_isEllipticIteratedEdge_powerFields_one {a b : ℝ} (hab : a + b = -1 / 2) :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation axisSet
        (scaledLinearization metric (powerFields a b)) 1 ∧
      ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation ∅
        (scaledLinearization metric (powerFields a b)) 1 := by
  refine ⟨?_, mt (isEllipticIteratedEdge_of_empty · isClosed_axisSet (exists_chart_axisSet _)) ?_⟩
  all_goals
    intro h
    obtain ⟨f, hf, he⟩ := exists_contDiffOn_normal h
    refine not_differentiableWithinAt_sqrt (fun t ht => ?_)
      (((hf.differentiableOn one_ne_zero) 0 ⟨le_rfl, zero_le_one⟩).const_add 1)
    rw [he t ht, ← Real.rpow_add ht.1, hab, Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1]
    norm_num

/-- **Functions of the direction are smooth**: at `R⁻¹ i dx⁰`, singular like the knot solutions, the
linearisation is elliptic in the calculus of the axis with smooth coefficients, as `y/R` is the
coordinate `s` of the blow-up. -/
theorem isEllipticIteratedEdge_powerFields :
    IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation axisSet
      (scaledLinearization metric (powerFields 0 (-1))) ∞ := by
  refine isEllipticIteratedEdge_of_cover le_rfl (fun _ _ _ _ => mem_span_top _) isClosed_axisSet
    (subset_boundary isEllipticIteratedEdge_poleFields) fun x _ => ⟨chart, isOrientedChart_chart,
      mem_source_chart x, isStraightAlong_axisSet, PUnit.unit, subset_univ _, 0,
      fun p => p.2.2 2 • Pi.single 0 unitI, contDiffOn_const,
      ContDiff.contDiffOn (by fun_prop), fun p hp hy => ⟨?_, ?_⟩⟩
  · simp [powerFields, connectionIn_fields]
  · have hR : p.2.1 ≠ 0 := fun h => by simp [knotBlowDown_three, h] at hy
    rw [powerFields, higgsIn_fields hy, smul_smul, radius_knotBlowDown hp.1 hp.2.1,
      knotBlowDown_three, Real.rpow_zero, Real.rpow_neg_one, one_mul, mul_comm p.2.1,
      mul_inv_cancel_right₀ hR]

/-- It is not uniformly degenerate: `y/R` has no limit at the knot. -/
theorem not_isEllipticIteratedEdge_empty_powerFields :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation ∅
      (scaledLinearization metric (powerFields 0 (-1))) := by
  intro h
  obtain ⟨L, ⟨-, a, b, -, hb, -, heq, -⟩, hL⟩ :=
    (h.2.2.2 chart isOrientedChart_chart PUnit.unit (subset_univ _)).1 (disjoint_empty _)
  have key : ∀ e : Coord, 0 < e 3 → gaugePart (b 0 testPair) = -2 * (e 3 / radius e) :=
      fun e he => by
    have hd : ∀ t : ℝ, 0 ≤ t → t • e ∈ domain chart := fun t ht =>
      mem_domain_chart.2 (mul_nonneg ht he.le)
    have l := tendsto_of_path (gaugePart.continuous.comp_continuousOn (hb.continuousOn.clm_apply
      (continuousOn_const (c := testPair)))) (by fun_prop : Continuous fun t : ℝ => t • e)
      (hd 0 le_rfl) (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using hd t ht.le)
    rw [zero_smul] at l
    refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hy : 0 < (t • e) 3 := mul_pos ht he
    have hr : radius (t • e) = t * radius e := by
      simp only [radius, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have e1 := heq (fun _ => testPair) _ (hd t ht.le) hy (differentiableAt_const _)
    have e2 := scaledLinearization_powerFields 0 (-1) hy
    rw [← hL _ _ (hd t ht.le) hy (differentiableAt_const _), e1] at e2
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add, Real.rpow_zero, one_mul, Real.rpow_neg_one, hr,
      Pi.smul_apply, smul_eq_mul] at e2
    refine Eq.trans ?_ e2.symm
    field_simp
  have r1 : radius ![0, 0, 0, 1] = 1 := by simp [radius]
  have r2 : radius ![0, 0, 4, 3] = 5 := by
    rw [radius, show (![0, 0, 4, 3] : Coord) 1 ^ 2 + (![0, 0, 4, 3] : Coord) 2 ^ 2 +
      (![0, 0, 4, 3] : Coord) 3 ^ 2 = 5 ^ 2 by simp [Matrix.cons_val]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 := (key ![0, 0, 0, 1] (by simp)).symm.trans (key ![0, 0, 4, 3] (by simp))
  rw [r1, r2] at h2
  have h3 : (3 : ℝ) / 5 = 1 := by simpa using h2
  norm_num at h3

/-- At `yⁿ i dx⁰` the linearisation is elliptic in the calculus of the empty link, with smooth
coefficients. -/
theorem isEllipticIteratedEdge_powerFields_nat (n : ℕ) :
    IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation ∅
      (scaledLinearization metric (powerFields n 0)) ∞ :=
  isEllipticIteratedEdge_of_extension le_rfl (fun _ _ _ _ => mem_span_top _) isClosed_empty
    (fun _ hx => hx.elim) (fun φ hφ i _ _ => hasExtension_powerFields_nat n hφ.1 i)
    fun φ hφ i _ _ => by
      obtain ⟨A, Φ, hA, hΦ, h⟩ := hasExtension_powerFields_nat n hφ.1 i
      exact ⟨A ∘ knotBlowDown, Φ ∘ knotBlowDown,
        hA.comp contDiff_knotBlowDown.contDiffOn fun p hp => hp.2.2.2,
        hΦ.comp contDiff_knotBlowDown.contDiffOn fun p hp => hp.2.2.2,
        fun p hp hy => h _ hp.2.2.2 hy⟩

open Classical in
/-- **The expressions must belong to one operator**: those of the linearisation at `i dx⁰` in the
charts on the whole half space, with those of the linearisation at `y i dx⁰` in all others, do not,
although in each chart they are elliptic. -/
theorem not_isEllipticIteratedEdge_incompatible :
    ¬ IsEllipticIteratedEdge (bundle (⊤ : Submonoid ℍ[ℝ])) HalfSpace.orientation ∅
      (fun φ => scaledLinearization metric
        (powerFields (if φ.source = univ then 0 else 1 : ℕ) 0) φ) := by
  intro h
  set z₀ : Coord := Pi.single 3 2 with hz₀
  have hd : z₀ ∈ domain chart := mem_domain_chart.2 (by simp [hz₀])
  have hm : ∀ z ∈ domain chart, param chart z ∈ interiorOpens Half ↔ 0 < z 3 := fun z hz =>
    param_mem_interior_iff chart_mem_maximalAtlas hz
  obtain ⟨ψ, hxψ, hψs, hψ⟩ := exists_isOrientedChart_subset HalfSpace.orientation
    ((interiorOpens Half).isOpen.mem_nhds ((hm z₀ hd).2 (by simp [hz₀])))
  have hψu : ψ.source ≠ univ := fun hu => ((hm 0 (mem_domain_chart.2 le_rfl)).1
    (hψs (hu ▸ mem_univ (param chart 0)))).ne' rfl
  have hcu : chart.source = univ := eq_univ_of_forall mem_source_chart
  let F := fields (G := (⊤ : Submonoid ℍ[ℝ])) (fun _ => Pi.single 0 unitJ) contDiffOn_const
    fun _ _ => mem_span_top _
  let η : (interiorBundle (bundle (⊤ : Submonoid ℍ[ℝ]))).adjointForms 1 ×
      (interiorBundle (bundle (⊤ : Submonoid ℍ[ℝ]))).adjointForms 1 := (0, F.higgs)
  let u : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) → Coord →
      fieldValues (⊤ : Submonoid ℍ[ℝ]) := fun φ z =>
    ⟨(component φ (η.1.1 PUnit.unit) z, component φ (η.2.1 PUnit.unit) z),
      fun _ => ⟨mem_span_top _, mem_span_top _⟩⟩
  have h3 : 0 < z₀ 3 := by simp [hz₀]
  have hu : u chart =ᶠ[𝓝 z₀] fun _ => testPair := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds h3] with z hz
    refine Subtype.ext (Prod.ext (funext fun μ => ?_) (higgsIn_fields (hf := contDiffOn_const)
      (hmem := fun _ _ => mem_span_top _) hz))
    simp only [u, η, component]
    split_ifs <;> rfl
  have hval : ∀ n : ℕ, (scaledLinearization metric (powerFields n 0) chart PUnit.unit (u chart)
      z₀).2.2.imK = -2 * (2 * 2 ^ n) := fun n => by
    have := scaledLinearization_powerFields n 0 h3
    simp only [scaledLinearization, if_pos h3, hu.eq_of_nhds, hu.fderiv_eq] at this ⊢
    rw [this]
    simp [hz₀]
  have e := smul_eq_pullTarget h isOrientedChart_chart hψ (i := PUnit.unit) (subset_univ _)
    (subset_univ _) (η := η) (u := u chart) (v := u ψ) (fun _ => rfl) (fun _ => rfl) hd
    h3 hxψ
  have e' := smul_eq_pullTarget (isEllipticIteratedEdge_powerFields_nat 1) isOrientedChart_chart hψ
    (i := PUnit.unit) (subset_univ _) (subset_univ _) (η := η) (u := u chart) (v := u ψ)
    (fun _ => rfl) (fun _ => rfl) hd h3 hxψ
  simp only [hcu, if_true, if_neg hψu] at e
  have e2 := smul_right_injective _ ((coords_param_pos_iff chart_mem_maximalAtlas hψ.1 hd hxψ).2
    h3).ne' (e.trans e'.symm)
  have e3 := (hval 0).symm.trans ((congrArg (fun w : Target ℍ[ℝ] => w.2.2.imK) e2).trans (hval 1))
  norm_num at e3

end Link

section Examples

open RotationKnot (rotationGroup rotationTriple_mem_span)
open KnotConditionSanity (isBoundaryLink_axis)

/-- At the knot solution of charge one `y A` and `y Φ` are polynomials in the direction. -/
theorem hasExtension_modelFields {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {t : Fin 3 → Matrix n n ℂ}
    (hL : (Submodule.span ℝ (Gauge.lieAlgebra G) : Set _) ⊆ Gauge.lieAlgebra G)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    HasExtension (KnotModelOne.modelFields hL ht) chart PUnit.unit ∞ knotBlowDown
      (knotBlowUp chart) := by
  refine ⟨fun p => ![0, (p.2.2 2 * p.2.2 1) • t 0, -((p.2.2 2 * p.2.2 0) • t 0), 0],
    fun p => ![(1 + p.2.2 2 ^ 2) • t 0, p.2.2 0 • t 1 + p.2.2 1 • t 2,
      p.2.2 0 • t 2 - p.2.2 1 • t 1, 0],
    ContDiff.contDiffOn <| contDiff_pi.2 fun μ => by fin_cases μ <;> simp <;> fun_prop,
    ContDiff.contDiffOn <| contDiff_pi.2 fun μ => by fin_cases μ <;> simp <;> fun_prop,
    fun p hp hy => ?_⟩
  have hR : p.2.1 ≠ 0 := fun h => by simp [knotBlowDown_three, h] at hy
  have hs : p.2.2 2 ≠ 0 := fun h => by simp [knotBlowDown_three, h] at hy
  have hr := radius_knotBlowDown hp.1 hp.2.1
  have hq : KnotModelOne.sqDist (knotBlowDown p) = p.2.1 ^ 2 := by
    rw [← hr, radius, Real.sq_sqrt (by positivity), KnotModelOne.sqDist]
  have hh : KnotModelOne.heightDist (knotBlowDown p) = knotBlowDown p 3 * p.2.1 := congrArg _ hr
  obtain ⟨h1, h2⟩ := KnotModelOne.components_halfFields (hL := hL)
    (hf := KnotModelOne.contDiffOn_model.1) (hh := KnotModelOne.contDiffOn_model.2)
    (hmf := fun z μ => (KnotModelOne.model_mem ht z μ).1)
    (hmh := fun z μ => (KnotModelOne.model_mem ht z μ).2) hy PUnit.unit
  rw [KnotModelOne.modelFields, h1, h2]
  simp only [KnotModelOne.connection, KnotModelOne.higgs, hq, hh]
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [knotBlowDown, smul_smul, smul_add, smul_sub, neg_div] <;> field_simp

/-- **Along a knot of charge one**: at the knot solution of the half space for `SO(3)` with the
label one the linearisation is elliptic in the iterated-edge calculus of the axis, with smooth
coefficients. -/
theorem isEllipticIteratedEdge_modelFields :
    IsEllipticIteratedEdge (HalfSpace.bundle rotationGroup) HalfSpace.orientation KnotCircles.axis
      (scaledLinearization HalfSpace.metric (KnotModelOne.modelFields (G := rotationGroup)
        RotationKnot.span_lieAlgebra_subset rotationTriple_mem_span)) ∞ := by
  have hG :=
    Gauge.PrincipalTripleSanity.isCompactSimpleUnitaryGroup_specialOrthogonalGroup_three
  exact isEllipticIteratedEdge_of_cover le_rfl (fun X hX Y hY =>
    Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hY))) (isBoundaryLink_axis.2 0).1
    (isBoundaryLink_axis.2 0).2.2.1 fun x _ => ⟨chart, isOrientedChart_chart, mem_source_chart x,
      KnotCircles.isStraightAlong_axis, PUnit.unit, subset_univ _, hasExtension_modelFields _ _⟩

/-- Round each of its points the circle in the boundary of the closed four-ball is the axis of an
oriented chart. -/
theorem exists_chart_ballCircle (x : BallModel.Ball) (hx : x ∈ BallModel.ballCircle) :
    ∃ φ, IsOrientedChart (Manifold.ClosedBall.orientation 4) φ ∧ x ∈ φ.source ∧
      (∃ i : (BallModel.bundle LinearisationSanity.group).ι,
        φ.source ⊆ (BallModel.bundle LinearisationSanity.group).baseSet i) ∧
      IsStraightAlong φ BallModel.ballCircle := by
  obtain ⟨ψ, hψ, hxψ, hs⟩ := (BallModel.isBoundaryLink_ballCircle.2 0).2.2.2 x hx
  obtain ⟨φ, hφ, hxφ, -, hs'⟩ := exists_isOrientedChart_isStraightAlong
    (Manifold.ClosedBall.orientation 4) hψ hs hxψ
  exact ⟨φ, hφ, hxφ, ⟨PUnit.unit, subset_univ _⟩, hs'⟩

/-- **On a compact manifold with a knot**: at the zero fields on the closed four-ball the
linearisation is elliptic in the iterated-edge calculus of a circle in the boundary sphere, with
smooth coefficients. -/
theorem isEllipticIteratedEdge_ballCircle :
    IsEllipticIteratedEdge (BallModel.bundle LinearisationSanity.group)
      (Manifold.ClosedBall.orientation 4) BallModel.ballCircle
      (scaledLinearization BallModel.euclideanMetric
        (EdgeSobolevSanity.zeroFields LinearisationSanity.group)) ∞ :=
  isEllipticIteratedEdge_of_extension le_rfl LinearisationSanity.commutator_mem_span
    (BallModel.isBoundaryLink_ballCircle.2 0).1 exists_chart_ballCircle
    (fun φ _ i _ _ => ⟨0, 0, contDiffOn_const, contDiffOn_const, fun z _ _ => by
      simp [EdgeSobolevSanity.connectionIn_higgsIn_zeroFields φ i z]⟩)
    fun φ _ i _ _ => ⟨0, 0, contDiffOn_const, contDiffOn_const, fun p _ _ => by
      simp [EdgeSobolevSanity.connectionIn_higgsIn_zeroFields φ i (knotBlowDown p)]⟩

/-- **The term of order zero need not be smooth at the faces**: the flat connection
`d (r² sin (1/r)) t₁`, `r = 1 - ‖x‖²`, on the closed four-ball solves the equations, and its
linearisation is elliptic in the iterated-edge calculus of the circle; with a term of order zero
that is `C¹` up to the faces it is not. -/
theorem isEllipticIteratedEdge_waveFields :
    ∃ hX : LinearisationSanity.triple 0 ∈ Gauge.lieAlgebra LinearisationSanity.group,
      IsSolution BallModel.euclideanMetric (Manifold.ClosedBall.orientation 4) (waveFields _ hX) ∧
      IsEllipticIteratedEdge (BallModel.bundle LinearisationSanity.group)
        (Manifold.ClosedBall.orientation 4) BallModel.ballCircle
        (scaledLinearization BallModel.euclideanMetric (waveFields _ hX)) ∧
      ¬ IsEllipticIteratedEdge (BallModel.bundle LinearisationSanity.group)
        (Manifold.ClosedBall.orientation 4) BallModel.ballCircle
        (scaledLinearization BallModel.euclideanMetric (waveFields _ hX)) 1 := by
  have hX : LinearisationSanity.triple 0 ∈ Gauge.lieAlgebra LinearisationSanity.group :=
    Gauge.su2Mat_mem_lieAlgebra _ _ _
  refine ⟨hX, isSolution_waveFields _ _, isEllipticIteratedEdge_of_empty
    (isEllipticIteratedEdge_empty.2
      ((LinearisationSanity.isEllipticUniformlyDegenerate_iff_isEdgeElliptic _ _ _).2
        (isEdgeElliptic_waveFields LinearisationSanity.commutator_mem_span)))
    (BallModel.isBoundaryLink_ballCircle.2 0).1 exists_chart_ballCircle, fun h => ?_⟩
  obtain ⟨x, hx⟩ := (BallModel.isBoundaryLink_ballCircle.2 0).2.1.nonempty
  obtain ⟨φ, hφ, hxφ, ⟨i, hi⟩, hs⟩ := h.2.1 x hx
  obtain ⟨L, -, ⟨b, hb, hLb⟩, hL⟩ :=
    (h.2.2.2 φ hφ i hi).2 (fun hd => Set.disjoint_left.1 hd hxφ hx) hs
  have hx0 : coords φ x = Pi.single 0 (coords φ x 0) := by
    obtain ⟨h1, h2, h3⟩ := (hs x hxφ).1 hx
    ext μ
    fin_cases μ <;> simp [h1, h2, h3]
  refine not_contDiffOn_knotBlowUp hX (i := i) hφ BallModel.euclideanMetric
    (hx0 ▸ coords_mem_domain hxφ) (LinearisationSanity.triple_mem 1) (fun h => ?_)
    (fun v p hp hy => ?_) hb
  · exact LinearisationSanity.triple_two_ne_zero
      (LinearisationSanity.triple_relations.1.symm.trans (sub_eq_zero.2 h))
  · rw [← hLb v p hp hy, hL _ _ hp.2.2.2 hy (differentiableAt_const v)]

/-- The pole turned by a square root has the Nahm pole condition modified along the axis, with the
label zero. -/
theorem isKnotPole_rootFields {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) {t : Fin 3 → Matrix n n ℂ}
    (ht : Gauge.IsPrincipalTriple G t) :
    IsKnotPole metric HalfSpace.orientation t ![KnotCircles.axis] (KnotLines.alongAxis 1) ![0]
      (RootPole.rootFields hG ht) := by
  have key : ∀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ, (∀ z : Coord, 0 < z 3 →
      Φ₀ z = (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ)) →
      IsModelledBy metric HalfSpace.orientation (RootPole.rootFields hG ht) chart PUnit.unit
        (fun _ => 1) (1 / 2) 0 Φ₀ := fun Φ₀ hΦ => by
    refine ⟨⟨isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
      ⟨fun _ _ => contDiffOn_const, fun z hz => KnotModelOne.one_orthonormal hz⟩, 1, 1,
      4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖), ⟨contDiffOn_const, contDiffOn_const,
        fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩, fun z _ hpos μ => ?_⟩
    have h := RootPole.norm_rootFields_le hG ht hpos PUnit.unit μ
    have h3 : (Fin.snoc (fun b => ∑ a, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b • Φ₀ z a.castSucc)
        (Φ₀ z 3) : Fin 4 → Matrix n n ℂ) μ =
          (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) μ := by
      rw [hΦ z hpos]
      induction μ using Fin.lastCases with
      | last => simp [Fin.snoc]
      | cast b => simp [Matrix.one_apply]
    simp only [h3, Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply, add_zero,
      sub_zero]
    exact h
  refine ⟨⟨ht, fun j => by fin_cases j; exact Sanity.isKnotLabel_zero⟩, 1 / 2, one_half_pos,
    fun x _ _ => ⟨chart, PUnit.unit, fun _ => 1, mem_source_chart x, key _ fun z _ => rfl⟩,
    fun j x _ => ⟨chart, PUnit.unit, fun _ => 1, 0, Sanity.poleHiggs t, mem_source_chart x, ?_,
      fun l hl => absurd (Subsingleton.elim l j) hl, fun _ _ _ => rfl,
      fun z hz _ => ⟨1, one_pos, (KnotLines.alongAxis_eq_frame j
        (nonneg_of_mem_domain hz)).trans (one_smul ℝ _).symm⟩, ?_, key _ fun z _ => ?_⟩⟩
  · fin_cases j; exact KnotCircles.isStraightAlong_axis
  · fin_cases j
    exact Sanity.isModelKnotSolution_pole ht
  · funext μ
    fin_cases μ <;> simp [Sanity.poleHiggs, Fin.snoc, Fin.castLT]

/-- **The term of order zero at a solution along a knot**: for every compact simple group and
principal triple there is a solution on the half space with the Nahm pole condition modified along
the axis whose linearisation is elliptic in the iterated-edge calculus of the axis, but not with a
term of order zero of class `C¹` up to the faces. -/
theorem exists_isKnotPole_not_smooth {n : Type} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    ∃ F : Fields (bundle G), IsSolution metric HalfSpace.orientation F ∧
      IsKnotPole metric HalfSpace.orientation t ![KnotCircles.axis] (KnotLines.alongAxis 1) ![0] F ∧
      IsEllipticIteratedEdge (bundle G) HalfSpace.orientation KnotCircles.axis
        (scaledLinearization metric F) ∧
      ¬ IsEllipticIteratedEdge (bundle G) HalfSpace.orientation KnotCircles.axis
        (scaledLinearization metric F) 1 := by
  have hm := fun X => Gauge.mem_span_lieAlgebra_iff (X := X) hG.isClosed
  refine ⟨RootPole.rootFields hG ht, RootPole.isSolution_rootFields hG ht,
    isKnotPole_rootFields hG ht, isEllipticIteratedEdge_of_empty (isEllipticIteratedEdge_empty.2
      ((LinearisationSanity.isEllipticUniformlyDegenerate_iff_isEdgeElliptic _ _ _).2
        (LinearisationSanity.isEdgeElliptic_of_nahmPole (fun X hX Y hY =>
          (hm _).2 (Gauge.commutator_mem_lieAlgebra hG.isClosed ((hm X).1 hX) ((hm Y).1 hY)))
          (RootPole.isNahmPole_rootFields hG ht))))
      (isBoundaryLink_axis.2 0).1 fun x _ => ⟨chart, isOrientedChart_chart, mem_source_chart x,
        ⟨PUnit.unit, subset_univ _⟩, KnotCircles.isStraightAlong_axis⟩, fun h => ?_⟩
  have hmeet : ¬ Disjoint chart.source KnotCircles.axis := fun hd => by
    obtain ⟨x, hx⟩ := (isBoundaryLink_axis.2 0).2.1.nonempty
    exact Set.disjoint_left.1 hd (mem_source_chart x) hx
  obtain ⟨L, -, ⟨b, hb, hLb⟩, hL⟩ := (h.2.2.2 chart isOrientedChart_chart PUnit.unit
    (subset_univ _)).2 hmeet KnotCircles.isStraightAlong_axis
  obtain ⟨v, hv⟩ := RootPole.exists_not_differentiableWithinAt hG ht PUnit.unit
  have hmem : MapsTo (fun s : ℝ => ((0 : ℝ), s, (Pi.single 2 1 : Fin 3 → ℝ))) (Ici 0)
      (knotBlowUp chart) := fun s hs =>
    mem_knotBlowUp_chart hs (by simp [Fin.sum_univ_three]) (by simp)
  have hdown : ∀ s : ℝ, knotBlowDown (0, s, Pi.single 2 1) = Pi.single 3 s := fun s => by
    ext μ
    fin_cases μ <;> simp [knotBlowDown]
  refine hv (fun s => (b (0, s, Pi.single 2 1) v : equationValues G)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h3 : 0 < knotBlowDown (0, s, Pi.single 2 1) 3 := by rw [hdown]; simpa using hs
    rw [← hLb v _ (hmem hs.le) h3, hL _ _ (hmem hs.le).2.2.2 h3 (differentiableAt_const v), hdown]
  · have h := ((hb.differentiableOn one_ne_zero).comp (s := Ici 0) (by fun_prop) hmem) 0
      self_mem_Ici
    exact ((equationValues G).subtypeL.differentiableAt.comp_differentiableWithinAt (0 : ℝ)
      (h.clm_apply (differentiableWithinAt_const v))).mono Ioi_subset_Ici_self

end Examples

end KapustinWitten.IteratedEdgeSanity

end
