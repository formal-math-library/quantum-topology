import Canon.Geometry.Manifold.RiemannSurface.Examples
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Topology.Covering.Quotient

section

open scoped LinearAlgebra.Projectivization Real ComplexConjugate

namespace RiemannSphere

/-- Helper point: the north pole `P = (0, 0, 1)` of the Riemann sphere. -/
noncomputable def sanityNorthPole : RiemannSphere :=
  (⟨!₂[0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Helper point: the point `(1, 0, 0)` on the equator of the Riemann sphere. -/
noncomputable def sanityEquatorPoint : RiemannSphere :=
  (⟨!₂[1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The north pole `P` is covered by the chart from the south pole, where it is `0`. -/
theorem southChart_northPole :
    sanityNorthPole ∈ southChart.source ∧ southChart sanityNorthPole = 0 := by
  refine ⟨?_, ?_⟩
  · show (1 : ℝ) ≠ -1
    norm_num
  · apply Complex.ext
    · show (0 : ℝ) * (1 - -1 * 1)⁻¹ = 0
      simp
    · show -1 * (0 : ℝ) * (1 - -1 * 1)⁻¹ = 0
      simp

/-- Non-instance: the north pole is not in the source of the chart from the north pole. -/
theorem northPole_not_mem_northChart_source : sanityNorthPole ∉ northChart.source := by
  show ¬((1 : ℝ) ≠ 1)
  simp

/-- Normalisation: the chart from the north pole is `(x + iy)/(1 - z)`, with no factor `2`: it
sends the equator point `(1, 0, 0)` to `1`. -/
theorem northChart_equatorPoint : northChart sanityEquatorPoint = 1 := by
  apply Complex.ext
  · show (1 : ℝ) * (1 - 1 * 0)⁻¹ = 1
    simp
  · show 1 * (0 : ℝ) * (1 - 1 * 0)⁻¹ = 0
    simp

/-- Characterisation: off the poles the two charts satisfy `z_N · z_S = 1`, so the transition
function is `w ↦ 1/w`, holomorphic; in particular the charts are not complex conjugate. -/
theorem northChart_mul_southChart (p : RiemannSphere) (h1 : p.1 2 ≠ 1) (h2 : p.1 2 ≠ -1) :
    northChart p * southChart p = 1 := by
  have hsph : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq p.1
    rw [mem_sphere_zero_iff_norm.mp p.2, Fin.sum_univ_three] at this
    linarith
  have hu : (1 - 1 * p.1 2) * (1 - 1 * p.1 2)⁻¹ = 1 :=
    mul_inv_cancel₀ fun h => h1 (by linarith)
  have hv : (1 - -1 * p.1 2) * (1 - -1 * p.1 2)⁻¹ = 1 :=
    mul_inv_cancel₀ fun h => h2 (by linarith)
  apply Complex.ext
  · show p.1 0 * (1 - 1 * p.1 2)⁻¹ * (p.1 0 * (1 - -1 * p.1 2)⁻¹) -
      1 * p.1 1 * (1 - 1 * p.1 2)⁻¹ * (-1 * p.1 1 * (1 - -1 * p.1 2)⁻¹) = 1
    generalize (1 - 1 * p.1 2)⁻¹ = u at hu ⊢
    generalize (1 - -1 * p.1 2)⁻¹ = v at hv ⊢
    linear_combination u * v * hsph + (1 + p.1 2) * v * hu + hv
  · show p.1 0 * (1 - 1 * p.1 2)⁻¹ * (-1 * p.1 1 * (1 - -1 * p.1 2)⁻¹) +
      1 * p.1 1 * (1 - 1 * p.1 2)⁻¹ * (p.1 0 * (1 - -1 * p.1 2)⁻¹) = 0
    ring

end RiemannSphere

namespace Projectivization

/-- Helper point: `(1 : 0) ∈ P¹(ℂ)`. -/
noncomputable def sanityInfty : ℙ ℂ (Fin 2 → ℂ) :=
  mk ℂ ![1, 0] fun h => by simpa using congrFun h 0

/-- `(1 : 0)` lies in `U₀` with `z₀`-coordinate `0`, and is the point missing from `U₁`. -/
theorem affineChart_sanityInfty : sanityInfty ∈ (projectiveLineChart 0).source ∧
    projectiveLineChart 0 sanityInfty = 0 ∧ sanityInfty ∉ (projectiveLineChart 1).source := by
  refine ⟨?_, ?_, ?_⟩
  · show (![1, 0] : Fin 2 → ℂ) 0 ≠ 0
    simp
  · show (![1, 0] : Fin 2 → ℂ) 1 / (![1, 0] : Fin 2 → ℂ) 0 = 0
    simp
  · show ¬((![1, 0] : Fin 2 → ℂ) 1 ≠ 0)
    simp

/-- Characterisation: on `U₀ ∩ U₁`, `z₁ = z₀⁻¹`; the transition function is `z ↦ 1/z`. -/
theorem affineChart_zero_mul_affineChart_one (p : ℙ ℂ (Fin 2 → ℂ))
    (h0 : p ∈ (projectiveLineChart 0).source) (h1 : p ∈ (projectiveLineChart 1).source) :
    projectiveLineChart 0 p * projectiveLineChart 1 p = 1 := by
  induction p using Projectivization.ind with
  | h v hv =>
    have h0' : v 0 ≠ 0 := h0
    have h1' : v 1 ≠ 0 := h1
    show v 1 / v 0 * (v 0 / v 1) = 1
    rw [div_mul_div_comm, mul_comm (v 1) (v 0), div_self (mul_ne_zero h0' h1')]

end Projectivization

namespace Complex

/-- `q(1/4) = e^{πi/2} = i`; this fixes both the period `1` and the sign of the exponent. -/
theorem cylinderExpEquiv_quarter :
    ((Additive.toMul (cylinderExpEquiv ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) : ℂˣ)
      : ℂ) = I := by
  show exp (2 * π * I * (1 / 4)) = I
  rw [show 2 * (π : ℂ) * I * (1 / 4) = (π / 2 : ℂ) * I by ring, exp_mul_I, cos_pi_div_two,
    sin_pi_div_two]
  simp

/-- Characterisation: a chart `z` of the cylinder is a local section of `p : ℂ → ℂ/ℤ`:
`p(z(x)) = x` on its source. -/
theorem coe_apply_of_mem_cylinderCharts
    {e : OpenPartialHomeomorph (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ℂ} (he : e ∈ cylinderCharts)
    {x : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (hx : x ∈ e.source) :
    ((e x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = x := by
  rw [← he (e x) (e.map_source hx), e.left_inv hx]

/-- Characterisation: read in any chart `z` of the cylinder, `q` is `z ↦ e^{2πiz}`, holomorphic. -/
theorem cylinderExpEquiv_eq_exp_of_mem_cylinderCharts
    {e : OpenPartialHomeomorph (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ℂ} (he : e ∈ cylinderCharts)
    {x : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (hx : x ∈ e.source) :
    ((Additive.toMul (cylinderExpEquiv x) : ℂˣ) : ℂ) = exp (2 * π * I * e x) := by
  conv_lhs => rw [← coe_apply_of_mem_cylinderCharts he hx]
  rfl

/-- Agreement: `q` is Mathlib's `q`-parameter `Function.Periodic.qParam 1`, `z ↦ e^{2πiz/1}`, the
`q` of Mathlib's `q`-expansions. -/
theorem cylinderExpEquiv_coe_eq_qParam (z : ℂ) :
    ((Additive.toMul (cylinderExpEquiv (z : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) : ℂˣ) : ℂ) =
      Function.Periodic.qParam 1 z := by
  show exp (2 * π * I * z) = exp (2 * π * I * z / ((1 : ℝ) : ℂ))
  rw [ofReal_one, div_one]

/-- Non-vacuity: the charts of the cylinder cover `ℂ/ℤ`; every point lies in the source of a local
inverse of `p : ℂ → ℂ/ℤ`. -/
theorem cylinderCharts_cover (x : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    ∃ e ∈ cylinderCharts, x ∈ e.source := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (1 : ℂ)) := by
    rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
    refine ⟨1, one_pos, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp y.2
    have h : |(n : ℝ)| < 1 := by
      rw [dist_zero_right, AddSubgroup.coe_norm, ← hn, zsmul_one, norm_intCast] at hy
      exact hy
    rw [abs_lt] at h
    have h1 : (-1 : ℤ) < n := by exact_mod_cast h.1
    have h2 : n < 1 := by exact_mod_cast h.2
    have hn0 : n = 0 := by omega
    ext
    rw [← hn, hn0, zero_smul, AddSubgroup.coe_zero]
  have hc := ((AddSubgroup.zmultiples (1 : ℂ)).isAddQuotientCoveringMap_of_comm
    (isDiscrete_iff_discreteTopology.mpr hd)).isCoveringMap.isLocalHomeomorph
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨e, hz, he⟩ := hc z
  refine ⟨e.symm, fun w _ => (congrFun he w).symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, he]
  exact e.map_source hz

/-- Helper chart: a chart of the cylinder at the class of `0` followed by complex conjugation, a
local homeomorphism `ℂ/ℤ → ℂ` whose inverse is `w ↦ p(w̄)`. -/
noncomputable def sanityConjCylinderChart :
    OpenPartialHomeomorph (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ℂ :=
  (cylinderCharts_cover 0).choose.transHomeomorph conjCLE.toHomeomorph

/-- Non-instance: the local homeomorphism with inverse `w ↦ p(w̄)` (antiholomorphic to the charts
of the cylinder) is not a chart of the cylinder. -/
theorem sanityConjCylinderChart_not_mem_cylinderCharts :
    sanityConjCylinderChart ∉ cylinderCharts := by
  obtain ⟨he, h0⟩ := (cylinderCharts_cover 0).choose_spec
  set e := (cylinderCharts_cover 0).choose
  intro hc
  have hreal : ∀ v ∈ e.target, v.im = 0 := by
    intro v hv
    have h1 := he v hv
    have h2 : e.symm v = ((conj v : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
      have h := hc (conj v) (show conj (conj v) ∈ e.target by rwa [conj_conj])
      change e.symm (conj (conj v)) = _ at h
      rwa [conj_conj] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (h1.symm.trans h2))
    have hi := congrArg Complex.im hk
    rw [zsmul_one, intCast_im, add_im, neg_im, conj_im] at hi
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source h0)
  have hv : e 0 + ((ε / 2 : ℝ) : ℂ) * I ∈ e.target := hball <| by
    rw [Metric.mem_ball, dist_self_add_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 := hreal _ hv
  rw [add_im, hreal _ (e.map_source h0), im_ofReal_mul, I_im, mul_one, zero_add] at h1
  linarith

end Complex

namespace RiemannSurface

/-- Agreement: for the identity covering of `ℂ` (charted by itself), the identity chart is a
chart of the covering surface. -/
theorem refl_mem_coveringCharts_id :
    OpenPartialHomeomorph.refl ℂ ∈ coveringCharts (id : ℂ → ℂ) :=
  ⟨OpenPartialHomeomorph.refl ℂ, chartedSpaceSelf_atlas.mpr rfl, fun _ _ => Set.mem_univ _,
    fun _ _ => rfl⟩

/-- Helper chart: complex conjugation `ℂ → ℂ`, a homeomorphism that is not holomorphic. -/
noncomputable def sanityConjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

/-- Non-instance: complex conjugation is a local homeomorphism over `id : ℂ → ℂ` but not a chart
of the covering surface, whose charts are charts of the base composed with `p`. -/
theorem sanityConjChart_not_mem_coveringCharts_id :
    sanityConjChart ∉ coveringCharts (id : ℂ → ℂ) := by
  rintro ⟨c, hc, -, h⟩
  rw [chartedSpaceSelf_atlas] at hc
  subst hc
  have h' : conj Complex.I = Complex.I := h Complex.I (Set.mem_univ _)
  rw [Complex.conj_I] at h'
  have h2 := congrArg Complex.im h'
  norm_num at h2

end RiemannSurface

end

namespace RiemannSurfaceExamplesSanity

/-- The projective line `P¹(ℂ)` is a Riemann surface (the class `RiemannSurface`), the transition
functions between the affine charts `z₀` and `z₁` being `t ↦ 1/t` on `ℂ ∖ {0}`, holomorphic, and
the quotient topology being Hausdorff; this tests `Projectivization.projectiveLineChart`,
`Projectivization.instTopologicalSpace` and the atlas of the instance
`ChartedSpace ℂ (ℙ ℂ (Fin 2 → ℂ))`. -/
theorem riemannSurface_projectiveLine : RiemannSurface (Projectivization ℂ (Fin 2 → ℂ)) := by
  have hmul : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      p ∈ (Projectivization.projectiveLineChart 0).source →
      p ∈ (Projectivization.projectiveLineChart 1).source →
      Projectivization.projectiveLineChart 0 p * Projectivization.projectiveLineChart 1 p = 1 := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      intro h0 h1
      have h0' : v 0 ≠ 0 := h0
      have h1' : v 1 ≠ 0 := h1
      show v 1 / v 0 * (v 0 / v 1) = 1
      rw [div_mul_div_comm, mul_comm (v 1) (v 0), div_self (mul_ne_zero h0' h1')]
  have hcover : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      p ∈ (Projectivization.projectiveLineChart 0).source ∨
      p ∈ (Projectivization.projectiveLineChart 1).source := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      by_contra h
      rw [not_or] at h
      apply hv
      funext k
      fin_cases k
      exacts [not_not.mp (show ¬(v 0 ≠ 0) from h.1), not_not.mp (show ¬(v 1 ≠ 0) from h.2)]
  have hz0 : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      p ∉ (Projectivization.projectiveLineChart 1).source →
      Projectivization.projectiveLineChart 0 p = 0 := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      intro h1
      have h1' : v 1 = 0 := not_not.mp (show ¬(v 1 ≠ 0) from h1)
      show v 1 / v 0 = 0
      rw [h1', zero_div]
  have hz1 : ∀ p : Projectivization ℂ (Fin 2 → ℂ),
      p ∉ (Projectivization.projectiveLineChart 0).source →
      Projectivization.projectiveLineChart 1 p = 0 := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      intro h0
      have h0' : v 0 = 0 := not_not.mp (show ¬(v 0 ≠ 0) from h0)
      show v 0 / v 1 = 0
      rw [h0', zero_div]
  have hsep : ∀ (e : OpenPartialHomeomorph (Projectivization ℂ (Fin 2 → ℂ)) ℂ)
      (p q : Projectivization ℂ (Fin 2 → ℂ)), p ≠ q → p ∈ e.source → q ∈ e.source →
      ∃ u v : Set (Projectivization ℂ (Fin 2 → ℂ)),
        IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
    intro e p q hpq hp hq
    obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation fun h => hpq (e.injOn hp hq h)
    exact ⟨e.source ∩ e ⁻¹' A, e.source ∩ e ⁻¹' B, e.isOpen_inter_preimage hA,
      e.isOpen_inter_preimage hB, ⟨hp, hpA⟩, ⟨hq, hqB⟩,
      Set.disjoint_left.mpr fun r hr hr' => Set.disjoint_left.mp hAB hr.2 hr'.2⟩
  have hsep' : ∀ p q : Projectivization ℂ (Fin 2 → ℂ),
      p ∈ (Projectivization.projectiveLineChart 0).source →
      p ∉ (Projectivization.projectiveLineChart 1).source →
      q ∉ (Projectivization.projectiveLineChart 0).source →
      q ∈ (Projectivization.projectiveLineChart 1).source →
      ∃ u v : Set (Projectivization ℂ (Fin 2 → ℂ)),
        IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
    intro p q hp0 hp1 hq0 hq1
    refine ⟨_, _, (Projectivization.projectiveLineChart 0).isOpen_inter_preimage
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)),
      (Projectivization.projectiveLineChart 1).isOpen_inter_preimage
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)), ⟨hp0, ?_⟩, ⟨hq1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, hz0 p hp1]
      exact Metric.mem_ball_self one_pos
    · rw [Set.mem_preimage, hz1 q hq0]
      exact Metric.mem_ball_self one_pos
    · refine Set.disjoint_left.mpr fun r hr hr' => ?_
      have h := congrArg norm (hmul r hr.1 hr'.1)
      rw [norm_mul, norm_one] at h
      have h0 : ‖Projectivization.projectiveLineChart 0 r‖ < 1 := mem_ball_zero_iff.mp hr.2
      have h1 : ‖Projectivization.projectiveLineChart 1 r‖ < 1 := mem_ball_zero_iff.mp hr'.2
      nlinarith [norm_nonneg (Projectivization.projectiveLineChart 0 r),
        norm_nonneg (Projectivization.projectiveLineChart 1 r)]
  have h10 : ∀ t : ℂ, (Projectivization.projectiveLineChart 0).symm t ∈
      (Projectivization.projectiveLineChart 1).source → t ≠ 0 ∧
      Projectivization.projectiveLineChart 1 ((Projectivization.projectiveLineChart 0).symm t) =
        t⁻¹ := by
    intro t ht
    have h := hmul _ ((Projectivization.projectiveLineChart 0).map_target (Set.mem_univ t)) ht
    rw [(Projectivization.projectiveLineChart 0).right_inv (Set.mem_univ t)] at h
    exact ⟨left_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_right h⟩
  have h01 : ∀ t : ℂ, (Projectivization.projectiveLineChart 1).symm t ∈
      (Projectivization.projectiveLineChart 0).source → t ≠ 0 ∧
      Projectivization.projectiveLineChart 0 ((Projectivization.projectiveLineChart 1).symm t) =
        t⁻¹ := by
    intro t ht
    have h := hmul _ ht ((Projectivization.projectiveLineChart 1).map_target (Set.mem_univ t))
    rw [(Projectivization.projectiveLineChart 1).right_inv (Set.mem_univ t)] at h
    exact ⟨right_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_left h⟩
  have hT2 : T2Space (Projectivization ℂ (Fin 2 → ℂ)) := by
    refine ⟨fun p q hpq => ?_⟩
    by_cases hp1 : p ∈ (Projectivization.projectiveLineChart 1).source
    · by_cases hq1 : q ∈ (Projectivization.projectiveLineChart 1).source
      · exact hsep _ p q hpq hp1 hq1
      · have hq0 := (hcover q).resolve_right hq1
        by_cases hp0 : p ∈ (Projectivization.projectiveLineChart 0).source
        · exact hsep _ p q hpq hp0 hq0
        · obtain ⟨u, v, hu, hv, hqu, hpv, huv⟩ := hsep' q p hq0 hq1 hp0 hp1
          exact ⟨v, u, hv, hu, hpv, hqu, huv.symm⟩
    · have hp0 := (hcover p).resolve_right hp1
      by_cases hq0 : q ∈ (Projectivization.projectiveLineChart 0).source
      · exact hsep _ p q hpq hp0 hq0
      · exact hsep' p q hp0 hp1 hq0 ((hcover q).resolve_left hq0)
  have hM : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ (Projectivization ℂ (Fin 2 → ℂ)) := by
    refine isManifold_of_contDiffOn (modelWithCornersSelf ℂ ℂ) ⊤ _ fun e e' he he' => ?_
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ]
    show ContDiffOn ℂ ⊤ (e.symm.trans e') (e.symm.trans e').source
    obtain rfl | rfl : e = Projectivization.projectiveLineChart 0 ∨
        e = Projectivization.projectiveLineChart 1 := he <;>
      obtain rfl | rfl : e' = Projectivization.projectiveLineChart 0 ∨
        e' = Projectivization.projectiveLineChart 1 := he'
    · exact contDiffOn_id.congr fun t _ =>
        (Projectivization.projectiveLineChart 0).right_inv (Set.mem_univ t)
    · exact ((contDiffOn_inv ℂ).mono fun t ht => (h10 t ht.2).1).congr fun t ht => (h10 t ht.2).2
    · exact ((contDiffOn_inv ℂ).mono fun t ht => (h01 t ht.2).1).congr fun t ht => (h01 t ht.2).2
    · exact contDiffOn_id.congr fun t _ =>
        (Projectivization.projectiveLineChart 1).right_inv (Set.mem_univ t)
  exact @RiemannSurface.mk _ _ _ hM hT2

end RiemannSurfaceExamplesSanity

namespace RiemannSurfaceExamplesSanity

open scoped LinearAlgebra.Projectivization

/-- Uniqueness: the topology synthesised on `P¹(ℂ)` is the one quotient instance
`Projectivization.quotientTopologicalSpace` (the `Quotient` topology of `ℂ² ∖ {0}`), already at
reducible-and-instances transparency; no second topology term on the projectivization is found
first. Catalogue: nt-con-complex-projective-line-p-1-c. -/
theorem topologicalSpace_projectiveLine_eq_quotient :
    (inferInstance : TopologicalSpace (ℙ ℂ (Fin 2 → ℂ))) =
      Projectivization.quotientTopologicalSpace ℂ (Fin 2 → ℂ) := by
  with_reducible_and_instances rfl

/-- Agreement: a set `U ⊆ P¹(ℂ)` is open exactly when its preimage `{v ≠ 0 | [v] ∈ U}` in
`ℂ² ∖ {0}` under `Projectivization.mk'` is open, by Mathlib's `isQuotientMap_quotient_mk'`
read in the topology synthesised on `P¹(ℂ)`. -/
theorem isOpen_iff_isOpen_preimage_mk' (U : Set (ℙ ℂ (Fin 2 → ℂ))) :
    IsOpen U ↔ IsOpen ((Projectivization.mk' ℂ) ⁻¹' U) :=
  (isQuotientMap_quotient_mk' (s := projectivizationSetoid ℂ (Fin 2 → ℂ))).isOpen_preimage.symm

/-- Non-vacuity of the topology: the source `U₀ = {x₀ ≠ 0}` of the affine chart `z₀` is open and
dense in `P¹(ℂ)`; its one missing point `(0 : 1)` is a limit of points of `U₀`. -/
theorem projectiveLineChart_zero_source_open_dense :
    IsOpen (Projectivization.projectiveLineChart 0).source ∧
      Dense (Projectivization.projectiveLineChart 0).source := by
  refine ⟨(Projectivization.projectiveLineChart 0).open_source, ?_⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  by_cases h0 : p ∈ (Projectivization.projectiveLineChart 0).source
  · exact ⟨p, hp, h0⟩
  have h1 : p ∈ (Projectivization.projectiveLineChart 1).source := by
    induction p using Projectivization.ind with
    | h v hv =>
      show v 1 ≠ 0
      intro h1
      apply hv
      funext k
      fin_cases k
      exacts [not_not.mp (show ¬(v 0 ≠ 0) from h0), h1]
  obtain ⟨t, ⟨q, ⟨hq1, hqU⟩, rfl⟩, ht⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _
    ((Projectivization.projectiveLineChart 1).isOpen_image_source_inter hU) ⟨_, p, ⟨h1, hp⟩, rfl⟩
  refine ⟨q, hqU, ?_⟩
  induction q using Projectivization.ind with
  | h v hv =>
    have hv1 : v 1 ≠ 0 := hq1
    have hz : v 0 / v 1 ≠ 0 := ht
    show v 0 ≠ 0
    exact (div_ne_zero_iff.mp hz).1

end RiemannSurfaceExamplesSanity
