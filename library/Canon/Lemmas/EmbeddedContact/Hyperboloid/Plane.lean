/-
The holomorphic plane bounded by the hyperbolic orbit of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Flow
import Canon.Lemmas.EmbeddedContact.StandardTube

/-!
# The plane of the hyperboloid form

The map `w ↦ (log S, w / (1 + S))` with `S = √(1 + ‖w‖²)` is a holomorphic plane in the
symplectisation, with one positive end at the closed orbit.  It is the zero locus of
`(ξ / √(1 + η²) - exp (-s), η)`.

## Main definitions

* `EmbeddedContact.Hyperboloid.plane`: the plane.
* `EmbeddedContact.Hyperboloid.equation`: the pair of functions cutting it out.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The root `√(1 + ‖w‖²)`. -/
def size (w : ℂ) : ℝ := Real.sqrt (1 + Complex.normSq w)

theorem size_pos (w : ℂ) : 0 < size w := by
  have := Complex.normSq_nonneg w
  exact Real.sqrt_pos.2 (by positivity)

theorem sq_size (w : ℂ) : size w ^ 2 = 1 + (w.re ^ 2 + w.im ^ 2) := by
  rw [size, Real.sq_sqrt (by linarith [Complex.normSq_nonneg w]), Complex.normSq_apply]
  ring

theorem one_le_size (w : ℂ) : 1 ≤ size w :=
  Real.one_le_sqrt.2 (by linarith [Complex.normSq_nonneg w])

theorem size_zero : size 0 = 1 := by simp [size]

theorem contDiff_size : ContDiff ℝ ∞ size := by
  have h : ContDiff ℝ ∞ fun w : ℂ => 1 + Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  exact h.sqrt fun w => by linarith [Complex.normSq_nonneg w]

/-- The point of the disc over `w`. -/
def discMap (w : ℂ) : Space3 := (1 + size w)⁻¹ • !₂[w.re, w.im, 0]

theorem discMap_two (w : ℂ) : discMap w 2 = 0 := by simp [discMap]

theorem radiusSq_discMap (w : ℂ) : radiusSq (discMap w) = (size w - 1) / (size w + 1) := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  simp [radiusSq, discMap]
  field_simp
  linear_combination (-(1 + size w)) * sq_size w

theorem one_add_radiusSq_discMap (w : ℂ) :
    1 + radiusSq (discMap w) = 2 * size w / (1 + size w) := by
  have := size_pos w
  rw [radiusSq_discMap]
  field_simp
  ring

theorem reeb_discMap_two (w : ℂ) : reeb (discMap w) 2 = 1 / size w := by
  have := size_pos w
  rw [reeb_two, one_add_radiusSq_discMap, radiusSq_discMap, discMap_two, root_zero]
  field_simp
  ring

/-- The plane in the coordinate `w`. -/
def planeFun (w : ℂ) : ℝ × Space3 := (Real.log (size w), discMap w)

theorem contDiff_planeFun : ContDiff ℝ ∞ planeFun := by
  refine (contDiff_size.log fun w => (size_pos w).ne').prodMk
    (((contDiff_const.add contDiff_size).inv fun w => by linarith [size_pos w]).smul ?_)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff
  · exact contDiff_const

/-- The differential of the plane. -/
theorem fderiv_planeFun (w v : ℂ) :
    fderiv ℝ planeFun w v = ((w.re * v.re + w.im * v.im) / size w ^ 2,
      (1 + size w)⁻¹ • !₂[v.re, v.im, 0] -
        ((w.re * v.re + w.im * v.im) / (size w * (1 + size w) ^ 2)) • !₂[w.re, w.im, 0]) := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  have h1S : (1 + size w : ℝ) ≠ 0 := by linarith
  have hre : HasDerivAt (fun t : ℝ => w.re + t * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add w.re
  have him : HasDerivAt (fun t : ℝ => w.im + t * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add w.im
  have e : ∀ t : ℝ, size (w + (t : ℂ) * v) =
      Real.sqrt (1 + ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2)) := fun t => by
    simp [size, Complex.normSq_apply, pow_two]
  have hz : size w = Real.sqrt (1 + ((w.re + 0 * v.re) ^ 2 + (w.im + 0 * v.im) ^ 2)) := by
    simpa using e 0
  have hsz : HasDerivAt (fun t : ℝ => size (w + (t : ℂ) * v))
      ((w.re * v.re + w.im * v.im) / size w) 0 := by
    refine ((((hre.pow 2).add (him.pow 2)).const_add 1).sqrt (show (1 : ℝ) +
        ((w.re + 0 * v.re) ^ 2 + (w.im + 0 * v.im) ^ 2) ≠ 0 by positivity)
      |>.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
    rw [hz]
    simp
    field_simp
  have hvec : HasDerivAt (fun t : ℝ => (!₂[w.re + t * v.re, w.im + t * v.im, 0] : Space3))
      (!₂[v.re, v.im, 0] : Space3) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[v.re, v.im, 0] : Space3)).const_add
      (!₂[w.re, w.im, 0] : Space3)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (one_smul _ _)
    ext i
    fin_cases i <;> simp
  have hl : HasDerivAt (fun t : ℝ => w + (t : ℂ) * v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add w
  have hpath : HasDerivAt (fun t : ℝ => planeFun (w + (t : ℂ) * v)) (fderiv ℝ planeFun w v) 0 :=
    ((contDiff_planeFun.differentiable (by simp) w).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have h := (hsz.log (by simp [hS.ne'])).prodMk
    (((hsz.const_add 1).inv (by simpa using h1S)).smul hvec)
  refine (hpath.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [planeFun, discMap]))).trans (Prod.ext ?_ ?_)
  · simp
    field_simp
  · ext i
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The functions cutting out the plane. -/
def equation (q : ℝ × Space3) : ℂ :=
  ⟨(1 - radiusSq q.2) / (1 + radiusSq q.2) - Real.exp (-q.1), q.2 2⟩

/-- The plane is the zero locus of the equation, each point being met once. -/
theorem planeFun_eq_iff (w : ℂ) (q : ℝ × Space3) :
    planeFun w = q ↔ equation q = 0 ∧
      w = ((1 + Real.exp q.1 : ℝ) : ℂ) * ((q.2 0 : ℂ) + (q.2 1 : ℂ) * Complex.I) := by
  constructor
  · rintro rfl
    have hS := size_pos w
    have hS0 := hS.ne'
    have hS1 : size w + 1 ≠ 0 := by linarith
    have hS2 : 1 + size w ≠ 0 := by linarith
    refine ⟨Complex.ext ?_ ?_, ?_⟩
    · simp only [equation, planeFun, one_add_radiusSq_discMap, Real.exp_neg,
        Real.exp_log hS, Complex.zero_re]
      rw [radiusSq_discMap]
      field_simp
      ring
    · simp [equation, planeFun, discMap_two]
    · apply Complex.ext <;>
        simp [planeFun, discMap, Real.exp_log hS, -Complex.ofReal_exp, -Complex.ofReal_add,
          Complex.mul_re, Complex.mul_im] <;> field_simp
  · rintro ⟨h, rfl⟩
    obtain ⟨s, p⟩ := q
    have h2 : p 2 = 0 := congrArg Complex.im h
    have h1 : (1 - radiusSq p) / (1 + radiusSq p) - Real.exp (-s) = 0 := congrArg Complex.re h
    have he := Real.exp_pos s
    have hD := one_add_radiusSq_pos p
    rw [Real.exp_neg, sub_eq_zero, inv_eq_one_div, div_eq_div_iff hD.ne' he.ne'] at h1
    set w : ℂ := ((1 + Real.exp s : ℝ) : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
    have hre : w.re = (1 + Real.exp s) * p 0 := by simp [w, -Complex.ofReal_exp]
    have him : w.im = (1 + Real.exp s) * p 1 := by simp [w, -Complex.ofReal_exp]
    have hsize : size w = Real.exp s := by
      refine (sq_eq_sq₀ (size_pos w).le he.le).1 ?_
      rw [sq_size, hre, him]
      have hu : (1 + Real.exp s) * radiusSq p = Real.exp s - 1 := by linarith
      unfold radiusSq at hu
      linear_combination (1 + Real.exp s) * hu
    refine Prod.ext ?_ ?_
    · simp [planeFun, hsize]
    · ext i
      fin_cases i <;> simp [planeFun, discMap, hsize, hre, him, h2] <;> field_simp

theorem planeFun_injective : Function.Injective planeFun := fun _ w h =>
  ((planeFun_eq_iff _ _).1 h).2.trans ((planeFun_eq_iff w _).1 rfl).2.symm

/-- The contact form on the disc. -/
theorem form_discMap (w : ℂ) (d : Space3) : form (discMap w) (fun _ => d) =
    (1 + size w) / size w ^ 2 * (w.re * d 1 - w.im * d 0) + d 2 / size w := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  have h : coeff 2 (discMap w) = 1 / size w := by
    simp [coeff, one_add_radiusSq_discMap, discMap_two, root_zero]
    rw [radiusSq_discMap]
    field_simp
    ring
  rw [form_eq, h]
  simp [coeff, one_add_radiusSq_discMap, discMap_two, root_zero]
  simp [discMap]
  field_simp
  ring

theorem normal_discMap (w : ℂ) :
    normal (discMap w) = ![-(w.im / size w), w.re / size w, 1 / size w] := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  funext i
  fin_cases i <;>
    simp [normal, coeff, scale, one_add_radiusSq_discMap, discMap_two,
      root_zero] <;> (try rw [radiusSq_discMap]) <;> (try simp [discMap]) <;> field_simp <;> ring

theorem normalNorm_discMap (w : ℂ) : normalNorm (discMap w) = 1 := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  rw [normalNorm, normal_discMap, Real.sqrt_eq_one]
  simp
  field_simp
  linear_combination -(sq_size w)

theorem scale_discMap (w : ℂ) : scale (discMap w) = (1 + size w) / size w := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  rw [scale, one_add_radiusSq_discMap]
  field_simp

/-- The plane is holomorphic: the turn of a derivative is the derivative in the turned direction,
up to the Reeb direction. -/
theorem turn_fderiv (w v : ℂ) :
    turn (discMap w) (fderiv ℝ planeFun w v).2 = (fderiv ℝ planeFun w (Complex.I * v)).2 -
      form (discMap w) (fun _ => (fderiv ℝ planeFun w (Complex.I * v)).2) • reeb (discMap w) := by
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  have h1S : (1 + size w : ℝ) ≠ 0 := by linarith
  rw [fderiv_planeFun, fderiv_planeFun]
  ext i
  fin_cases i <;>
    simp [turn, planar, normal_discMap, normalNorm_discMap, scale_discMap, form_discMap,
      reeb_discMap_two] <;>
    simp [reeb, discMap, root_zero] <;> field_simp <;> ring_nf <;>
    simp only [show size w ^ 5 = (size w ^ 2) ^ 2 * size w by ring,
      show size w ^ 4 = (size w ^ 2) ^ 2 by ring,
      show size w ^ 3 = size w ^ 2 * size w by ring, sq_size] <;> ring_nf

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The map of the once punctured sphere. -/
def sphereMap (x : OnePoint ℂ) : ℝ × Space3 := x.elim 0 planeFun

/-- The plane with its end at the orbit. -/
abbrev plane : Parametrisation Space3 where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {OnePoint.infty}
  map := sphereMap

/-- The once punctured sphere is the coordinate plane. -/
theorem mem_interior_iff {x : OnePoint ℂ} :
    x ∈ plane.interior ↔ ∃ w : ℂ, (w : OnePoint ℂ) = x := by
  show x ∈ ((({OnePoint.infty} : Finset (OnePoint ℂ)) : Set (OnePoint ℂ))ᶜ) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe w => simp

theorem coe_mem_interior (w : ℂ) : (w : OnePoint ℂ) ∈ plane.interior :=
  mem_interior_iff.2 ⟨w, rfl⟩

/-- The plane is smooth off the puncture. -/
theorem contMDiffOn_map :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ plane.map plane.interior := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
  refine (StandardTube.contMDiffAt_of_coe ?_).contMDiffWithinAt
  show ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ planeFun w
  exact contDiff_planeFun.fst.contMDiff.contMDiffAt.prodMk
    contDiff_planeFun.snd.contMDiff.contMDiffAt

theorem heightDeriv_plane (w v : ℂ) :
    plane.heightDeriv (w : OnePoint ℂ) v = (fderiv ℝ planeFun w v).1 :=
  congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
    (StandardTube.hasMFDerivAt_of_coe (g := fun z => (plane.map z).1)
      (contDiff_planeFun.differentiable (by simp) w).hasFDerivAt.fst.hasMFDerivAt).mfderiv

theorem projDeriv_plane (w v : ℂ) :
    plane.projDeriv (w : OnePoint ℂ) v = (fderiv ℝ planeFun w v).2 :=
  congrArg (fun L : ℂ →L[ℝ] Space3 => L v)
    (StandardTube.hasMFDerivAt_of_coe (g := fun z => (plane.map z).2)
      (contDiff_planeFun.differentiable (by simp) w).hasFDerivAt.snd.hasMFDerivAt).mfderiv

theorem isHolomorphicAt_plane (w : ℂ) :
    plane.IsHolomorphicAt form structureMap (w : OnePoint ℂ) := by
  intro v
  have hS := size_pos w
  have hS0 := hS.ne'
  have hS1 : size w + 1 ≠ 0 := by linarith
  have hS2 : 1 + size w ≠ 0 := by linarith
  refine ⟨?_, fun u => ?_⟩
  · rw [heightDeriv_plane, projDeriv_plane]
    show _ = -(form (discMap w) fun _ => (fderiv ℝ planeFun w v).2)
    rw [form_discMap, fderiv_planeFun, fderiv_planeFun]
    simp
    field_simp
    ring
  · rw [projDeriv_plane, projDeriv_plane]
    show Manifold.extDeriv (𝓡 3) form (discMap w)
      ![(fderiv ℝ planeFun w (Complex.I * v)).2 -
        turn (discMap w) (fderiv ℝ planeFun w v).2, u] = 0
    rw [turn_fderiv, sub_sub_cancel]
    refine (extDeriv_form _ _ u).trans ?_
    simp [triple]
    right
    ring

/-- The plane is a positive end at the orbit, covered once, at infinity. -/
theorem isEnd_plane : plane.IsEnd form OnePoint.infty 1 (range circle) 1 := by
  have e : ∀ r t : ℝ, 0 < r → sphereMap (plane.endPoint OnePoint.infty 1 (r, t)) =
      planeFun (StandardTube.polar r⁻¹ t) := fun r t hr => by
    have he : plane.endPoint OnePoint.infty 1 (r, t) =
        (StandardTube.polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (StandardTube.chartInfty_symm_polar hr t)
      show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
      congr 3
      simp
    rw [he]
    rfl
  refine ⟨one_pos, circle, 2 * Real.pi, 0, isReebOrbit_circle, rfl, ?_, fun W hW => ?_⟩
  · have hh : Tendsto (fun r : ℝ => Real.log (Real.sqrt (1 + r⁻¹ ^ 2))) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero)))
    refine (hh.comp tendsto_fst).congr' ?_
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp [planeFun, size, Complex.normSq_eq_norm_sq, StandardTube.norm_polar (inv_pos.2 hq)]
  · have hK : IsCompact (Metric.sphere (0 : Space3) 1) := isCompact_sphere 0 1
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ Metric.sphere (0 : Space3) 1,
        ((r + Real.sqrt (1 + r ^ 2))⁻¹ • y, y) ∈ W := by
      refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : ContinuousAt (fun z : ℝ × Space3 =>
          ((z.1 + Real.sqrt (1 + z.1 ^ 2))⁻¹ • z.2, z.2)) (0, y) := by
        refine ((ContinuousAt.inv₀ (f := fun z : ℝ × Space3 => z.1 + Real.sqrt (1 + z.1 ^ 2)) ?_
          (by simp)).smul continuousAt_snd).prodMk continuousAt_snd
        fun_prop
      exact hc.eventually_mem <| mem_nhdsSet_iff_forall.1 hW _ (by simp)
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with r (hr : 0 < r)
      hr' t
    rw [e r t hr]
    have hmem : circle (0 + ((1 : ℕ) : ℝ) * (2 * Real.pi) * t) ∈ Metric.sphere (0 : Space3) 1 := by
      simp [circle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hs : size (StandardTube.polar r⁻¹ t) = Real.sqrt (1 + r ^ 2) * r⁻¹ := by
      rw [size, Complex.normSq_eq_norm_sq, StandardTube.norm_polar (inv_pos.2 hr),
        show 1 + r⁻¹ ^ 2 = (1 + r ^ 2) * (r⁻¹) ^ 2 by field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.2 hr).le]
    convert hr' _ hmem using 2
    rw [planeFun, discMap, hs]
    have h0 : 0 < r + Real.sqrt (1 + r ^ 2) := by positivity
    ext i
    fin_cases i <;> simp [StandardTube.polar, circle, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul] <;> field_simp

theorem isCurve_plane : plane.IsCurve form structureMap := by
  refine ⟨inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold, contMDiffOn_map, fun x hx => ?_,
    fun x hx => ?_, ((0 : ℂ) : OnePoint ℂ), coe_mem_interior 0, fun x hx he => ?_,
    fun h _ h2 => ?_⟩
  · obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    exact isHolomorphicAt_plane w
  · obtain rfl := Finset.mem_singleton.1 hx
    exact ⟨1, _, 1, isEnd_plane⟩
  · obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    exact congrArg _ (planeFun_injective he)
  · rw [projDeriv_plane, fderiv_planeFun] at h2
    have h0 := congrArg (fun v : Space3 => v 0) h2
    have h1 := congrArg (fun v : Space3 => v 1) h2
    simp [size_zero] at h0 h1
    exact Complex.ext (by simpa using h0) (by simpa using h1)

theorem hasEnds_plane : plane.HasEnds form (Finsupp.single (range circle) 1) 0 := by
  refine ⟨fun _ => 1, fun _ => range circle, fun _ => 1, fun z hz => ?_, ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    exact isEnd_plane
  · simp
  · simp

end Sphere

end EmbeddedContact.Hyperboloid

end
