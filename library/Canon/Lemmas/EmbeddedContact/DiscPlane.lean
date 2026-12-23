/-
A contact form of three-space with a round closed orbit, and a plane with its end at that orbit.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.EmbeddedContact.StandardTube
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A plane bounded by a closed orbit

The standard form `dz + x dy - y dx` divided by `1 + (x² + y²)²` has the contact planes of the
standard form, and the unit circle of the plane `z = 0` is one of its closed orbits.  The plane
`w ↦ (log (1 + ‖w‖²), w / √(1 + ‖w‖²))` in the line times three-space has its only end at that
orbit; it fills the locus `z = 0`, `x² + y² = 1 - exp (-s)`.

## Main definitions

* `EmbeddedContact.DiscPlane.form`: the form.
* `EmbeddedContact.DiscPlane.orbit`: the closed orbit.
* `EmbeddedContact.DiscPlane.plane`: the plane.
* `EmbeddedContact.DiscPlane.equation`: the pair of functions cutting out the plane.
* `EmbeddedContact.DiscPlane.pushField`: the section `(1, 0, y)` of the contact planes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.DiscPlane

/-- The conformal factor. -/
def weight (u : ℝ) : ℝ := 1 / (1 + u ^ 2)

/-- The derivative of the conformal factor. -/
def weight' (u : ℝ) : ℝ := -(2 * u) / (1 + u ^ 2) ^ 2

theorem weight_pos (u : ℝ) : 0 < weight u := by
  unfold weight
  positivity

theorem hasDerivAt_weight (u : ℝ) : HasDerivAt weight (weight' u) u := by
  refine (((hasDerivAt_pow 2 u).const_add 1).inv (by positivity)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => one_div _) |>.congr_deriv ?_
  simp [weight']

/-- The form `(dz + x dy - y dx) / (1 + (x² + y²)²)`. -/
def form : (x : Space3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  radialForm weight weight

theorem form_eq (p v : Space3) :
    form p (fun _ => v) =
      weight (p 0 ^ 2 + p 1 ^ 2) * (-p 1 * v 0 + p 0 * v 1 + v 2) := by
  have h : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
  rw [form, h]
  refine (form_apply _ p v).trans ?_
  simp [radialCoeff]
  ring

/-- The contact planes are those of the standard form. -/
theorem form_eq_zero_iff (p v : Space3) :
    form p (fun _ => v) = 0 ↔ v 2 = p 1 * v 0 - p 0 * v 1 := by
  rw [form_eq, mul_eq_zero, or_iff_right (weight_pos _).ne']
  constructor <;> intro h <;> linarith

theorem extDeriv_form (p u v : Space3) :
    Manifold.extDeriv (𝓡 3) form p ![u, v] =
      2 * (weight (p 0 ^ 2 + p 1 ^ 2) + weight' (p 0 ^ 2 + p 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2)) *
          (u 0 * v 1 - u 1 * v 0) +
        2 * weight' (p 0 ^ 2 + p 1 ^ 2) *
          (p 0 * (u 0 * v 2 - u 2 * v 0) + p 1 * (u 1 * v 2 - u 2 * v 1)) :=
  extDeriv_radialForm p u v (hasDerivAt_weight _) (hasDerivAt_weight _)

/-- On the contact planes the area of the form is a positive multiple of that of the `xy`-plane. -/
theorem extDeriv_form_plane (p u v : Space3) (hu : u 2 = p 1 * u 0 - p 0 * u 1)
    (hv : v 2 = p 1 * v 0 - p 0 * v 1) :
    Manifold.extDeriv (𝓡 3) form p ![u, v] =
      2 * weight (p 0 ^ 2 + p 1 ^ 2) * (u 0 * v 1 - u 1 * v 0) := by
  rw [extDeriv_form, hu, hv]
  ring

theorem wedge_form (p u v w : Space3) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
        (Manifold.extDeriv (𝓡 3) form) p ![u, v, w] =
      2 * weight (p 0 ^ 2 + p 1 ^ 2) ^ 2 * (u 0 * (v 1 * w 2 - v 2 * w 1) -
        u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)) :=
  (wedge_radialForm p u v w (hasDerivAt_weight _) (hasDerivAt_weight _)).trans (by ring)

/-- The unit circle of the plane `z = 0`, run round at speed `2`. -/
def orbit (t : ℝ) : Space3 := !₂[Real.cos (2 * t), Real.sin (2 * t), 0]

theorem sq_orbit (t : ℝ) : orbit t 0 ^ 2 + orbit t 1 ^ 2 = 1 := by simp [orbit]

theorem hasDerivAt_orbit (t : ℝ) :
    HasDerivAt orbit (!₂[-(2 * Real.sin (2 * t)), 2 * Real.cos (2 * t), 0] : Space3) t := by
  have hd := (hasDerivAt_id t).const_mul (2 : ℝ)
  have h := (hd.cos.smul_const (!₂[1, 0, 0] : Space3)).add
    (hd.sin.smul_const (!₂[0, 1, 0] : Space3))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · ext i
    fin_cases i <;> simp [orbit]
  · ext i
    fin_cases i <;> simp <;> ring

theorem isReebOrbit_orbit : IsReebOrbit form orbit Real.pi := by
  refine ⟨Real.pi_pos, ⟨fun t => (hasDerivAt_orbit t).differentiableAt.mdifferentiableAt,
    fun t => ?_⟩, fun t => ?_, fun a ha b hb h => ?_⟩
  · rw [show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) orbit t (1 : ℝ) : Space3) =
        !₂[-(2 * Real.sin (2 * t)), 2 * Real.cos (2 * t), 0] from
      (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1)
        (hasDerivAt_orbit t).hasFDerivAt.hasMFDerivAt.mfderiv).trans (one_smul ℝ _)]
    have hu := sq_orbit t
    refine ⟨(form_eq _ _).trans ?_, fun w => (extDeriv_form _ _ w).trans ?_⟩
    · rw [hu]
      simp [orbit, weight]
      linear_combination Real.sin_sq_add_cos_sq (2 * t)
    · rw [hu]
      simp [orbit, weight, weight']
      ring
  · ext i
    fin_cases i <;> simp [orbit, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hc : Real.cos (2 * a) = Real.cos (2 * b) := by
      simpa [orbit] using congrArg (fun v : Space3 => v 0) h
    have hs : Real.sin (2 * a) = Real.sin (2 * b) := by
      simpa [orbit] using congrArg (fun v : Space3 => v 1) h
    have hang : ((2 * a : ℝ) : Real.Angle) = ((2 * b : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj hc hs
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hπ := Real.pi_pos
    have h1 : (n : ℝ) < 1 := by nlinarith [ha.2, hb.1]
    have h2 : (-1 : ℝ) < n := by nlinarith [ha.1, hb.2]
    have h0 : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst h0
    simp at hn
    linarith

/-- The factor `1 / √(1 + ‖w‖²)`. -/
def shrink (w : ℂ) : ℝ := (Real.sqrt (1 + Complex.normSq w))⁻¹

theorem shrink_pos (w : ℂ) : 0 < shrink w := by
  have := Complex.normSq_nonneg w
  unfold shrink
  positivity

theorem shrink_sq (w : ℂ) : shrink w ^ 2 * (1 + Complex.normSq w) = 1 := by
  have := Complex.normSq_nonneg w
  rw [shrink, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The point `(re w, im w, 0) / √(1 + ‖w‖²)` of the open disc. -/
def discMap (w : ℂ) : Space3 := shrink w • !₂[w.re, w.im, 0]

/-- The height `log (1 + ‖w‖²)`. -/
def height (w : ℂ) : ℝ := Real.log (1 + Complex.normSq w)

theorem exp_neg_height (w : ℂ) : Real.exp (-height w) = shrink w ^ 2 := by
  have := Complex.normSq_nonneg w
  rw [height, ← Real.log_inv, Real.exp_log (by positivity), shrink, inv_pow,
    Real.sq_sqrt (by positivity)]

theorem sq_discMap (w : ℂ) : discMap w 0 ^ 2 + discMap w 1 ^ 2 = 1 - Real.exp (-height w) := by
  rw [exp_neg_height]
  have h := shrink_sq w
  rw [Complex.normSq_apply] at h
  simp [discMap]
  linear_combination h

/-- The plane in the coordinate `w`. -/
def planeFun (w : ℂ) : ℝ × Space3 := (height w, discMap w)

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  have h : ContDiff ℝ ∞ fun w : ℂ => 1 + Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hne : ∀ w : ℂ, 0 < 1 + Complex.normSq w := fun w => by
    linarith [Complex.normSq_nonneg w]
  exact (h.sqrt fun w => (hne w).ne').inv fun w => (Real.sqrt_pos.2 (hne w)).ne'

theorem contDiff_planeFun : ContDiff ℝ ∞ planeFun := by
  have h : ContDiff ℝ ∞ fun w : ℂ => 1 + Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  refine (h.log fun w => by linarith [Complex.normSq_nonneg w]).prodMk (contDiff_shrink.smul ?_)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff
  · exact contDiff_const

/-- The first differential of the plane: the partial derivatives at `w`. -/
theorem fderiv_planeFun (w : ℂ) :
    fderiv ℝ planeFun w 1 = (2 * w.re * shrink w ^ 2,
        !₂[shrink w - w.re ^ 2 * shrink w ^ 3, -(w.re * w.im * shrink w ^ 3), 0]) ∧
    fderiv ℝ planeFun w Complex.I = (2 * w.im * shrink w ^ 2,
        !₂[-(w.re * w.im * shrink w ^ 3), shrink w - w.im ^ 2 * shrink w ^ 3, 0]) := by
  have hn := Complex.normSq_nonneg w
  have key : ∀ v : ℂ, HasDerivAt (fun t : ℝ => planeFun (w + (t : ℂ) * v))
      ((2 * (w.re * v.re + w.im * v.im) * shrink w ^ 2,
        shrink w • !₂[v.re, v.im, 0] +
          (-(w.re * v.re + w.im * v.im) * shrink w ^ 3) • !₂[w.re, w.im, 0]) : ℝ × Space3) 0 := by
    intro v
    have hre : HasDerivAt (fun t : ℝ => w.re + t * v.re) v.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add w.re
    have him : HasDerivAt (fun t : ℝ => w.im + t * v.im) v.im 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add w.im
    have hsq : HasDerivAt
        (fun t : ℝ => 1 + ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2))
        (2 * (w.re * v.re + w.im * v.im)) 0 :=
      (((hre.pow 2).add (him.pow 2)).const_add 1).congr_deriv (by simp; ring)
    have hne : (0 : ℝ) < 1 + ((w.re + 0 * v.re) ^ 2 + (w.im + 0 * v.im) ^ 2) := by positivity
    have hvec : HasDerivAt (fun t : ℝ => (!₂[w.re + t * v.re, w.im + t * v.im, 0] : Space3))
        (!₂[v.re, v.im, 0] : Space3) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[v.re, v.im, 0] : Space3)).const_add
        (!₂[w.re, w.im, 0] : Space3)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (one_smul _ _)
      ext i
      fin_cases i <;> simp
    have h := (hsq.log hne.ne').prodMk (((hsq.sqrt hne.ne').inv
      (Real.sqrt_pos.2 hne).ne').smul hvec)
    have e : ∀ t : ℝ, planeFun (w + (t : ℂ) * v) =
        (Real.log (1 + ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2)),
          (Real.sqrt (1 + ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2)))⁻¹ •
            (!₂[w.re + t * v.re, w.im + t * v.im, 0] : Space3)) := fun t => by
      simp [planeFun, height, discMap, shrink, Complex.normSq_apply, pow_two]
    have hN : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      simp [Complex.normSq_apply, pow_two]
    refine (h.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
    simp only [Pi.inv_apply, zero_mul, add_zero]
    have hs := Real.sq_sqrt (show 0 ≤ 1 + Complex.normSq w by positivity)
    have hs0 := (Real.sqrt_pos.2 (show 0 < 1 + Complex.normSq w by positivity)).ne'
    refine Prod.ext ?_ ?_
    · simp only [shrink, inv_pow, hs]
      rw [hN]
      ring
    · ext i
      fin_cases i <;> simp [shrink] <;> rw [hN] <;> field_simp <;> ring
  have hd := (contDiff_planeFun.differentiable (by simp) w).hasFDerivAt
  have hv : ∀ v : ℂ, HasDerivAt (fun t : ℝ => planeFun (w + (t : ℂ) * v))
      (fderiv ℝ planeFun w v) 0 := fun v => by
    have hl : HasDerivAt (fun t : ℝ => w + (t : ℂ) * v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v).const_add w
    exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  refine ⟨((hv 1).unique (key 1)).trans (Prod.ext (by simp) ?_),
    ((hv Complex.I).unique (key Complex.I)).trans (Prod.ext (by simp) ?_)⟩ <;>
  · ext i
    fin_cases i <;> simp <;> ring

/-- The field `(1, 0, y)` of the contact planes. -/
def pushField : Space3 → Space3 := fun p => !₂[1, 0, p 1]

theorem contDiff_pushField : ContDiff ℝ ∞ pushField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff

theorem form_pushField (p : Space3) : form p (fun _ => pushField p) = 0 :=
  (form_eq_zero_iff _ _).2 (by simp [pushField])

/-- The functions cutting out the plane: `x² + y² - 1 + exp (-s)` and `z`. -/
def equation (q : ℝ × Space3) : ℂ :=
  ⟨q.2 0 ^ 2 + q.2 1 ^ 2 - 1 + Real.exp (-q.1), q.2 2⟩

/-- The differential of the equation at the point of the plane over `w`. -/
def equationDeriv (w : ℂ) : ℝ × Space3 →L[ℝ] ℂ :=
  ((2 * discMap w 0) • ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)) +
    (2 * discMap w 1) • ((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)) +
    (-(shrink w ^ 2)) • ContinuousLinearMap.fst ℝ ℝ Space3).smulRight (1 : ℂ) +
  ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).smulRight Complex.I

theorem equationDeriv_apply (w : ℂ) (v : ℝ × Space3) :
    equationDeriv w v = ⟨2 * discMap w 0 * v.2 0 + 2 * discMap w 1 * v.2 1 -
      shrink w ^ 2 * v.1, v.2 2⟩ := by
  apply Complex.ext <;> simp [equationDeriv, pow_two]
  ring

theorem hasFDerivAt_equation (w : ℂ) :
    HasFDerivAt equation (equationDeriv w) (planeFun w) := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun q : ℝ × Space3 => q.2 i)
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space3))
      (planeFun w) := fun i =>
    ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)).hasFDerivAt
  have he : HasFDerivAt (fun q : ℝ × Space3 => Real.exp (-q.1))
      (Real.exp (-(planeFun w).1) • -ContinuousLinearMap.fst ℝ ℝ Space3) (planeFun w) :=
    ((ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt (x := planeFun w)).neg.exp
  have hre := ((((hc 0).pow 2).fun_add ((hc 1).pow 2)).sub_const 1).fun_add he
  have h := (hre.smul_const (1 : ℂ)).fun_add ((hc 2).smul_const Complex.I)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · apply Complex.ext <;> simp [equation, pow_two, -Complex.ofReal_exp]
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [equationDeriv_apply]
    apply Complex.ext <;> simp [planeFun, exp_neg_height, pow_two]
    ring

/-- The plane is the zero locus of the equation, each point being met once. -/
theorem planeFun_eq_iff (w : ℂ) (q : ℝ × Space3) :
    planeFun w = q ↔ equation q = 0 ∧
      w = (Real.exp (q.1 / 2) : ℂ) * ((q.2 0 : ℂ) + (q.2 1 : ℂ) * Complex.I) := by
  have hinv : ∀ v : ℂ, Real.exp (height v / 2) * shrink v = 1 := fun v => by
    have h := exp_neg_height v
    have h2 : (Real.exp (height v / 2) * shrink v) ^ 2 = 1 := by
      rw [mul_pow, ← h, pow_two, ← Real.exp_add, ← Real.exp_add]
      simp
    exact (sq_eq_one_iff.1 h2).resolve_right
      (by nlinarith [mul_pos (Real.exp_pos (height v / 2)) (shrink_pos v)])
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have h := sq_discMap w
      exact Complex.ext (show _ = (0 : ℝ) by simp only [equation, planeFun]; linarith)
        (show _ = (0 : ℝ) by simp [equation, planeFun, discMap])
    · have h := hinv w
      apply Complex.ext <;> simp [planeFun, discMap, -Complex.ofReal_exp, ← mul_assoc, h]
  · rintro ⟨h, rfl⟩
    have hz : q.2 2 = 0 := by
      simpa [equation, -Complex.ofReal_exp] using congrArg Complex.im h
    have hr : q.2 0 ^ 2 + q.2 1 ^ 2 - 1 + Real.exp (-q.1) = 0 := by
      simpa [equation, -Complex.ofReal_exp] using congrArg Complex.re h
    have hn : 1 + Complex.normSq
        ((Real.exp (q.1 / 2) : ℂ) * ((q.2 0 : ℂ) + (q.2 1 : ℂ) * Complex.I)) = Real.exp q.1 := by
      rw [map_mul, Complex.normSq_ofReal, Complex.normSq_add_mul_I, ← Real.exp_add, add_halves]
      have hm : Real.exp q.1 * Real.exp (-q.1) = 1 := by rw [← Real.exp_add]; simp
      linear_combination Real.exp q.1 * hr - hm
    have hs : shrink ((Real.exp (q.1 / 2) : ℂ) * ((q.2 0 : ℂ) + (q.2 1 : ℂ) * Complex.I)) =
        (Real.exp (q.1 / 2))⁻¹ := by
      rw [shrink, hn, ← Real.exp_half]
    refine Prod.ext ?_ ?_
    · simp only [planeFun, height, hn, Real.log_exp]
    · simp only [planeFun, discMap, hs]
      ext i
      fin_cases i <;> simp [-Complex.ofReal_exp, hz]

theorem planeFun_injective : Function.Injective planeFun := fun _ w h =>
  ((planeFun_eq_iff _ _).1 h).2.trans ((planeFun_eq_iff w _).1 rfl).2.symm

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The map of the once punctured sphere. -/
def planeMap (x : OnePoint ℂ) : ℝ × Space3 := x.elim 0 planeFun

/-- The plane with its end at the orbit. -/
abbrev plane : Parametrisation Space3 where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {OnePoint.infty}
  map := planeMap

/-- The once punctured sphere is the coordinate plane. -/
theorem mem_interior_iff {x : OnePoint ℂ} : x ∈ plane.interior ↔ ∃ w : ℂ, (w : OnePoint ℂ) = x := by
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

/-- The plane is a positive end at the orbit, covered once, at infinity. -/
theorem isEnd_plane : plane.IsEnd form OnePoint.infty 1 (range orbit) 1 := by
  have e : ∀ r t : ℝ, 0 < r → planeMap (plane.endPoint OnePoint.infty 1 (r, t)) =
      planeFun (StandardTube.polar r⁻¹ t) := fun r t hr => by
    have he : plane.endPoint OnePoint.infty 1 (r, t) =
        (StandardTube.polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (StandardTube.chartInfty_symm_polar hr t)
      show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
      congr 3
      simp
    rw [he]
    rfl
  refine ⟨one_pos, orbit, Real.pi, 0, isReebOrbit_orbit, rfl, ?_, fun W hW => ?_⟩
  · have hh : Tendsto (fun r : ℝ => Real.log (1 + r⁻¹ ^ 2)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero))
    refine (hh.comp tendsto_fst).congr' ?_
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp [planeFun, height, Complex.normSq_eq_norm_sq,
      StandardTube.norm_polar (inv_pos.2 hq)]
  · have hK : IsCompact (Metric.sphere (0 : Space3) 1) := isCompact_sphere 0 1
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ Metric.sphere (0 : Space3) 1,
        ((Real.sqrt (1 + r ^ 2))⁻¹ • y, y) ∈ W := by
      refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : ContinuousAt (fun z : ℝ × Space3 => ((Real.sqrt (1 + z.1 ^ 2))⁻¹ • z.2, z.2))
          (0, y) := by
        refine ((ContinuousAt.inv₀ (f := fun z : ℝ × Space3 => Real.sqrt (1 + z.1 ^ 2)) ?_
          (by simp)).smul continuousAt_snd).prodMk continuousAt_snd
        fun_prop
      exact hc.eventually_mem <| mem_nhdsSet_iff_forall.1 hW _ (by simp)
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with r (hr : 0 < r)
      hr' t
    rw [e r t hr]
    have hmem : orbit (0 + ((1 : ℕ) : ℝ) * Real.pi * t) ∈ Metric.sphere (0 : Space3) 1 := by
      simp [orbit, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hs : shrink (StandardTube.polar r⁻¹ t) = r * (Real.sqrt (1 + r ^ 2))⁻¹ := by
      rw [shrink, Complex.normSq_eq_norm_sq, StandardTube.norm_polar (inv_pos.2 hr),
        show 1 + r⁻¹ ^ 2 = (1 + r ^ 2) * (r⁻¹) ^ 2 by field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.2 hr).le, mul_inv, inv_inv]
      ring
    convert hr' _ hmem using 2
    rw [planeFun, discMap, hs]
    ext i
    fin_cases i <;> simp [StandardTube.polar, orbit, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul] <;> field_simp

end Sphere

end EmbeddedContact.DiscPlane

end
