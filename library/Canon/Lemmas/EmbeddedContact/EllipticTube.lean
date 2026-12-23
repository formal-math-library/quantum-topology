/-
A solid torus whose core is a nondegenerate elliptic Reeb orbit.
-/
import Canon.Manifold3.ReebOrbit
import Canon.EmbeddedContact.Current
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The elliptic tube

With `s = x² + y²`, `u = s - 1`, `ρ² = u² + z²` and `θ` the angle about the vertical axis, the
form `α = (1 - c ρ²) dθ + u dz - z du` on the solid torus `ρ < 1` has as Reeb field the field
with `θ' = 1` and `(u + i z)' = c i (u + i z)`.  Its flow rotates the two circles at the speeds
`1` and `c`, so the core is a closed orbit of period `2π` with linearised return map the rotation
by `2π c`.

## Main definitions and results

* `EmbeddedContact.EllipticTube.tube`, `form`, `structureMap`, `flow`, `core`.
* `isCompatibleStructure_form`, `isReebFlow_flow`, `isReebOrbit_core`, `flowDifferential_core`.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.EllipticTube

/-- The square of the distance from the vertical axis. -/
def sq (p : Space3) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- The solid torus `(s - 1)² + z² < 1`. -/
def tube : Opens Space3 :=
  ⟨{p | (sq p - 1) ^ 2 + p 2 ^ 2 < 1}, isOpen_lt (by unfold sq; fun_prop) continuous_const⟩

theorem sq_pos (p : tube) : 0 < sq p.1 := by
  have h : (sq p.1 - 1) ^ 2 + p.1 2 ^ 2 < 1 := p.2
  nlinarith [sq_nonneg (p.1 2)]

/-- The coefficient `1 - c ρ²`. -/
def weight (c : ℝ) (p : Space3) : ℝ := 1 - c * ((sq p - 1) ^ 2 + p 2 ^ 2)

/-- The coefficients of `(1 - c ρ²) dθ + u dz - z du` in `dx`, `dy`, `dz`. -/
def coeff (c : ℝ) : Fin 3 → Space3 → ℝ :=
  ![fun p => -(weight c p * p 1) / sq p - 2 * p 2 * p 0,
    fun p => weight c p * p 0 / sq p - 2 * p 2 * p 1,
    fun p => sq p - 1]

/-- The form on three-space; it is meant off the axis. -/
def ambientForm (c : ℝ) : (p : Space3) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold3.RadialForm.form (coeff c)

/-- The contact form `(1 - c ρ²) dθ + u dz - z du` of the tube. -/
def form (c : ℝ) : (p : tube) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) (𝓡 3) (Subtype.val : tube → Space3) (ambientForm c)

theorem form_eq (c : ℝ) (p : tube) (v : Space3) :
    form c p (fun _ => v) = weight c p.1 * (p.1 0 * v 1 - p.1 1 * v 0) / sq p.1 +
      (sq p.1 - 1) * v 2 - p.1 2 * (2 * (p.1 0 * v 0 + p.1 1 * v 1)) := by
  have h : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
  rw [form, Manifold.pullback_subtypeVal_apply, h]
  refine (form_apply _ p.1 v).trans ?_
  simp [coeff]
  ring

theorem extDeriv_form (c : ℝ) (p : tube) (a b : Space3) :
    Manifold.extDeriv (𝓡 3) (form c) p ![a, b] =
      -2 * c *
        (((sq p.1 - 1) * (2 * (p.1 0 * a 0 + p.1 1 * a 1)) + p.1 2 * a 2) *
            ((p.1 0 * b 1 - p.1 1 * b 0) / sq p.1) -
          ((sq p.1 - 1) * (2 * (p.1 0 * b 0 + p.1 1 * b 1)) + p.1 2 * b 2) *
            ((p.1 0 * a 1 - p.1 1 * a 0) / sq p.1)) +
        2 * (2 * (p.1 0 * a 0 + p.1 1 * a 1) * b 2 - a 2 * (2 * (p.1 0 * b 0 + p.1 1 * b 1))) := by
  obtain ⟨q, hq⟩ := p
  have hs : sq q ≠ 0 := (sq_pos ⟨q, hq⟩).ne'
  let x : Fin 3 → Space3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hx : ∀ i : Fin 3, HasFDerivAt (fun y : Space3 => y i) (x i) q := fun i =>
    (x i).hasFDerivAt
  have hS := ((hx 0).pow 2).fun_add ((hx 1).pow 2)
  have hW := (((hS.sub_const 1).pow 2).fun_add ((hx 2).pow 2)).const_mul c |>.const_sub 1
  have hval : ∀ v : Space3, HasFDerivAt
      (fun y : Space3 => Manifold3.RadialForm.form (coeff c) y ![v]) _ q := fun v =>
    (((hW.mul (((hx 0).mul_const (v 1)).fun_sub ((hx 1).mul_const (v 0)))).mul
        ((hasDerivAt_inv hs).comp_hasFDerivAt q hS)).fun_add
      (((hS.sub_const 1).mul_const (v 2)).fun_sub
        ((hx 2).mul ((((hx 0).mul_const (v 0)).fun_add
          ((hx 1).mul_const (v 1))).const_mul 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by
        refine (form_apply _ y v).trans ?_
        simp [coeff, weight, sq]
        ring)
  have hd : DifferentiableAt ℝ (Manifold3.RadialForm.form (coeff c)) q := by
    show DifferentiableAt ℝ (fun y : Space3 => ∑ i, coeff c i y • dx i) q
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.smul_const ?_ _
    fin_cases i <;> simp only [coeff, weight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> unfold sq at * <;>
      fun_prop (disch := assumption)
  have h1 : Manifold.extDeriv (𝓡 3) (form c) ⟨q, hq⟩ ![a, b] =
      (show Space3 [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 3) (ambientForm c) q) ![a, b] :=
    congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![a, b])
      ((Manifold.formInChartB_pullback_subtypeVal_eventuallyEq (I := 𝓡 3) tube (ambientForm c)
        ⟨q, hq⟩).extDerivWithin_eq_of_mem (mem_range_self _))
  rw [h1]
  refine (Manifold.extDeriv_oneForm_apply hd a b).trans ?_
  rw [(hval b).fderiv, (hval a).fderiv]
  simp [x, sq, smul_eq_mul]
  unfold sq at hs
  field_simp
  ring

/-- The Reeb vector of the tube at `p`. -/
def reebField (c : ℝ) (p : Space3) : Space3 :=
  !₂[-p 1 - c * p 2 * p 0 / (2 * sq p), p 0 - c * p 2 * p 1 / (2 * sq p), c * (sq p - 1)]

theorem isReebVector_reebField (c : ℝ) (p : tube) :
    Manifold3.IsReebVector (form c) p (reebField c p.1) := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  refine ⟨(form_eq c p _).trans ?_, fun w => (extDeriv_form c p _ w).trans ?_⟩ <;>
    simp [reebField, weight] <;> unfold sq at * <;> field_simp <;> ring

/-- The vector of `ker α` at `p` over `∂/∂u`. -/
def frameU (c : ℝ) (p : Space3) : Space3 :=
  (2 * sq p)⁻¹ • (p 0 • (!₂[1, 0, 0] : Space3) + p 1 • (!₂[0, 1, 0] : Space3)) +
    p 2 • reebField c p

/-- The vector of `ker α` at `p` over `∂/∂z`. -/
def frameZ (c : ℝ) (p : Space3) : Space3 :=
  (!₂[0, 0, 1] : Space3) - (sq p - 1) • reebField c p

/-- The almost complex structure turning `frameU` to `frameZ`, zero on the Reeb vector. -/
def structureMap (c : ℝ) (p : tube) : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p :=
  let dθ : Space3 →L[ℝ] ℝ :=
    (sq p.1)⁻¹ • (p.1 0 • EuclideanSpace.proj (1 : Fin 3) - p.1 1 • EuclideanSpace.proj (0 : Fin 3))
  let du : Space3 →L[ℝ] ℝ :=
    (2 * p.1 0) • EuclideanSpace.proj (0 : Fin 3) + (2 * p.1 1) • EuclideanSpace.proj (1 : Fin 3)
  let dz : Space3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  show Space3 →L[ℝ] Space3 from
    (du + (c * p.1 2) • dθ).smulRight (frameZ c p.1) -
      (dz - (c * (sq p.1 - 1)) • dθ).smulRight (frameU c p.1)

/-- The angle turned by the flow in the pair `(u, z)`. -/
def uAt (c t : ℝ) (p : Space3) : ℝ := Real.cos (c * t) * (sq p - 1) - Real.sin (c * t) * p 2

/-- The height after the time `t`. -/
def zAt (c t : ℝ) (p : Space3) : ℝ := Real.sin (c * t) * (sq p - 1) + Real.cos (c * t) * p 2

/-- The factor by which the distance from the axis changes. -/
def scaleAt (c t : ℝ) (p : Space3) : ℝ := Real.sqrt ((1 + uAt c t p) / sq p)

/-- The flow on three-space; it is meant on the tube. -/
def ambientFlow (c t : ℝ) (p : Space3) : Space3 :=
  (scaleAt c t p * (Real.cos t * p 0 - Real.sin t * p 1)) • (!₂[1, 0, 0] : Space3) +
    (scaleAt c t p * (Real.sin t * p 0 + Real.cos t * p 1)) • (!₂[0, 1, 0] : Space3) +
    zAt c t p • (!₂[0, 0, 1] : Space3)

theorem uAt_sq_add_zAt_sq (c t : ℝ) (p : Space3) :
    uAt c t p ^ 2 + zAt c t p ^ 2 = (sq p - 1) ^ 2 + p 2 ^ 2 := by
  rw [uAt, zAt]
  linear_combination ((sq p - 1) ^ 2 + p 2 ^ 2) * Real.sin_sq_add_cos_sq (c * t)

theorem one_add_uAt_pos (c t : ℝ) (p : tube) : 0 < 1 + uAt c t p.1 := by
  have h : (sq p.1 - 1) ^ 2 + p.1 2 ^ 2 < 1 := p.2
  nlinarith [uAt_sq_add_zAt_sq c t p.1, sq_nonneg (zAt c t p.1)]

theorem scaleAt_sq (c t : ℝ) (p : tube) :
    scaleAt c t p.1 ^ 2 * sq p.1 = 1 + uAt c t p.1 := by
  rw [scaleAt, Real.sq_sqrt (div_pos (one_add_uAt_pos c t p) (sq_pos p)).le,
    div_mul_cancel₀ _ (sq_pos p).ne']

theorem scaleAt_pos (c t : ℝ) (p : tube) : 0 < scaleAt c t p.1 :=
  Real.sqrt_pos.2 (div_pos (one_add_uAt_pos c t p) (sq_pos p))

theorem sq_ambientFlow (c t : ℝ) (p : tube) :
    sq (ambientFlow c t p.1) = 1 + uAt c t p.1 := by
  rw [← scaleAt_sq c t p]
  simp [sq, ambientFlow]
  linear_combination scaleAt c t p.1 ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2) * Real.sin_sq_add_cos_sq t

theorem ambientFlow_mem (c t : ℝ) (p : tube) : ambientFlow c t p.1 ∈ tube := by
  show (sq (ambientFlow c t p.1) - 1) ^ 2 + ambientFlow c t p.1 2 ^ 2 < 1
  rw [sq_ambientFlow, show ambientFlow c t p.1 2 = zAt c t p.1 by simp [ambientFlow],
    add_sub_cancel_left, uAt_sq_add_zAt_sq]
  exact p.2

/-- The Reeb flow of the tube. -/
def flow (c t : ℝ) (p : tube) : tube := ⟨ambientFlow c t p.1, ambientFlow_mem c t p⟩

/-- The point `(1, 0, 0)` of the core. -/
def corePoint : tube := ⟨!₂[1, 0, 0], by show _ < (1 : ℝ); simp [sq]⟩

/-- The core, run round at unit speed. -/
def core (c t : ℝ) : tube := flow c t corePoint

theorem core_coe (c t : ℝ) : (core c t : Space3) = !₂[Real.cos t, Real.sin t, 0] := by
  ext i
  fin_cases i <;> simp [core, flow, corePoint, ambientFlow, scaleAt, uAt, zAt, sq]

theorem flow_zero (c : ℝ) (p : tube) : flow c 0 p = p := by
  refine Subtype.ext ?_
  have hk : scaleAt c 0 p.1 = 1 := by
    simp [scaleAt, uAt, div_self (sq_pos p).ne']
  ext i
  fin_cases i <;> simp [flow, ambientFlow, hk, zAt]

theorem uAt_hasDerivAt (c t : ℝ) (p : Space3) :
    HasDerivAt (fun r => uAt c r p) (-c * zAt c t p) t := by
  have := (((hasDerivAt_id t).const_mul c).cos.mul_const (sq p - 1)).fun_sub
    (((hasDerivAt_id t).const_mul c).sin.mul_const (p 2))
  refine this.congr_deriv ?_
  simp [zAt]
  ring

theorem zAt_hasDerivAt (c t : ℝ) (p : Space3) :
    HasDerivAt (fun r => zAt c r p) (c * uAt c t p) t := by
  have := (((hasDerivAt_id t).const_mul c).sin.mul_const (sq p - 1)).fun_add
    (((hasDerivAt_id t).const_mul c).cos.mul_const (p 2))
  refine this.congr_deriv ?_
  simp [uAt]
  ring

theorem ambientFlow_hasDerivAt (c t : ℝ) (p : tube) :
    HasDerivAt (fun r => ambientFlow c r p.1) (reebField c (ambientFlow c t p.1)) t := by
  have hk := ((((uAt_hasDerivAt c t p.1).const_add 1).div_const (sq p.1)).sqrt
    (div_pos (one_add_uAt_pos c t p) (sq_pos p)).ne')
  have hx := hk.fun_mul (((hasDerivAt_id t).cos.mul_const (p.1 0)).fun_sub
    ((hasDerivAt_id t).sin.mul_const (p.1 1)))
  have hy := hk.fun_mul (((hasDerivAt_id t).sin.mul_const (p.1 0)).fun_add
    ((hasDerivAt_id t).cos.mul_const (p.1 1)))
  have := ((hx.smul_const (!₂[1, 0, 0] : Space3)).fun_add
    (hy.smul_const (!₂[0, 1, 0] : Space3))).fun_add
      ((zAt_hasDerivAt c t p.1).smul_const (!₂[0, 0, 1] : Space3))
  refine this.congr_deriv ?_
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  have hu : (1 + uAt c t p.1) ≠ 0 := (one_add_uAt_pos c t p).ne'
  have hk0 : scaleAt c t p.1 ≠ 0 := (scaleAt_pos c t p).ne'
  have hk2 := scaleAt_sq c t p
  have he : Real.sqrt ((1 + uAt c t p.1) / sq p.1) = scaleAt c t p.1 := rfl
  ext i
  fin_cases i <;> simp [reebField, sq_ambientFlow, he] <;> simp [ambientFlow] <;>
    field_simp
  · linear_combination
      c * zAt c t p.1 * (Real.cos t * p.1 0 - Real.sin t * p.1 1) * hk2
  · linear_combination
      c * zAt c t p.1 * (Real.sin t * p.1 0 + Real.cos t * p.1 1) * hk2

theorem contDiffAt_sq (p : Space3) : ContDiffAt ℝ ∞ sq p := by
  unfold sq
  fun_prop

theorem contDiffAt_ambientFlow (c : ℝ) (q : ℝ × Space3) (hq : q.2 ∈ tube) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => ambientFlow c r.1 r.2) q := by
  have hs : sq q.2 ≠ 0 := (sq_pos ⟨q.2, hq⟩).ne'
  have hu : (1 + uAt c q.1 q.2) / sq q.2 ≠ 0 :=
    (div_pos (one_add_uAt_pos c q.1 ⟨q.2, hq⟩) (sq_pos ⟨q.2, hq⟩)).ne'
  have h2 : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => r.2 i) q := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.contDiffAt.comp q contDiffAt_snd
  have hsq : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => sq r.2) q :=
    (contDiffAt_sq q.2).comp q contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => Real.cos (c * r.1)) q := by fun_prop
  have hs' : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => Real.sin (c * r.1)) q := by fun_prop
  have hU : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => uAt c r.1 r.2) q :=
    (hc.mul (hsq.sub contDiffAt_const)).sub (hs'.mul (h2 2))
  have hk : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => scaleAt c r.1 r.2) q :=
    (((contDiffAt_const (c := (1 : ℝ))).add hU).div hsq hs).sqrt hu
  have hc1 : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => Real.cos r.1) q := by fun_prop
  have hs1 : ContDiffAt ℝ ∞ (fun r : ℝ × Space3 => Real.sin r.1) q := by fun_prop
  exact (((hk.mul ((hc1.mul (h2 0)).sub (hs1.mul (h2 1)))).smul contDiffAt_const).add
    ((hk.mul ((hs1.mul (h2 0)).add (hc1.mul (h2 1)))).smul contDiffAt_const)).add
    (((hs'.mul (hsq.sub contDiffAt_const)).add (hc.mul (h2 2))).smul contDiffAt_const)

theorem contMDiff_flow (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × tube => flow c r.1 r.2) := by
  intro r
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × Space3 => ambientFlow c q.1 q.2) (r.1, r.2.1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiffAt_ambientFlow c (r.1, r.2.1) r.2.2).contMDiffAt
  have hv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : tube → Space3) r.2 :=
    contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × tube => (q.2 : Space3)) r := hv.comp r contMDiffAt_snd
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × tube => q.1) r :=
    contMDiffAt_fst
  have h12 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × tube => (q.1, (q.2 : Space3))) r := h1.prodMk h2
  have h := ContMDiffAt.comp (g := fun q : ℝ × Space3 => ambientFlow c q.1 q.2) r hF h12
  exact h

theorem mdifferentiable_flow (c t : ℝ) :
    MDifferentiable (𝓡 3) (𝓡 3) (flow c t) :=
  ((contMDiff_flow c).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)

theorem isReebFlow_flow (c : ℝ) : Manifold3.IsReebFlow (form c) (flow c) := by
  refine ⟨contMDiff_flow c, flow_zero c, fun x => ?_⟩
  have hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) fun t => flow c t x :=
    ((contMDiff_flow c).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  refine ⟨hd, fun t => ?_⟩
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Subtype.val ∘ fun r => flow c r x) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => flow c r x) t (1 : ℝ) := by
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) (hd t),
      Manifold.mfderiv_opens_subtype_val]
    rfl
  have e' : (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Subtype.val ∘ fun r => flow c r x) t (1 : ℝ)) =
      reebField c (ambientFlow c t x.1) := by
    show (show ℝ →L[ℝ] Space3 from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => ambientFlow c r x.1) t) 1 = _
    rw [(ambientFlow_hasDerivAt c t x).hasFDerivAt.hasMFDerivAt.mfderiv]
    simp
  rw [← e]
  exact (congrArg (Manifold3.IsReebVector (form c) (flow c t x)) e').mpr
    (isReebVector_reebField c (flow c t x))

theorem isReebOrbit_core (c : ℝ) : Manifold3.IsReebOrbit (form c) (core c) (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, (isReebFlow_flow c).2.2 corePoint, fun t => Subtype.ext ?_,
    fun t ht t' ht' h => ?_⟩
  · rw [core_coe, core_coe, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hv := congrArg (fun p : tube => (p.1 0, p.1 1)) h
    simp [core_coe] at hv
    have he : Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I) := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hv.1, hv.2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hn' : t = t' + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have h1 : (n : ℝ) < 1 := by nlinarith [ht.2, ht'.1, Real.pi_pos]
    have h2 : (-1 : ℝ) < n := by nlinarith [ht.1, ht'.2, Real.pi_pos]
    have : n = 0 := by
      have := Int.cast_lt.1 (by exact_mod_cast h1 : ((n : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      have := Int.cast_lt.1 (by exact_mod_cast h2 : (((-1) : ℤ) : ℝ) < ((n : ℤ) : ℝ))
      omega
    simp [hn', this]

/-- At the point `(1, 0, 0)` the differential of the flow turns the pair `(u, z)` by `c t` and
the angle by nothing. -/
theorem flowDifferential_core (c t : ℝ) (v : Space3) :
    Manifold3.flowDifferential (flow c) t corePoint v =
      (Real.cos (c * t) * v 0 - Real.sin (c * t) / 2 * v 2) •
          (!₂[Real.cos t, Real.sin t, 0] : Space3) +
        v 1 • (!₂[-Real.sin t, Real.cos t, 0] : Space3) +
        (2 * Real.sin (c * t) * v 0 + Real.cos (c * t) * v 2) • (!₂[0, 0, 1] : Space3) := by
  let q : Space3 := !₂[1, 0, 0]
  have hq : sq q = 1 := by simp [q, sq]
  let x : Fin 3 → Space3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hx : ∀ i : Fin 3, HasFDerivAt (fun y : Space3 => y i) (x i) q := fun i =>
    (x i).hasFDerivAt
  have hS : HasFDerivAt sq _ q := ((hx 0).pow 2).fun_add ((hx 1).pow 2)
  have hU := ((hS.sub_const 1).const_mul (Real.cos (c * t))).fun_sub
    ((hx 2).const_mul (Real.sin (c * t)))
  have hZ := ((hS.sub_const 1).const_mul (Real.sin (c * t))).fun_add
    ((hx 2).const_mul (Real.cos (c * t)))
  have hk0 : (1 + uAt c t q) * (sq q)⁻¹ ≠ 0 := by simp [uAt, hq, q]
  have hk := ((hU.const_add 1).fun_mul
    ((hasDerivAt_inv (by rw [hq]; norm_num : sq q ≠ 0)).comp_hasFDerivAt q hS)).sqrt hk0
  have hX := ((hk.fun_mul (((hx 0).const_mul (Real.cos t)).fun_sub
    ((hx 1).const_mul (Real.sin t)))).smul_const (!₂[1, 0, 0] : Space3))
  have hY := ((hk.fun_mul (((hx 0).const_mul (Real.sin t)).fun_add
    ((hx 1).const_mul (Real.cos t)))).smul_const (!₂[0, 1, 0] : Space3))
  have hF : HasFDerivAt (ambientFlow c t) _ q :=
    ((hX.fun_add hY).fun_add (hZ.smul_const (!₂[0, 0, 1] : Space3))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by
        simp [ambientFlow, scaleAt, uAt, zAt, div_eq_mul_inv])
  have e : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ flow c t) corePoint =
      mfderiv (𝓡 3) (𝓡 3) (flow c t) corePoint := by
    rw [mfderiv_comp corePoint ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (mdifferentiable_flow c t corePoint), Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have e' : mfderiv (𝓡 3) (𝓡 3) (ambientFlow c t ∘ (Subtype.val : tube → Space3)) corePoint =
      mfderiv (𝓡 3) (𝓡 3) (ambientFlow c t) q := by
    rw [mfderiv_comp corePoint hF.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  show (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (flow c t) corePoint) v = _
  rw [← e, show Subtype.val ∘ flow c t = ambientFlow c t ∘ Subtype.val from rfl, e',
    hF.hasMFDerivAt.mfderiv]
  ext i
  fin_cases i <;> simp [x, q, hq] <;> ring

/-- The coordinate of a vector on `frameU`, dropping the Reeb direction. -/
def coordU (c : ℝ) (p : tube) (v : Space3) : ℝ :=
  2 * (p.1 0 * v 0 + p.1 1 * v 1) + c * p.1 2 * ((p.1 0 * v 1 - p.1 1 * v 0) / sq p.1)

/-- The coordinate of a vector on `frameZ`, dropping the Reeb direction. -/
def coordZ (c : ℝ) (p : tube) (v : Space3) : ℝ :=
  v 2 - c * (sq p.1 - 1) * ((p.1 0 * v 1 - p.1 1 * v 0) / sq p.1)

theorem structureMap_apply (c : ℝ) (p : tube) (v : Space3) :
    (show Space3 from structureMap c p v) =
      coordU c p v • frameZ c p.1 - coordZ c p v • frameU c p.1 := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  show ((((2 * p.1 0) • EuclideanSpace.proj (0 : Fin 3) +
      (2 * p.1 1) • EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
    (c * p.1 2) • (sq p.1)⁻¹ • (p.1 0 • EuclideanSpace.proj (1 : Fin 3) -
      p.1 1 • EuclideanSpace.proj (0 : Fin 3))).smulRight (frameZ c p.1) -
    ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) - (c * (sq p.1 - 1)) • (sq p.1)⁻¹ •
      (p.1 0 • EuclideanSpace.proj (1 : Fin 3) -
        p.1 1 • EuclideanSpace.proj (0 : Fin 3))).smulRight (frameU c p.1)) v = _
  unfold coordU coordZ
  ext i
  simp
  field_simp

theorem form_frameU (c : ℝ) (p : tube) :
    weight c p.1 * (p.1 0 * frameU c p.1 1 - p.1 1 * frameU c p.1 0) / sq p.1 +
      (sq p.1 - 1) * frameU c p.1 2 -
        p.1 2 * (2 * (p.1 0 * frameU c p.1 0 + p.1 1 * frameU c p.1 1)) = 0 := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  simp [frameU, reebField, weight]
  unfold sq at *
  field_simp
  ring

theorem form_frameZ (c : ℝ) (p : tube) :
    weight c p.1 * (p.1 0 * frameZ c p.1 1 - p.1 1 * frameZ c p.1 0) / sq p.1 +
      (sq p.1 - 1) * frameZ c p.1 2 -
        p.1 2 * (2 * (p.1 0 * frameZ c p.1 0 + p.1 1 * frameZ c p.1 1)) = 0 := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  simp [frameZ, reebField, weight]
  unfold sq at *
  field_simp
  ring

theorem coord_combination (c : ℝ) (p : tube) (a b : ℝ) :
    coordU c p (a • frameU c p.1 + b • frameZ c p.1) = a ∧
      coordZ c p (a • frameU c p.1 + b • frameZ c p.1) = b := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  constructor <;> simp [coordU, coordZ, frameU, frameZ, reebField, weight] <;>
    unfold sq at * <;> field_simp <;> ring

/-- A vector of `ker α` is the combination of the frame with its coordinates. -/
theorem decompose (c : ℝ) (p : tube) (v : Space3) (hv : form c p (fun _ => v) = 0) :
    v = coordU c p v • frameU c p.1 + coordZ c p v • frameZ c p.1 := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  have hdec : v = coordU c p v • frameU c p.1 + coordZ c p v • frameZ c p.1 +
      (weight c p.1 * (p.1 0 * v 1 - p.1 1 * v 0) / sq p.1 + (sq p.1 - 1) * v 2 -
        p.1 2 * (2 * (p.1 0 * v 0 + p.1 1 * v 1))) • reebField c p.1 := by
    unfold coordU coordZ weight sq at *
    ext i
    fin_cases i <;> simp [frameU, frameZ, reebField, sq] <;> field_simp <;> ring
  rw [(form_eq c p v).symm.trans hv, zero_smul, add_zero] at hdec
  exact hdec

theorem coordU_eq (c : ℝ) (p : tube) (v : Space3) :
    coordU c p v = 1 / 2 * Manifold.extDeriv (𝓡 3) (form c) p ![v, frameZ c p.1] := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  erw [extDeriv_form]
  simp [coordU, frameZ, reebField, weight]
  unfold sq at *
  field_simp
  ring

theorem coordZ_eq (c : ℝ) (p : tube) (v : Space3) :
    coordZ c p v = -(1 / 2 * Manifold.extDeriv (𝓡 3) (form c) p ![v, frameU c p.1]) := by
  have hs : sq p.1 ≠ 0 := (sq_pos p).ne'
  erw [extDeriv_form]
  simp [coordZ, frameU, reebField, weight]
  unfold sq at *
  field_simp
  ring

theorem extDeriv_combination (c : ℝ) (p : tube) (v : Space3) (a b : ℝ) :
    Manifold.extDeriv (𝓡 3) (form c) p ![v, a • frameZ c p.1 - b • frameU c p.1] =
      2 * (coordU c p v * a + coordZ c p v * b) := by
  rw [coordU_eq, coordZ_eq]
  erw [extDeriv_form, extDeriv_form, extDeriv_form]
  simp
  ring

theorem isCompatibleStructure_form (c : ℝ) : IsCompatibleStructure (form c) (structureMap c) := by
  refine ⟨fun x₀ => ?_, fun p v hv => ?_, fun p v => ?_, fun p v hv => ?_⟩
  · intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hzU : z ∈ tube := by
      have := (extChartAt (𝓡 3) x₀).map_target hz
      have e : ((extChartAt (𝓡 3) x₀).symm z : Space3) = z := by
        exact (Manifold.extChartAt_opens_apply (I := 𝓡 3) tube x₀ _).symm.trans
          ((extChartAt (𝓡 3) x₀).right_inv hz)
      rw [← e]
      exact ((extChartAt (𝓡 3) x₀).symm z).2
    let α : Space3 → Space3 →L[ℝ] ℝ := fun p => (sq p)⁻¹ •
      (p 0 • EuclideanSpace.proj (1 : Fin 3) - p 1 • EuclideanSpace.proj (0 : Fin 3))
    have hs : sq z ≠ 0 := (sq_pos ⟨z, hzU⟩).ne'
    have hR : ContDiffAt ℝ ∞ (fun p => reebField c p) z := by
      have e : (fun p => reebField c p) = fun p =>
          (-p 1 - c * p 2 * p 0 / (2 * sq p)) • (!₂[1, 0, 0] : Space3) +
            (p 0 - c * p 2 * p 1 / (2 * sq p)) • (!₂[0, 1, 0] : Space3) +
            (c * (sq p - 1)) • (!₂[0, 0, 1] : Space3) := by
        funext p
        ext i
        fin_cases i <;> simp [reebField]
      rw [e]
      unfold sq at *
      fun_prop (disch := positivity)
    have hα : ContDiffAt ℝ ∞ α z := by
      simp only [α]
      unfold sq at *
      fun_prop (disch := assumption)
    have hmain : ContDiffAt ℝ ∞ (fun p : Space3 =>
        (((2 * p 0) • EuclideanSpace.proj (0 : Fin 3) +
              (2 * p 1) • EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) +
            (c * p 2) • α p).smulRight (frameZ c p) -
          ((EuclideanSpace.proj (2 : Fin 3) : Space3 →L[ℝ] ℝ) -
            (c * (sq p - 1)) • α p).smulRight (frameU c p)) z := by
      simp only [frameZ, frameU]
      unfold sq at *
      fun_prop (disch := positivity)
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with w hw
    have e : ((extChartAt (𝓡 3) x₀).symm w : Space3) = w := by
      exact (Manifold.extChartAt_opens_apply (I := 𝓡 3) tube x₀ _).symm.trans
        ((extChartAt (𝓡 3) x₀).right_inv hw)
    have hTC : ∀ a b p : Space3, tangentCoordChange (𝓡 3) a b p = ContinuousLinearMap.id ℝ Space3 :=
      fun a b p => by simp only [tangentCoordChange, tangentBundleCore_coordChange_model_space]
    have hinv : tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm w)
        ((extChartAt (𝓡 3) x₀).symm w) = ContinuousLinearMap.id ℝ Space3 := by
      ext1 v
      have hsrc := (extChartAt (𝓡 3) x₀).map_target hw
      have h := tangentCoordChange_comp (I := 𝓡 3) (w := (extChartAt (𝓡 3) x₀).symm w) (x := x₀)
        (y := (extChartAt (𝓡 3) x₀).symm w) (v := v)
        ⟨⟨mem_extChartAt_source _, hsrc⟩, mem_extChartAt_source _⟩
      rw [Manifold.tangentCoordChange_opens, hTC, ContinuousLinearMap.id_apply] at h
      exact h.trans (tangentCoordChange_self (mem_extChartAt_source _))
    dsimp only
    rw [hinv]
    simp only [Manifold.tangentCoordChange_opens, hTC, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
    simp only [structureMap, e, α]
    exact ContinuousLinearMap.comp_id _
  · refine (structureMap_apply c p v).trans ?_
    erw [coordU_eq, coordZ_eq, hv.2, hv.2]
    simp
    rfl
  · refine (congrArg (fun w : Space3 => form c p fun _ => w) (structureMap_apply c p v)).trans ?_
    refine (form_eq c p _).trans ?_
    have hU := form_frameU c p
    have hZ := form_frameZ c p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination coordU c p v * hZ - coordZ c p v * hU
  · have hdec := decompose c p v hv
    refine ⟨?_, fun hv0 => ?_⟩
    · refine (structureMap_apply c p _).trans ?_
      rw [show coordU c p (structureMap c p v) = coordU c p (coordU c p v • frameZ c p.1 -
          coordZ c p v • frameU c p.1) from congrArg (coordU c p) (structureMap_apply c p v),
        show coordZ c p (structureMap c p v) = coordZ c p (coordU c p v • frameZ c p.1 -
          coordZ c p v • frameU c p.1) from congrArg (coordZ c p) (structureMap_apply c p v)]
      have hc := coord_combination c p (-coordZ c p v) (coordU c p v)
      have e : (coordU c p v • frameZ c p.1 - coordZ c p v • frameU c p.1 : Space3) =
          -coordZ c p v • frameU c p.1 + coordU c p v • frameZ c p.1 := by module
      rw [e, hc.1, hc.2]
      refine Eq.trans ?_ (congrArg (fun w : Space3 => -w) hdec.symm)
      module
    · refine lt_of_lt_of_eq ?_ ((congrArg (fun w : Space3 => (show Space3 [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 3) (form c) p) ![v, w]) (structureMap_apply c p v)).trans
          (extDeriv_combination c p v (coordU c p v) (coordZ c p v))).symm
      by_contra hle
      have ha : coordU c p v = 0 := by nlinarith [sq_nonneg (coordU c p v), sq_nonneg (coordZ c p v)]
      have hb : coordZ c p v = 0 := by nlinarith [sq_nonneg (coordU c p v), sq_nonneg (coordZ c p v)]
      exact hv0 (hdec.trans (by rw [ha, hb, zero_smul, zero_smul, add_zero]; rfl))

end EmbeddedContact.EllipticTube

end
