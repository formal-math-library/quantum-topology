/-
Parametrisations of the two great circles on the Riemann sphere.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SphereMaslov
import Canon.Geometry.Manifold.SymmetricProduct

/-!
# Two great circles as closed curves

The unit circle is parametrised by its inclusion and the real line with the point at infinity by
the Cayley map `u ↦ i (u + 1) / (u - 1)`, which sends `1` to infinity.  Both parametrisations are
smooth injective closed curves of the Riemann sphere with velocity nowhere zero; at the two
crossings `±1` the velocity of the real curve is `-1` and that of the unit circle is `±i`.

## Main definitions

* `FloerAnalysis.GreatCircles.unitCurve`, `FloerAnalysis.GreatCircles.realCurve`.
-/

open Set Topology Filter Complex OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The inclusion of the unit circle. -/
def unitCurve (u : Circle) : OnePoint ℂ := ((u : ℂ) : OnePoint ℂ)

/-- The Cayley map `u ↦ i (u + 1) / (u - 1)`. -/
noncomputable def cayleyMap (u : ℂ) : ℂ := I * (u + 1) / (u - 1)

/-- The real line with the point at infinity as a closed curve. -/
noncomputable def realCurve (u : Circle) : OnePoint ℂ :=
  open Classical in if u = 1 then ∞ else (cayleyMap u : OnePoint ℂ)

/-- The inclusion of the unit circle is injective. -/
theorem injective_unitCurve : Function.Injective unitCurve := fun _ _ h =>
  Circle.coe_injective (OnePoint.coe_injective h)

/-- The image of the inclusion is the unit circle. -/
theorem range_unitCurve : range unitCurve = unitCircle 0 := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩

/-- The Cayley map sends the circle without `1` to real numbers. -/
theorem cayleyMap_im (u : Circle) : (cayleyMap u).im = 0 := by
  have h := Circle.normSq_coe u
  rw [normSq_apply] at h
  have h2 : -1 + (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 0 := by linarith
  simp only [cayleyMap, div_im, mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
    one_re, one_im]
  rw [← sub_div]
  exact div_eq_zero_iff.2 (Or.inl (by linear_combination h2))

/-- The inverse of the Cayley map. -/
theorem cayleyMap_inv {v : ℂ} (hv : v ≠ I) : cayleyMap ((v + I) / (v - I)) = v := by
  have : v - I ≠ 0 := sub_ne_zero.2 hv
  rw [cayleyMap, div_add_one this, div_sub_one this, mul_div_assoc', div_div_div_cancel_right₀ this]
  have h2 : v + I - (v - I) = 2 * I := by ring
  rw [h2, div_eq_iff (by simp)]
  ring

/-- The Cayley map is injective away from `1`. -/
theorem cayleyMap_injective {u u' : ℂ} (hu : u ≠ 1) (hu' : u' ≠ 1)
    (h : cayleyMap u = cayleyMap u') : u = u' := by
  rw [cayleyMap, cayleyMap, div_eq_div_iff (sub_ne_zero.2 hu) (sub_ne_zero.2 hu')] at h
  have h0 : I * (2 * (u' - u)) = 0 := by linear_combination h
  have h1 := (mul_eq_zero.1 h0).resolve_left I_ne_zero
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero)).symm

/-- The value of the real curve away from `1`. -/
theorem realCurve_of_ne {u : Circle} (h : u ≠ 1) :
    realCurve u = (cayleyMap u : OnePoint ℂ) := if_neg h

/-- The real curve sends `1` to infinity. -/
theorem realCurve_one : realCurve 1 = ∞ := if_pos rfl

/-- The real curve is injective. -/
theorem injective_realCurve : Function.Injective realCurve := by
  intro u u' h
  by_cases hu : u = 1 <;> by_cases hu' : u' = 1
  · exact hu.trans hu'.symm
  · rw [hu, realCurve_one, realCurve_of_ne hu'] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [hu', realCurve_one, realCurve_of_ne hu] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [realCurve_of_ne hu, realCurve_of_ne hu'] at h
    exact Circle.coe_injective (cayleyMap_injective (fun h1 => hu (Circle.coe_eq_one.1 h1))
      (fun h1 => hu' (Circle.coe_eq_one.1 h1)) (OnePoint.coe_injective h))

/-- The image of the real curve is the real line with the point at infinity. -/
theorem range_realCurve : range realCurve = realCircle 0 := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : u = 1
    · rw [hu, realCurve_one]; exact infty_mem_realCircle
    · rw [realCurve_of_ne hu, coe_mem_realCircle]; exact cayleyMap_im u
  · induction x using OnePoint.rec with
    | infty => exact fun _ => ⟨1, realCurve_one⟩
    | coe v =>
      rw [coe_mem_realCircle]
      intro hv
      have h1 : v - I ≠ 0 := fun h => by simpa [hv] using congrArg Complex.im h
      have h2 : ‖(v + I) / (v - I)‖ = 1 := by
        have : v + I = (starRingEnd ℂ) (v - I) := by
          apply Complex.ext <;> simp [hv]
        rw [this, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h1)]
      obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = (v + I) / (v - I) :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩
      refine ⟨u, ?_⟩
      have hne : (v + I) / (v - I) ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq h1]
        intro h
        have h' := congrArg Complex.im h
        simp only [add_im, sub_im, I_im] at h'
        linarith
      rw [realCurve_of_ne fun h => hne (by rw [← hu, h, Circle.coe_one]), hu,
        cayleyMap_inv (sub_ne_zero.1 h1)]

/-- The real curve near `1`, through the coordinate `1 / z` at infinity. -/
theorem realCurve_eq_sphereInv {u : Circle} (h : (u : ℂ) ≠ -1) :
    realCurve u = sphereInv (((-I) * ((u : ℂ) - 1) / ((u : ℂ) + 1) : ℂ) : OnePoint ℂ) := by
  have h1 : (u : ℂ) + 1 ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_left h0)
  by_cases hu : u = 1
  · subst hu
    simp [realCurve_one, sphereInv]
  · have h2 : (u : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h0 => hu (Circle.coe_eq_one.1 h0)
    rw [realCurve_of_ne hu, sphereInv_coe_of_ne (by simp [h1, h2])]
    congr 1
    rw [cayleyMap]
    field_simp
    ring_nf
    simp

/-- The velocity of the unit circle at `s` is `i s`. -/
theorem velocity_unitCurve (s : Circle) : velocity unitCurve s = I * s := by
  have h : HasDerivAt (fun θ : ℝ => (s : ℂ) * Complex.exp (θ * I)) (I * s) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp).const_mul (s : ℂ)
    simpa [mul_comm] using this
  have hf : (fun θ : ℝ => chartAt ℂ (unitCurve s) (unitCurve (s * Circle.exp θ))) =
      fun θ : ℝ => (s : ℂ) * Complex.exp (θ * I) := by
    funext θ
    simp [unitCurve, chartAt_coe, chartZero_coe]
  rw [velocity, hf, h.deriv]

/-- The velocity of the real curve away from `1`. -/
theorem velocity_realCurve {s : Circle} (hs : s ≠ 1) :
    velocity realCurve s = 2 * s / ((s : ℂ) - 1) ^ 2 := by
  have hne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h0 => hs (Circle.coe_eq_one.1 h0)
  have hexp : HasDerivAt (fun θ : ℝ => (s : ℂ) * Complex.exp (θ * I)) (I * s) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp).const_mul (s : ℂ)
    simpa [mul_comm] using this
  have hmob : HasDerivAt cayleyMap (-2 * I / ((s : ℂ) - 1) ^ 2) (s : ℂ) := by
    have := (((hasDerivAt_id (s : ℂ)).add_const 1).const_mul I).div
      ((hasDerivAt_id (s : ℂ)).sub_const 1) hne
    exact this.congr_deriv (by simp only [id_eq]; ring)
  have h : HasDerivAt (fun θ : ℝ => cayleyMap ((s : ℂ) * Complex.exp (θ * I)))
      (2 * s / ((s : ℂ) - 1) ^ 2) 0 := by
    have h0 : HasDerivAt cayleyMap (-2 * I / ((s : ℂ) - 1) ^ 2)
        ((s : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * I)) := by simpa using hmob
    have he : -2 * I / ((s : ℂ) - 1) ^ 2 * (I * s) = 2 * s / ((s : ℂ) - 1) ^ 2 := by
      rw [div_mul_eq_mul_div]
      congr 1
      linear_combination (-2 * (s : ℂ)) * I_sq
    exact (h0.comp (0 : ℝ) hexp).congr_deriv he
  have hev : (fun θ : ℝ => chartAt ℂ (realCurve s) (realCurve (s * Circle.exp θ))) =ᶠ[𝓝 0]
      fun θ : ℝ => cayleyMap ((s : ℂ) * Complex.exp (θ * I)) := by
    have hcont : Continuous fun θ : ℝ => s * Circle.exp θ := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (by simpa using hs : s * Circle.exp 0 ≠ 1))] with θ hθ
    rw [realCurve_of_ne hs, realCurve_of_ne hθ, chartAt_coe, chartZero_coe]
    simp
  rw [velocity, hev.deriv_eq, h.deriv]

section Smooth



/-- The inclusion of the plane is a smooth map into the sphere. -/
theorem contMDiff_coe :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => (z : OnePoint ℂ) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := ((0 : ℂ) : OnePoint ℂ)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  rw [chartAt_target] at h
  exact contMDiffOn_univ.1 h

/-- The inversion of the plane is a smooth map into the sphere. -/
theorem contMDiff_sphereInv_coe :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => sphereInv (z : OnePoint ℂ) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := (OnePoint.infty : OnePoint ℂ))
    (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  rw [chartAt_target] at h
  exact contMDiffOn_univ.1 h

/-- The parametrisation `θ ↦ e^{iθ}` of the unit circle is smooth. -/
theorem contMDiff_unitCurve_exp :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) fun θ : ℝ => unitCurve (Circle.exp θ) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) fun θ : ℝ => Complex.exp (θ * I) :=
    (contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff
  exact (contMDiff_coe.comp h).congr fun θ => by simp [unitCurve]

/-- The parametrisation of the real circle is smooth. -/
theorem contMDiff_realCurve_exp :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) fun θ : ℝ => realCurve (Circle.exp θ) := by
  intro θ₀
  have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun θ : ℝ => Complex.exp (θ * I) :=
    contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hc : Continuous fun θ : ℝ => (Circle.exp θ : ℂ) := by fun_prop
  by_cases h1 : (Circle.exp θ₀ : ℂ) = 1
  · have hne : (Circle.exp θ₀ : ℂ) ≠ -1 := by rw [h1]; norm_num
    have hd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun θ : ℝ => -I * (Complex.exp (θ * I) - 1) / (Complex.exp (θ * I) + 1)) θ₀ := by
      simp only [div_eq_mul_inv]
      refine (contDiffAt_const.mul (hexp.contDiffAt.sub contDiffAt_const)).mul
        ((hexp.contDiffAt.add contDiffAt_const).inv ?_)
      rw [← Circle.coe_exp, h1]; norm_num
    refine (contMDiff_sphereInv_coe.contMDiffAt.comp θ₀ hd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne)] with θ hθ
    rw [realCurve_eq_sphereInv hθ, Circle.coe_exp]
    rfl
  · have hd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun θ : ℝ => cayleyMap (Complex.exp (θ * I))) θ₀ := by
      simp only [cayleyMap, div_eq_mul_inv]
      refine (contDiffAt_const.mul (hexp.contDiffAt.add contDiffAt_const)).mul
        ((hexp.contDiffAt.sub contDiffAt_const).inv ?_)
      rw [← Circle.coe_exp]
      exact sub_ne_zero.2 h1
    refine (contMDiff_coe.contMDiffAt.comp θ₀ hd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h1)] with θ hθ
    rw [realCurve_of_ne fun h => hθ (by simp [h])]
    simp [Circle.coe_exp]

end Smooth

/-- The velocity of the unit circle nowhere vanishes. -/
theorem velocity_unitCurve_ne_zero (s : Circle) : velocity unitCurve s ≠ 0 := by
  simp [velocity_unitCurve]

/-- The velocity of the real curve at `i`, the parameter of the crossing `1`, is `-1`. -/
theorem velocity_realCurve_I {s : Circle} (hs : (s : ℂ) = I) : velocity realCurve s = -1 := by
  have h : s ≠ 1 := fun h0 => by
    rw [h0] at hs
    simpa using congrArg Complex.im hs
  rw [velocity_realCurve h, hs, div_eq_iff]
  · linear_combination I_sq
  · intro h0
    have := pow_eq_zero_iff (two_ne_zero (α := ℕ)) |>.1 h0
    simpa using congrArg Complex.re this

/-- The velocity of the real curve at `-i`, the parameter of the crossing `-1`, is `-1`. -/
theorem velocity_realCurve_neg_I {s : Circle} (hs : (s : ℂ) = -I) :
    velocity realCurve s = -1 := by
  have h : s ≠ 1 := fun h0 => by
    rw [h0] at hs
    simpa using congrArg Complex.im hs
  rw [velocity_realCurve h, hs, div_eq_iff]
  · linear_combination I_sq
  · intro h0
    have := pow_eq_zero_iff (two_ne_zero (α := ℕ)) |>.1 h0
    simpa using congrArg Complex.re this

/-- The velocity of the real curve at `1`, the parameter of infinity, is not zero. -/
theorem velocity_realCurve_one : velocity realCurve 1 = 1 / 2 := by
  have hexp : HasDerivAt (fun θ : ℝ => Complex.exp (θ * I)) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
  have h : HasDerivAt (fun θ : ℝ => -I * (Complex.exp (θ * I) - 1) / (Complex.exp (θ * I) + 1))
      (1 / 2) 0 := by
    refine (((hexp.sub_const 1).const_mul (-I)).div (hexp.add_const 1)
      (by simp)).congr_deriv ?_
    simp [div_eq_mul_inv]
    norm_num
  have hev : (fun θ : ℝ => chartAt ℂ (realCurve 1) (realCurve (1 * Circle.exp θ))) =ᶠ[𝓝 0]
      fun θ : ℝ => -I * (Complex.exp (θ * I) - 1) / (Complex.exp (θ * I) + 1) := by
    have hc : Continuous fun θ : ℝ => ((1 * Circle.exp θ : Circle) : ℂ) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (by norm_num : ((1 * Circle.exp 0 : Circle) : ℂ) ≠ -1))] with θ hθ
    rw [realCurve_one, chartAt_infty, chartInfty_apply, realCurve_eq_sphereInv hθ,
      sphereInv_sphereInv, chartZero_coe]
    simp
  rw [velocity, hev.deriv_eq, h.deriv]

/-- The velocity of the real curve nowhere vanishes. -/
theorem velocity_realCurve_ne_zero (s : Circle) : velocity realCurve s ≠ 0 := by
  by_cases hs : s = 1
  · simp [hs, velocity_realCurve_one]
  · simp [velocity_realCurve hs, sub_ne_zero, Circle.coe_eq_one, hs]

end GreatCircles

end FloerAnalysis
