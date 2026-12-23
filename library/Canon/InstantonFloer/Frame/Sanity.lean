/-
Tests for connections on the 3-sphere of unit quaternions in the left-invariant frame.
-/
import Canon.InstantonFloer.Frame
import Canon.Lemmas.InstantonFloer.Gauge

/-!
# Tests for curvature, gauge transformations and holonomy on the 3-sphere

* The frame: `[e_{a+1}, e_{a+2}] = 2 e_a`, on the coordinate function and on every function of
  class `C²`.
* Curvature: the zero connection is flat; the left-invariant connection `c θ`, where
  `θ = x⁻¹ dx` is the Maurer-Cartan form with `θ(e_a) = u_a`, has curvature `2 c (c - 1) u_a` on
  `(e_{a+1}, e_{a+2})`, so it is flat for `c = 1` and has curvature `-u_a / 2` for `c = 1/2`; the
  connection `Re(x) θ`, which is not left-invariant, has curvature `-k` on `(e₂, e₃)` at the point
  `j`; the abelian connection `d(Re x) v` is flat; and the curvature of `A^g` is `g⁻¹ F_A g`, so
  that gauge transformations preserve flatness.
* Gauge transformations: the constant `1` acts trivially, a constant `q` acts by `q⁻¹ A q`, the
  function `x ↦ x` carries the zero connection to the Maurer-Cartan form `x⁻¹ dx`, the functions
  act from the right, `A^(g h) = (A^g)^h`, a function with values of norm one carries
  connections with values in the imaginary quaternions to such connections, and at a zero of
  `g` the value is `0`.
* Parallel transport and holonomy: a solution of the equation of parallel transport is unique
  when the connection form is bounded along the curve, and then the parallel transport to the
  time `T` is its value at `T` and the holonomy its value at `2π`; the parallel transport to the
  time `0` is `1`; without a solution the holonomy is `1`, as for a connection form with a jump;
  the zero connection has holonomy `1` around every curve; along the great circle
  `τ ↦ cos τ + sin τ i` the connection `c θ` has parallel transport `cos(c T) - sin(c T) i` and
  holonomy `cos(2πc) - sin(2πc) i`, which is `1` for the flat connection `θ`, `-1` for
  `c = 1/2`, and `-i` for `c = 1/4`; the flat connection `θ` has parallel transport
  `c(T)⁻¹ c(0)` along every curve `c` on the sphere, and so holonomy `1` around every closed
  curve; and the parallel transport of `A^g` along a curve `c` on the sphere is
  `g(c T)⁻¹ p g(c 0)`, its holonomy around a closed curve `g(c 0)⁻¹ h g(c 0)`.
-/

namespace SingularInstanton

namespace FrameSanity

open scoped Quaternion

/-! ### The frame -/

/-- The bracket of the frame: `e_{a+1} e_{a+2} - e_{a+2} e_{a+1} = 2 e_a` on the coordinate
function. -/
theorem frame_bracket (a : Fin 3) (x : ℍ[ℝ]) :
    frameDeriv (a + 1) (frameDeriv (a + 2) fun y => y) x -
        frameDeriv (a + 2) (frameDeriv (a + 1) fun y => y) x =
      (2 : ℝ) • frameDeriv a (fun y => y) x := by
  have h : ∀ b : Fin 3, (frameDeriv b fun y : ℍ[ℝ] => y) = fun y => y * imUnit b :=
    fun b => funext fun y => frameDeriv_id b y
  rw [h (a + 2), h (a + 1), frameDeriv_mul_const, frameDeriv_mul_const, frameDeriv_id, mul_assoc,
    mul_assoc, ← mul_sub, ← Ring.lie_def, lie_imUnit, mul_smul_comm]

/-- The bracket of the frame on a function of class `C²`:
`e_{a+1} e_{a+2} f - e_{a+2} e_{a+1} f = 2 e_a f`. -/
theorem frame_bracket_of_contDiffAt {f : ℍ[ℝ] → ℍ[ℝ]} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x)
    (a : Fin 3) :
    frameDeriv (a + 1) (frameDeriv (a + 2) f) x - frameDeriv (a + 2) (frameDeriv (a + 1) f) x =
      (2 : ℝ) • frameDeriv a f x :=
  frameDeriv_comm hf a

/-! ### Curvature -/

/-- The zero connection is flat. -/
theorem curvatureForm_zero (a : Fin 3) (x : ℍ[ℝ]) : curvatureForm 0 a x = 0 := by
  have h : ∀ b c : Fin 3, frameDeriv b ((0 : Form) c) x = 0 := fun b c =>
    frameDeriv_const b (0 : ℍ[ℝ]) x
  rw [curvatureForm, h, h, Ring.lie_def]
  simp

/-- The curvature of the left-invariant connection `c θ`, where `θ` is the Maurer-Cartan form
with `θ(e_a) = u_a`: its component on `(e_{a+1}, e_{a+2})` is `2 c (c - 1) u_a`. -/
theorem curvatureForm_leftInvariant (c : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b _ => c • imUnit b) a x = (2 * c * (c - 1)) • imUnit a := by
  have h : ∀ b d : Fin 3, frameDeriv b (fun _ : ℍ[ℝ] => c • imUnit d) x = 0 := fun b d =>
    frameDeriv_const b (c • imUnit d) x
  have hl := lie_imUnit a
  rw [Ring.lie_def] at hl
  rw [curvatureForm, h, h, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, hl]
  module

/-- The Maurer-Cartan form `θ = x⁻¹ dx`, with `θ(e_a) = u_a`, is flat. -/
theorem curvatureForm_maurerCartan (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b _ => imUnit b) a x = 0 := by
  have h := curvatureForm_leftInvariant 1 a x
  simpa using h

/-- The connection `θ / 2` is not flat: its curvature on `(e_{a+1}, e_{a+2})` is `-u_a / 2`. -/
theorem curvatureForm_half (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b _ => (1 / 2 : ℝ) • imUnit b) a x = (-(1 / 2) : ℝ) • imUnit a := by
  rw [curvatureForm_leftInvariant]
  norm_num

/-- The curvature of `θ / 2` does not vanish. -/
theorem curvatureForm_half_ne_zero (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b _ => (1 / 2 : ℝ) • imUnit b) a x ≠ 0 := by
  rw [curvatureForm_half]
  exact smul_ne_zero (by norm_num) (imUnit_ne_zero a)

/-- The curvature of the connection `Re(x) θ`, which is not left-invariant: the derivatives of
the coefficient enter with the components `e_{a+1}(A_{a+2}) - e_{a+2}(A_{a+1})`. -/
theorem curvatureForm_re_smul (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b y => y.re • imUnit b) a x =
      (x * imUnit (a + 1)).re • imUnit (a + 2) - (x * imUnit (a + 2)).re • imUnit (a + 1) +
        (2 * x.re * (x.re - 1)) • imUnit a := by
  have hl := lie_imUnit a
  rw [Ring.lie_def] at hl
  rw [curvatureForm, frameDeriv_re_smul, frameDeriv_re_smul, Ring.lie_def, smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_sub, hl]
  module

/-- The curvature of `Re(x) θ` on `(e₂, e₃)` at the point `j` is `-k`. -/
theorem curvatureForm_re_smul_apply :
    curvatureForm (fun b y => y.re • imUnit b) 0 (imUnit 1) = -imUnit 2 := by
  have h1 : (imUnit 1 * imUnit 1).re = -1 := by rw [imUnit_mul_self]; simp
  have h2 : (imUnit 1 * imUnit 2).re = 0 := by
    have := imUnit_mul_succ 0
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at this
    rw [this, re_imUnit]
  rw [curvatureForm_re_smul, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    h1, h2, re_imUnit]
  simp

/-- The abelian connection `d(Re x) v`, with components `e_a(Re x) v = Re(x u_a) v` for a fixed
quaternion `v`, is flat: `d² = 0` in the frame, where `[e_{a+1}, e_{a+2}] = 2 e_a`. -/
theorem curvatureForm_exact (v : ℍ[ℝ]) (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (fun b y => (y * imUnit b).re • v) a x = 0 := by
  rw [curvatureForm, frameDeriv_mul_re_smul, frameDeriv_mul_re_smul, Ring.lie_def,
    smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc x, mul_assoc x, imUnit_mul_succ,
    imUnit_mul_pred, mul_neg,
    Quaternion.re_neg, mul_comm (x * imUnit (a + 1)).re]
  module

/-- The curvature of the transform `A^g = g⁻¹ A g + g⁻¹ dg` by a function `g` of class `C²`
without zeros is `g⁻¹ F_A g`. -/
theorem curvatureForm_gaugeTransform_eq {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {x : ℍ[ℝ]}
    (hA : ∀ c, DifferentiableAt ℝ (A c) x) (hg : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0) (a : Fin 3) :
    curvatureForm (gaugeTransform g A) a x = (g x)⁻¹ * curvatureForm A a x * g x :=
  curvatureForm_gaugeTransform hA hg hx a

/-- Gauge transformations preserve flatness. -/
theorem curvatureForm_gaugeTransform_eq_zero {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {x : ℍ[ℝ]}
    (hA : ∀ c, DifferentiableAt ℝ (A c) x) (hg : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0)
    (hF : ∀ a, curvatureForm A a x = 0) (a : Fin 3) :
    curvatureForm (gaugeTransform g A) a x = 0 := by
  rw [curvatureForm_gaugeTransform hA hg hx, hF, mul_zero, zero_mul]

/-! ### Gauge transformations -/

/-- The constant gauge transformation `1` acts trivially. -/
theorem gaugeTransform_one (A : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    gaugeTransform (fun _ => 1) A a x = A a x := by
  rw [gaugeTransform, frameDeriv_const]
  simp

/-- A constant gauge transformation `q` carries `A` to `q⁻¹ A q`. -/
theorem gaugeTransform_const (q : ℍ[ℝ]) (A : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    gaugeTransform (fun _ => q) A a x = q⁻¹ * A a x * q := by
  rw [gaugeTransform, frameDeriv_const]
  simp

/-- The gauge transformation `x ↦ x` carries the zero connection to the Maurer-Cartan form
`θ = x⁻¹ dx`, with `θ(e_a) = u_a`. -/
theorem gaugeTransform_id_zero (a : Fin 3) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    gaugeTransform (fun y => y) 0 a x = imUnit a := by
  rw [gaugeTransform, frameDeriv_id, ← mul_assoc, inv_mul_cancel₀ hx]
  simp

/-- The gauge transformation `x ↦ x*`, which is `x ↦ x⁻¹` on the sphere, carries the zero
connection to `-(dx) x⁻¹` there, with components `-x u_a x⁻¹`. -/
theorem gaugeTransform_star_zero (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    gaugeTransform (fun y => star y) 0 a x = -(x * imUnit a * x⁻¹) := by
  have h1 : x * star x = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
    simp
  have h2 : star x = x⁻¹ := (eq_inv_of_mul_eq_one_right h1)
  rw [gaugeTransform, frameDeriv_star, h2, inv_inv]
  simp [mul_assoc]

/-- At a zero of `g` the transform takes the value `0`. -/
theorem gaugeTransform_of_eq_zero {g : ℍ[ℝ] → ℍ[ℝ]} (A : Form) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : g x = 0) : gaugeTransform g A a x = 0 := by
  rw [gaugeTransform, hx]
  simp

/-- Gauge transformations act on connections from the right: `A^(g h) = (A^g)^h`, at a point
where `g` and `h` are differentiable and do not vanish. -/
theorem gaugeTransform_mul {g h : ℍ[ℝ] → ℍ[ℝ]} (A : Form) (a : Fin 3) {x : ℍ[ℝ]}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (hgx : g x ≠ 0) :
    gaugeTransform (fun y => g y * h y) A a x = gaugeTransform h (gaugeTransform g A) a x := by
  have h1 : ∀ X : ℍ[ℝ], (g x)⁻¹ * (g x * X) = X := fun X => by
    rw [← mul_assoc, inv_mul_cancel₀ hgx, one_mul]
  rw [gaugeTransform, gaugeTransform, gaugeTransform, frameDeriv_mul a hg hh, mul_inv_rev]
  simp only [mul_add, add_mul, mul_assoc, h1]
  abel

/-- A function `g` with values of norm one carries a connection form with values in the
imaginary quaternions to such a form. -/
theorem re_gaugeTransform {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {a : Fin 3} {x : ℍ[ℝ]} (hg : ∀ y, ‖g y‖ = 1)
    (hgd : DifferentiableAt ℝ g x) (hA : (A a x).re = 0) : (gaugeTransform g A a x).re = 0 := by
  have h1 : g x * star (g x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg x]
    simp
  have h2 : (g x)⁻¹ = star (g x) := (eq_inv_of_mul_eq_one_right h1).symm
  have h3 : (star (g x) * frameDeriv a g x).re = 0 := by
    have hc := hasDerivAt_comp_frameCurve a hgd.hasFDerivAt
    have h4 := re_star_mul_deriv
      (c := fun s : ℝ => g (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (fun s => hg _) hc
    rw [frameCurve_zero] at h4
    rw [frameDeriv_eq_of_hasFDerivAt a hgd.hasFDerivAt]
    exact h4
  have h5 : (star (g x) * A a x * g x).re = 0 := by
    have e : star (g x) * A a x * g x = star (g x) * (A a x * g x) := mul_assoc _ _ _
    have e2 : (star (g x) * (A a x * g x)).re = (A a x * g x * star (g x)).re := by
      simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star]
      ring
    rw [e, e2, mul_assoc, h1, mul_one, hA]
  rw [gaugeTransform, h2, Quaternion.re_add, h3, h5, add_zero]

/-! ### Holonomy -/

/-- Along the great circle `τ ↦ cos τ + sin τ i`, whose velocity is the left-invariant field
`e₁`, a connection form takes the value of its first component. -/
theorem alongCurve_greatCircle (A : Form) (τ : ℝ) :
    alongCurve A (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) τ =
      A 0 (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) :=
  alongCurve_cos_add_sin A τ

/-- Parallel transport is unique: if the connection form is bounded along the curve, two
solutions of the equation of parallel transport over `[0, T]` have the same value at `T`. -/
theorem isTransport_unique {A : Form} {c u v : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K) (hu : IsTransport A c T u)
    (hv : IsTransport A c T v) : u T = v T :=
  hu.eq_of_bounded hT hK hv

/-- Parallel transport concerns the interval `[0, T]` only: a function that agrees there with a
solution of the equation of parallel transport is a solution. -/
theorem isTransport_congr {A : Form} {c u v : ℝ → ℍ[ℝ]} {T : ℝ} (hT : 0 ≤ T)
    (hu : IsTransport A c T u) (h : ∀ τ ∈ Set.Icc 0 T, v τ = u τ) : IsTransport A c T v := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, hT⟩
  refine ⟨(h 0 h0).trans hu.1, fun τ hτ => ?_⟩
  rw [h τ hτ]
  exact (hu.2 τ hτ).congr h (h τ hτ)

/-- The parallel transport to the time `0` is `1`. -/
theorem transport_zero_time (A : Form) (c : ℝ → ℍ[ℝ]) : transport A c 0 = 1 := by
  have hu : IsTransport A c 0 fun _ => 1 := by
    refine ⟨rfl, fun τ hτ => ?_⟩
    rw [Set.Icc_self]
    exact HasFDerivWithinAt.of_subsingleton Set.subsingleton_singleton
  have hex : ∃! w, ∃ u, IsTransport A c 0 u ∧ u 0 = w :=
    ⟨1, ⟨_, hu, rfl⟩, fun w ⟨u, hu', huw⟩ => huw ▸ hu'.1⟩
  rw [transport, dif_pos hex]
  obtain ⟨u, hu', huw⟩ := hex.choose_spec.1
  rw [← huw, hu'.1]

/-- If the connection form is bounded along the curve, the parallel transport to the time `T` is
the value at `T` of any solution `u` on `[0, T]` of `u' = -A(c') u` with `u(0) = 1`. -/
theorem transport_eq {A : Form} {c : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K) {u : ℝ → ℍ[ℝ]} (hu0 : u 0 = 1)
    (hu : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 T) τ) :
    transport A c T = u T :=
  transport_eq_of_isTransport hT hK ⟨hu0, hu⟩

/-- If the connection form is bounded along the curve, the holonomy is the value at `2π` of any
solution `u` on `[0, 2π]` of `u' = -A(c') u` with `u(0) = 1`. -/
theorem holonomyAround_eq {A : Form} {c : ℝ → ℍ[ℝ]} {K : ℝ}
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ K) {u : ℝ → ℍ[ℝ]} (hu0 : u 0 = 1)
    (hu : ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 (2 * Real.pi)) τ) :
    holonomyAround A c = u (2 * Real.pi) :=
  holonomyAround_eq_of_isTransport hK ⟨hu0, hu⟩

/-- Without a solution of the equation of parallel transport along the curve, the holonomy is
`1`. -/
theorem holonomyAround_eq_one_of_not_exists {A : Form} {c : ℝ → ℍ[ℝ]}
    (h : ¬∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 (2 * Real.pi)) τ) :
    holonomyAround A c = 1 := by
  rw [holonomyAround, transport, dif_neg]
  rintro ⟨w, ⟨u, hu, -⟩, -⟩
  exact h ⟨u, hu.1, hu.2⟩

/-- A connection form without parallel transport: the first component of the form jumps from
`1`, where the coefficient of `i` of the point is non-negative, to `0`, so that along the great
circle `τ ↦ cos τ + sin τ i` a parallel transport would be `exp(-τ)` up to `π` and constant
after `π`.  Its holonomy is `1`. -/
theorem holonomyAround_step_greatCircle :
    holonomyAround (fun b x => if b = 0 ∧ 0 ≤ x.imI then 1 else 0)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) = 1 := by
  have him : ∀ τ : ℝ, (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0).imI = Real.sin τ := by
    intro τ
    show Real.cos τ * 0 + Real.sin τ * 1 = Real.sin τ
    ring
  refine holonomyAround_eq_one_of_not_exists ?_
  refine not_exists_hasDerivWithinAt_step (fun τ hτ => ?_) (fun τ hτ => ?_)
  · rw [alongCurve_greatCircle, him]
    simp [Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 hτ.2]
  · rw [alongCurve_greatCircle, him]
    have h : Real.sin τ < 0 := by
      have h2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := τ - 2 * Real.pi) (by linarith [hτ.2])
        (by linarith [hτ.1])
      rwa [Real.sin_sub_two_pi] at h2
    simp [not_le.2 h]

/-- The zero connection has holonomy `1` around every curve. -/
theorem holonomyAround_zero (c : ℝ → ℍ[ℝ]) : holonomyAround 0 c = 1 :=
  holonomyAround_zero_form c

/-- The holonomy of the left-invariant connection `c θ` around the great circle
`τ ↦ cos τ + sin τ i` is `cos(2πc) - sin(2πc) i`. -/
theorem holonomyAround_leftInvariant_greatCircle (c : ℝ) :
    holonomyAround (fun b _ => c • imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) =
      Real.cos (c * (2 * Real.pi)) • (1 : ℍ[ℝ]) - Real.sin (c * (2 * Real.pi)) • imUnit 0 :=
  holonomyAround_smul_imUnit_cos_add_sin c

/-- The parallel transport of the left-invariant connection `c θ` along the great circle
`τ ↦ cos τ + sin τ i` to the time `T` is `cos(c T) - sin(c T) i`. -/
theorem transport_leftInvariant_greatCircle (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    transport (fun b _ => c • imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) T =
      Real.cos (c * T) • (1 : ℍ[ℝ]) - Real.sin (c * T) • imUnit 0 := by
  refine transport_eq_of_isTransport (K := |c|) hT (fun τ _ => ?_)
    (isTransport_of_hasDerivAt (u := fun τ : ℝ =>
      Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • imUnit 0) T (by simp) fun τ => ?_)
  · rw [alongCurve_greatCircle, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs]
  · rw [alongCurve_greatCircle]
    exact hasDerivAt_cos_sub_sin (imUnit_mul_self 0) c τ

/-- The parallel transport of the flat connection `θ = x⁻¹ dx` along a differentiable curve `c`
on the unit sphere with bounded velocity is `c(T)⁻¹ c(0)`. -/
theorem transport_maurerCartan_eq {c : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1)
    (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖deriv c τ‖ ≤ K) :
    transport (fun b _ => imUnit b) c T = (c T)⁻¹ * c 0 :=
  transport_maurerCartan hT hc hcd hK

/-- The flat connection `θ` has trivial holonomy around the great circle. -/
theorem holonomyAround_maurerCartan_greatCircle :
    holonomyAround (fun b _ => imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) = 1 := by
  have h := holonomyAround_leftInvariant_greatCircle 1
  simpa using h

/-- The connection `θ / 2` has holonomy `-1` around the great circle. -/
theorem holonomyAround_half_greatCircle :
    holonomyAround (fun b _ => (1 / 2 : ℝ) • imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) = -1 := by
  rw [holonomyAround_leftInvariant_greatCircle]
  have e : (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi := by ring
  rw [e, Real.cos_pi, Real.sin_pi]
  simp

/-- The connection `θ / 4` has holonomy `-i` around the great circle: parallel transport solves
`u' = -A(c') u`. -/
theorem holonomyAround_quarter_greatCircle :
    holonomyAround (fun b _ => (1 / 4 : ℝ) • imUnit b)
        (fun τ : ℝ => Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) = -imUnit 0 := by
  rw [holonomyAround_leftInvariant_greatCircle]
  have e : (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 := by ring
  rw [e, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The flat connection `θ` has holonomy `1` around every closed differentiable curve on the unit
sphere with bounded velocity: the 3-sphere is simply connected. -/
theorem holonomyAround_maurerCartan_closed {c : ℝ → ℍ[ℝ]} {K : ℝ} (hc : ∀ τ, ‖c τ‖ = 1)
    (hcd : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ c τ)
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖deriv c τ‖ ≤ K) (hc0 : c (2 * Real.pi) = c 0) :
    holonomyAround (fun b _ => imUnit b) c = 1 :=
  holonomyAround_maurerCartan hc hcd hK hc0

/-- The parallel transport of the transform `A^g = g⁻¹ A g + g⁻¹ dg` along a curve `c` on the
unit sphere is `g(c T)⁻¹ p g(c 0)`, where `p` is the parallel transport of `A`: here `g` is
differentiable and without zeros along the curve, both connection forms are bounded along the
curve and the equation of parallel transport of `A` has a solution `u`. -/
theorem transport_gaugeTransform_eq {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c u : ℝ → ℍ[ℝ]} {K K' T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hg : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ g (c τ)) (hg0 : ∀ τ ∈ Set.Icc 0 T, g (c τ) ≠ 0)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K)
    (hK' : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve (gaugeTransform g A) c τ‖ ≤ K') (hu0 : u 0 = 1)
    (hu : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 T) τ) :
    transport (gaugeTransform g A) c T = (g (c T))⁻¹ * transport A c T * g (c 0) :=
  transport_gaugeTransform hT hc hcd hg hg0 hK hK' ⟨hu0, hu⟩

/-- The holonomy of the transform `A^g = g⁻¹ A g + g⁻¹ dg` around a closed curve `c` on the unit
sphere is `g(c 0)⁻¹ h g(c 0)`, where `h` is the holonomy of `A`: here `g` is differentiable and
without zeros along the curve, both connection forms are bounded along the curve and the
equation of parallel transport of `A` has a solution `u`. -/
theorem holonomyAround_gaugeTransform_eq {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c u : ℝ → ℍ[ℝ]} {K K' : ℝ}
    (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ c τ)
    (hc0 : c (2 * Real.pi) = c 0)
    (hg : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ g (c τ))
    (hg0 : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), g (c τ) ≠ 0)
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ K)
    (hK' : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve (gaugeTransform g A) c τ‖ ≤ K')
    (hu0 : u 0 = 1)
    (hu : ∀ τ ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt u (-(alongCurve A c τ) * u τ) (Set.Icc 0 (2 * Real.pi)) τ) :
    holonomyAround (gaugeTransform g A) c = (g (c 0))⁻¹ * holonomyAround A c * g (c 0) :=
  holonomyAround_gaugeTransform hc hcd hc0 hg hg0 hK hK' ⟨hu0, hu⟩

end FrameSanity

end SingularInstanton
