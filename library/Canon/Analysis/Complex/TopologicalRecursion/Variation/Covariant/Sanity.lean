import Canon.Analysis.Complex.TopologicalRecursion.Variation.Covariant
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open Complex Filter Set Topology Manifold MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion.CovariantSanity

open SpectralCurve

/-- On `ℂ` the identity chart is used. -/
theorem extChartAt_complex (p : ℂ) : extChartAt 𝓘(ℂ) p = PartialEquiv.refl ℂ :=
  extChartAt_model_space_eq_id (𝕜 := ℂ) (E := ℂ) p

theorem coe_chart (p : ℂ) : (extChartAt 𝓘(ℂ) p : ℂ → ℂ) = id := by
  rw [extChartAt_complex]; rfl

theorem coe_chart_symm (p : ℂ) : ((extChartAt 𝓘(ℂ) p).symm : ℂ → ℂ) = id := by
  rw [extChartAt_complex]; rfl

theorem coe_refl_symm : ((OpenPartialHomeomorph.refl ℂ).symm : ℂ → ℂ) = id := rfl

theorem deriv_two_mul (w : ℂ) : deriv (fun z : ℂ => 2 * z) w = 2 := by
  simp only [deriv_const_mul_id']

theorem deriv_sq (w : ℂ) : deriv (fun z : ℂ => z ^ 2) w = 2 * w := by simp

/-- `1/(z - w)²` is analytic in `(z, w)` off the diagonal. -/
theorem analyticAt_inv_sq_sub {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => ((u.1 - u.2) ^ 2)⁻¹) (p, q) :=
  ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))

/-- The kernel clauses of `SpectralCurve` (`bergman_symm`, `bergman_diag`, `bergman_offDiag`) for
a kernel `b` on `ℂ` stored against `dx(p) dx(q)`, read in the identity chart: `b` is symmetric;
wherever `dx ≠ 0`, `b · x'(z) x'(w)` is `1/(z - w)² + h` near each point of the diagonal and `h`
near each point off the diagonal, for a function `h` analytic at that point. -/
structure IsPlaneKernel (x : ℂ → ℂ) (b : ℂ → ℂ → ℂ) : Prop where
  /-- `b` is symmetric. -/
  symm : ∀ p q, b p q = b q p
  /-- The double pole without residue on the diagonal. -/
  diag : ∀ q : ℂ, ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (q, q) ∧
    ∀ᶠ u in 𝓝 (q, q), u.1 ≠ u.2 → deriv x u.1 ≠ 0 → deriv x u.2 ≠ 0 →
      b u.1 u.2 * deriv x u.1 * deriv x u.2 = ((u.1 - u.2) ^ 2)⁻¹ + h u
  /-- No pole off the diagonal. -/
  offDiag : ∀ p q : ℂ, p ≠ q → ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (p, q) ∧
    ∀ᶠ u in 𝓝 (p, q), deriv x u.1 ≠ 0 → deriv x u.2 ≠ 0 →
      b u.1 u.2 * deriv x u.1 * deriv x u.2 = h u

/-- `IsPlaneKernel.diag` in the form of the field `SpectralCurve.bergman_diag` on `ℂ`. -/
theorem IsPlaneKernel.bergman_diag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ} (hb : IsPlaneKernel x b) (q : ℂ) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  simp only [coe_chart_symm, coe_chart, Function.comp_id, id]
  exact hb.diag q

/-- `IsPlaneKernel.offDiag` in the form of the field `SpectralCurve.bergman_offDiag` on `ℂ`. -/
theorem IsPlaneKernel.bergman_offDiag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ} (hb : IsPlaneKernel x b)
    (p q : ℂ) (hpq : p ≠ q) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u := by
  simp only [coe_chart_symm, coe_chart, Function.comp_id, id]
  exact hb.offDiag p q hpq

/-- A kernel that is `dz dw/(z - w)²` against `dz dw` wherever `dx ≠ 0` (the kernel of the
sphere, in the chart `ℂ`) has the pole clauses: finite part `h = 0` on the diagonal, and
`h = 1/(z - w)²` itself off the diagonal. -/
theorem isPlaneKernel_of_sphere {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ} (hs : ∀ p q, b p q = b q p)
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) : IsPlaneKernel x b where
  symm := hs
  diag q := ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun u hne h1 h2 =>
    (hb u.1 u.2 hne h1 h2).trans (add_zero _).symm⟩
  offDiag p q hpq := by
    refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, analyticAt_inv_sq_sub hpq, ?_⟩
    have hne : ∀ᶠ u : ℂ × ℂ in 𝓝 (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    filter_upwards [hne] with u hu h1 h2
    exact hb u.1 u.2 (sub_ne_zero.1 hu) h1 h2

/-- The kernel of the sphere on `x = 2z`: `B = dp dq / (p - q)²` against `dx(p) dx(q) = 4 dp dq`
(junk value `0` on the diagonal). -/
def bPole (p q : ℂ) : ℂ := (4 * (p - q) ^ 2)⁻¹

theorem bPole_symm (p q : ℂ) : bPole p q = bPole q p := by
  simp only [bPole]; ring

/-- Against `dp dq` the kernel `bPole` is `1/(p - q)²`. -/
theorem bPole_mul (z w : ℂ) : bPole z w * 2 * 2 = ((z - w) ^ 2)⁻¹ := by
  unfold bPole
  rw [mul_inv]
  ring

/-- `bPole` has the pole clauses on `x = 2z`. -/
theorem isPlaneKernel_bPole : IsPlaneKernel (fun z : ℂ => 2 * z) bPole :=
  isPlaneKernel_of_sphere bPole_symm fun z w _ _ _ => by
    rw [deriv_two_mul, deriv_two_mul]
    exact bPole_mul z w

/-- The kernel of the sphere on `x = z²`: `B = dp dq / (p - q)²` against
`dx(p) dx(q) = 4 p q dp dq` (junk value `0` on the diagonal and at `p = 0`, `q = 0`). -/
def bAiry (p q : ℂ) : ℂ := 1 / (4 * p * q * (p - q) ^ 2)

theorem bAiry_symm (p q : ℂ) : bAiry p q = bAiry q p := by
  unfold bAiry
  rw [show (q - p) ^ 2 = (p - q) ^ 2 by ring]
  ring

/-- Against `dp dq` the kernel `bAiry` is `1/(p - q)²` wherever `dx ≠ 0`. -/
theorem bAiry_mul_deriv (z w : ℂ) (hne : z ≠ w) (h1 : deriv (fun z : ℂ => z ^ 2) z ≠ 0)
    (h2 : deriv (fun z : ℂ => z ^ 2) w ≠ 0) :
    bAiry z w * deriv (fun z : ℂ => z ^ 2) z * deriv (fun z : ℂ => z ^ 2) w =
      ((z - w) ^ 2)⁻¹ := by
  unfold bAiry
  simp only [deriv_sq] at h1 h2 ⊢
  have hz : z ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  have hw : w ≠ 0 := fun h => h2 (by rw [h, mul_zero])
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- `bAiry` has the pole clauses on `x = z²`. -/
theorem isPlaneKernel_bAiry : IsPlaneKernel (fun z : ℂ => z ^ 2) bAiry :=
  isPlaneKernel_of_sphere bAiry_symm bAiry_mul_deriv

/-- The test curve: `x = 2z`, the given `y` and a kernel `b` with the pole clauses, genus one,
`du = 1` against `dx`. -/
def curve (y : ℂ → ℂ) (hy : ∀ p, MeromorphicAt y p) (b : ℂ → ℂ → ℂ)
    (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) : SpectralCurve ℂ Empty where
  x z := 2 * z
  y := y
  meromorphicAt_x p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z) _).meromorphicAt
  meromorphicAt_y p := by rw [coe_chart_symm, Function.comp_id]; exact hy _
  branchPoint := Empty.elim
  branchPoint_injective i := i.elim
  mem_range_branchPoint p := by
    rw [coe_chart_symm, Function.comp_id, deriv_two_mul]
    exact ⟨fun ⟨i, _⟩ => i.elim, fun h => absurd h.2 two_ne_zero⟩
  branchChart i := i.elim
  analyticAt_y_branchPoint i := i.elim
  deriv_y_branchPoint_ne_zero i := i.elim
  bergman := b
  bergman_symm := hb.symm
  bergman_diag := hb.bergman_diag
  bergman_offDiag := hb.bergman_offDiag
  genus := 1
  holomorphicForm _ _ := 1
  holomorphicForm_analytic _ p := ⟨fun _ => 2, analyticAt_const, Eventually.of_forall fun z _ => by
    show (1 : ℂ) * deriv ((fun z : ℂ => 2 * z) ∘ (extChartAt 𝓘(ℂ) p).symm) z = 2
    rw [coe_chart_symm, Function.comp_id, deriv_two_mul, one_mul]⟩
  primitive _ := 0
  hasDerivAt_primitive i := i.elim

instance (y : ℂ → ℂ) (hy : ∀ p, MeromorphicAt y p) (b : ℂ → ℂ → ℂ)
    (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) : NeZero (curve y hy b hb).genus :=
  ⟨one_ne_zero⟩

theorem meromorphicAt_zero (p : ℂ) : MeromorphicAt (fun _ : ℂ => (0 : ℂ)) p :=
  analyticAt_const.meromorphicAt

/-- The test curve with `y = 0`. -/
abbrev curve₀ (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) :
    SpectralCurve ℂ Empty :=
  curve (fun _ => 0) meromorphicAt_zero b hb

theorem modifiedBergman_curve {y hy} (b hb) (κ : Matrix (Fin 1) (Fin 1) ℂ) (p q : ℂ) :
    (curve y hy b hb).modifiedBergman κ p q = b p q + 2 * π * I * κ 0 0 := by
  show b p q + 2 * π * I * ∑ i : Fin 1, ∑ j : Fin 1, (1 : ℂ) * κ i j * 1 = _
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, one_mul, mul_one,
      Finset.sum_singleton]

/-- The test period family `τ_t = (t)`. -/
def linearTau : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun t => Matrix.of fun _ _ => t

/-- The test matrix `κ = (2)`. -/
def kappaTwo : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 2

/-- Rauch's `δτ` vanishes on the test curve, which has no branch points. -/
theorem rauchPeriodVariation_curve (y hy b hb) (η : ℂ → ℂ) :
    (curve y hy b hb).rauchPeriodVariation η = 0 := by
  ext i j
  simp only [rauchPeriodVariation, Matrix.of_apply, Matrix.zero_apply, Finset.univ_eq_empty,
    Finset.sum_empty, mul_zero]

/-- Rauch's `δB` vanishes on the test curve. -/
theorem rauchBergmanVariation_curve (y hy b hb) (η : ℂ → ℂ) (p q : ℂ) :
    (curve y hy b hb).rauchBergmanVariation η p q = 0 := by
  simp only [rauchBergmanVariation, Finset.univ_eq_empty, Finset.sum_empty]

/-- Rauch's `δdu` vanishes on the test curve. -/
theorem rauchHolomorphicFormVariation_curve (y hy b hb) (η : ℂ → ℂ) (j) (p : ℂ) :
    (curve y hy b hb).rauchHolomorphicFormVariation η j p = 0 := by
  simp only [rauchHolomorphicFormVariation, Finset.univ_eq_empty, Finset.sum_empty]

theorem not_mem_range_branchPoint (q : ℂ) (y hy b hb) :
    q ∉ Set.range (curve y hy b hb).branchPoint := fun ⟨i, _⟩ => i.elim

/-- Every path avoids the (absent) branch points of the test curve. -/
theorem disjoint_range_branchPoint (s : Set ℂ) (y hy b hb) :
    Disjoint (Set.range (curve y hy b hb).branchPoint) s := by
  rw [Set.range_eq_empty]
  exact Set.empty_disjoint s

/-- On `x = 2z`, fixing `x` fixes the point. -/
theorem eventually_eq_of_two_mul {P : ℂ → ℂ} (h : ∀ᶠ t in 𝓝 0, 2 * P t = 2 * P 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), P t = P 0 :=
  h.mono fun _ ht => mul_left_cancel₀ two_ne_zero ht

/-- A family of curves with a constant kernel: at fixed points, `δB = 0`. -/
theorem hasDerivAt_bergman_of_const {ι : Type*} (C : ℂ → SpectralCurve ℂ ι) (b : ℂ → ℂ → ℂ)
    (hC : ∀ t, (C t).bergman = b) {P Q : ℂ → ℂ} (hP : ∀ᶠ t in 𝓝 0, P t = P 0)
    (hQ : ∀ᶠ t in 𝓝 0, Q t = Q 0) :
    HasDerivAt (fun t => (C t).bergman (P t) (Q t)) 0 0 := by
  refine (hasDerivAt_const (0 : ℂ) (b (P 0) (Q 0))).congr_of_eventuallyEq ?_
  filter_upwards [hP, hQ] with t ht hs
  rw [hC, ht, hs]

/-- A family of curves with constant forms: at fixed points, `δdu = 0`. -/
theorem hasDerivAt_holomorphicForm_of_const {ι : Type*} (C : ℂ → SpectralCurve ℂ ι) (u : ℂ → ℂ)
    (J : ∀ t, Fin (C t).genus) (hC : ∀ t (j : Fin (C t).genus), (C t).holomorphicForm j = u)
    {P : ℂ → ℂ} (hP : ∀ᶠ t in 𝓝 0, P t = P 0) :
    HasDerivAt (fun t => (C t).holomorphicForm (J t) (P t)) 0 0 := by
  refine (hasDerivAt_const (0 : ℂ) (u (P 0))).congr_of_eventuallyEq ?_
  filter_upwards [hP] with t ht
  rw [hC, ht]

/-- `δτ` of `τ_t = (t² + t) M` is `M`: the derivative is taken at `t = 0`. -/
theorem periodVariation_quadratic {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) :
    periodVariation (fun t => (t ^ 2 + t) • M) = M := by
  ext i j
  simp only [periodVariation, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((((hasDerivAt_pow 2 (0 : ℂ)).add (hasDerivAt_id' 0)).mul_const (M i j)).deriv).trans
    (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_add, one_mul])

/-- A constant family of period matrices has `δτ = 0`. -/
theorem periodVariation_const {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) :
    periodVariation (fun _ => M) = 0 := by
  ext i j; simp only [periodVariation, deriv_const', Matrix.of_apply, Matrix.zero_apply]

theorem periodVariation_linearTau : periodVariation linearTau = Matrix.of fun _ _ => 1 := by
  ext i j; simp only [periodVariation, linearTau, Matrix.of_apply, deriv_id'']

/-- With constant period matrices, `D_Ω = δ_Ω`. -/
theorem covariantVariation_const {g : ℕ} (M κ : Matrix (Fin g) (Fin g) ℂ)
    (F : ℂ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    covariantVariation (periodVariation fun _ => M) κ F = deriv (fun t => F t κ) 0 := by
  simp only [covariantVariation, lineDeriv, periodVariation_const, mul_zero, zero_mul, smul_zero,
      add_zero, deriv_const']

/-- `D_Ω (t + κ₀₀) = 1 + (κ δτ κ)₀₀ = 1 + 2 δτ₀₀ 2` for `κ = (2)`. -/
theorem covariantVariation_kappaTwo (δτ : Matrix (Fin 1) (Fin 1) ℂ) :
    covariantVariation δτ kappaTwo (fun t κ => t + κ 0 0) = 1 + 4 * δτ 0 0 := by
  have h2 : (fun s : ℂ => (0 : ℂ) + ((kappaTwo + s • (kappaTwo * δτ * kappaTwo) :
        Matrix (Fin 1) (Fin 1) ℂ) 0 0)) = fun s => 2 + s * (4 * δτ 0 0) := by
    funext s
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_one]
    simp only [kappaTwo, Matrix.of_apply, smul_eq_mul]
    ring
  simp only [covariantVariation, lineDeriv]
  rw [h2, ((hasDerivAt_id' (0 : ℂ)).add_const (kappaTwo 0 0)).deriv,
    (((hasDerivAt_id' (0 : ℂ)).mul_const (4 * δτ 0 0)).const_add (2 : ℂ)).deriv]
  ring

/-- `D_Ω (t + κ₀₀) = 1 + (κ δτ κ)₀₀ = 1 + 2·1·2 = 5` for `δτ` of `τ_t = (t)`, `κ = (2)`. -/
theorem covariantVariation_linear :
    covariantVariation (periodVariation linearTau) kappaTwo (fun t κ => t + κ 0 0) = 5 := by
  rw [covariantVariation_kappaTwo, periodVariation_linearTau]
  norm_num

/-- A `κ`-independent quantity only sees `δ_Ω`: `D_Ω t = 1` whatever `δτ` and `κ`. -/
theorem covariantVariation_time {g : ℕ} (δτ κ : Matrix (Fin g) (Fin g) ℂ) :
    covariantVariation δτ κ (fun t _ => t) = 1 := by
  simp only [covariantVariation, deriv_id'', lineDeriv, deriv_const', add_zero]

/-- `Res_{w→0} c/w = c`. -/
theorem residue_eq_of_eq_inv (c : ℂ) (f : ℂ → ℂ) (hf : ∀ w, w ≠ 0 → f w = c * w⁻¹) :
    residue f 0 = c := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hfg : EqOn f (fun w => c * (w - 0)⁻¹) (Metric.sphere 0 r) := fun w hw => by
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [Metric.mem_sphere, dist_self] at hw; exact hr.ne hw
    simp only [hf w hw0, sub_zero]
  rw [circleIntegral.integral_congr hr.le hfg, circleIntegral.integral_const_mul,
circleIntegral.integral_sub_inv_of_mem_ball (by simpa only [Metric.mem_ball, dist_self] using hr)]
  rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

/-- `Res_{z→0} h(z)/z = h(0)` for `h` holomorphic near `0` (Cauchy's formula). -/
theorem residue_eq_of_differentiableOn {f h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hf : ∀ z, z ≠ 0 → ‖z‖ < R → f z = h z / z) : residue f 0 = h 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [circleIntegral.integral_congr hr.1.le (g := fun z => (z - 0)⁻¹ • h z) fun z hz => by
      have hz' : ‖z‖ = r := by simpa using hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz'; linarith [hr.1]
      show f z = (z - 0)⁻¹ • h z
      rw [hf z hz0 (hz' ▸ hr.2), sub_zero, smul_eq_mul, div_eq_inv_mul]]
  rw [(hh.mono (Metric.closedBall_subset_ball hr.2)).circleIntegral_sub_inv_smul
    (Metric.mem_ball_self hr.1), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- Cauchy: `Res_{w→0} g(w)/w² = g'(0)` for `g` holomorphic near `0`. -/
theorem residue_eq_deriv {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 ε)) (hf : ∀ w, w ≠ 0 → f w = g w / w ^ 2) :
    residue f 0 = deriv g 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hcl : DiffContOnCl ℂ g (Metric.ball 0 r) :=
    hg.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hfg : EqOn f (fun z => (1 / (z - 0) ^ 2) • g z) (Metric.sphere 0 r) := fun w hw => by
    rw [hf w (Metric.ne_of_mem_sphere hw hr.1.ne')]; simp only [smul_eq_mul, sub_zero]; ring
  rw [circleIntegral.integral_congr hr.1.le hfg, hcl.deriv_eq_smul_circleIntegral hr.1,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

theorem coe_refl (z : ℂ) : (OpenPartialHomeomorph.refl ℂ : ℂ → ℂ) z = z := rfl

/-- The square-root chart of `x = z²` at `0`: the identity. -/
def sqChart : SimpleBranchChart (fun z : ℂ => z ^ 2) 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := by
    simpa only [chartAt_self_eq] using
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
  mem_source := trivial
  map_base := rfl
  neg_mem_target _ _ := trivial
  eq_sq q _ := by rw [coe_refl]; ring

/-- The branched test curve: `x = z²`, `y = z`, one branch point `0`, a kernel `b` with the pole
clauses, genus one with `du = 2 dz` (coefficient `z⁻¹` against `dx = 2z dz`), `Φ = 2z³/3`. -/
def branchCurve (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => z ^ 2) b) :
    SpectralCurve ℂ Unit where
  x z := z ^ 2
  y z := z
  meromorphicAt_x p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z ^ 2) _).meromorphicAt
  meromorphicAt_y p := by
    rw [coe_chart_symm, Function.comp_id]
    exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := by
    rw [coe_chart_symm, Function.comp_id, coe_chart, id]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨by fun_prop, by simp only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat,
          Nat.add_one_sub_one, pow_one, mul_zero, deriv_id'', mul_one]⟩
    · rintro ⟨-, h⟩
      have hp : p = 0 := by simpa only [differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat,
          Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, mul_eq_zero, OfNat.ofNat_ne_zero,
          false_or] using h
      exact ⟨(), hp.symm⟩
  branchChart _ := sqChart
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => z) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => z) 0 ≠ 0
    simp
  bergman := b
  bergman_symm := hb.symm
  bergman_diag := hb.bergman_diag
  bergman_offDiag := hb.bergman_offDiag
  genus := 1
  holomorphicForm _ z := z⁻¹
  holomorphicForm_analytic _ p := ⟨fun _ => 2, analyticAt_const, Eventually.of_forall fun z hz => by
    rw [coe_chart_symm, Function.comp_id, deriv_sq] at hz
    have hz0 : z ≠ 0 := fun h => hz (by rw [h, mul_zero])
    show ((extChartAt 𝓘(ℂ) p).symm z)⁻¹ *
      deriv ((fun z : ℂ => z ^ 2) ∘ (extChartAt 𝓘(ℂ) p).symm) z = 2
    rw [coe_chart_symm, Function.comp_id, id, deriv_sq, mul_comm 2 z, ← mul_assoc,
      inv_mul_cancel₀ hz0, one_mul]⟩
  primitive z := 2 / 3 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt ((fun z : ℂ => 2 / 3 * z ^ 3) ∘ (OpenPartialHomeomorph.refl ℂ).symm) _ z
    rw [coe_refl_symm, Function.comp_id]
    refine ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℂ)).congr_deriv ?_
    show _ = (OpenPartialHomeomorph.refl ℂ).symm z * (2 * z)
    rw [coe_refl_symm, id]
    ring

instance (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => z ^ 2) b) :
    NeZero (branchCurve b hb).genus :=
  ⟨one_ne_zero⟩

/-- Rauch's formula on the branched curve: for `Ω = c z⁻¹ dx`, `Ω du du / (dx dy) = 4c dz / z`,
so `δτ = 2πi · 4c = 8πi c`. -/
theorem rauchPeriodVariation_branchCurve (b hb) (c : ℂ) :
    (branchCurve b hb).rauchPeriodVariation (fun z => c * z⁻¹) =
      Matrix.of fun _ _ => 8 * π * I * c := by
  ext j k
  simp only [rauchPeriodVariation, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
  rw [residue_eq_of_eq_inv (4 * c)]
  · ring
  intro w hw
  show c * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ *
      ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ *
      (2 * w) ^ 2 / deriv ((fun z : ℂ => z) ∘ (OpenPartialHomeomorph.refl ℂ).symm) w = _
  rw [coe_refl_symm, Function.comp_id, id, deriv_id'']
  field_simp
  ring

theorem sub_ne_zero_of_norm_lt {w p : ℂ} (h : ‖w‖ < ‖p‖) : w - p ≠ 0 := by
  intro h0
  rw [sub_eq_zero.1 h0] at h
  exact lt_irrefl _ h

/-- Rauch's `δB` on the branched curve with the kernel of the sphere, along `Ω = c z⁻¹ dx`:
`Ω(z) B(z, p) B(z, q) / (dx dy) = c dz / (4 z p q (z - p)² (z - q)²)`, so
`δB(p, q) = c / (4 p³ q³)` against `dx(p) dx(q)`, for `p, q ≠ 0`. -/
theorem rauchBergmanVariation_branchCurve (c : ℂ) {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (branchCurve bAiry isPlaneKernel_bAiry).rauchBergmanVariation (fun z => c * z⁻¹) p q =
      c / (4 * p ^ 3 * q ^ 3) := by
  simp only [rauchBergmanVariation, Finset.univ_unique, Finset.sum_singleton]
  have hR : 0 < min ‖p‖ ‖q‖ := lt_min (norm_pos_iff.2 hp) (norm_pos_iff.2 hq)
  have hh : DifferentiableOn ℂ
      (fun w : ℂ => c * (4 * p * q)⁻¹ * ((w - p) ^ 2)⁻¹ * ((w - q) ^ 2)⁻¹)
      (Metric.ball 0 (min ‖p‖ ‖q‖)) := by
    intro w hw
    have hw' : ‖w‖ < min ‖p‖ ‖q‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw
    have h1 : w - p ≠ 0 := sub_ne_zero_of_norm_lt (lt_of_lt_of_le hw' (min_le_left _ _))
    have h2 : w - q ≠ 0 := sub_ne_zero_of_norm_lt (lt_of_lt_of_le hw' (min_le_right _ _))
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [h1, h2])
  rw [residue_eq_of_differentiableOn hR hh ?_]
  · show c * (4 * p * q)⁻¹ * ((0 - p) ^ 2)⁻¹ * ((0 - q) ^ 2)⁻¹ = c / (4 * p ^ 3 * q ^ 3)
    ring
  · intro w hw0 hw
    have h1 : w - p ≠ 0 := sub_ne_zero_of_norm_lt (lt_of_lt_of_le hw (min_le_left _ _))
    have h2 : w - q ≠ 0 := sub_ne_zero_of_norm_lt (lt_of_lt_of_le hw (min_le_right _ _))
    show c * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ *
        bAiry ((OpenPartialHomeomorph.refl ℂ).symm w) p *
        bAiry ((OpenPartialHomeomorph.refl ℂ).symm w) q * (2 * w) ^ 2 /
        deriv ((fun z : ℂ => z) ∘ (OpenPartialHomeomorph.refl ℂ).symm) w =
      c * (4 * p * q)⁻¹ * ((w - p) ^ 2)⁻¹ * ((w - q) ^ 2)⁻¹ / w
    rw [coe_refl_symm, Function.comp_id, id, deriv_id'']
    unfold bAiry
    field_simp
    ring

/-- Rauch's `δdu` on the branched curve with the kernel of the sphere, along `Ω = c z⁻¹ dx`:
`Ω(z) B(z, p) du(z) / (dx dy) = c dz / (z p (z - p)²)`, so `δdu(p) = c / p³` against `dx(p)`,
for `p ≠ 0`. -/
theorem rauchHolomorphicFormVariation_branchCurve (c : ℂ) (j) {p : ℂ} (hp : p ≠ 0) :
    (branchCurve bAiry isPlaneKernel_bAiry).rauchHolomorphicFormVariation (fun z => c * z⁻¹) j p =
      c / p ^ 3 := by
  simp only [rauchHolomorphicFormVariation, Finset.univ_unique, Finset.sum_singleton]
  have hh : DifferentiableOn ℂ (fun w : ℂ => c * p⁻¹ * ((w - p) ^ 2)⁻¹) (Metric.ball 0 ‖p‖) := by
    intro w hw
    have hw' : ‖w‖ < ‖p‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hw
    have h1 : w - p ≠ 0 := sub_ne_zero_of_norm_lt hw'
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [h1])
  rw [residue_eq_of_differentiableOn (norm_pos_iff.2 hp) hh ?_]
  · show c * p⁻¹ * ((0 - p) ^ 2)⁻¹ = c / p ^ 3
    ring
  · intro w hw0 hw
    have h1 : w - p ≠ 0 := sub_ne_zero_of_norm_lt hw
    show c * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ *
        bAiry ((OpenPartialHomeomorph.refl ℂ).symm w) p *
        ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ * (2 * w) ^ 2 /
        deriv ((fun z : ℂ => z) ∘ (OpenPartialHomeomorph.refl ℂ).symm) w =
      c * p⁻¹ * ((w - p) ^ 2)⁻¹ / w
    rw [coe_refl_symm, Function.comp_id, id, deriv_id'']
    unfold bAiry
    field_simp
    ring

/-- For `y = 1/z`, `y dx = 2 dz / z` has a pole at `0`. -/
theorem isPoleOfYdx_inv :
    (curve (fun z => z⁻¹) (fun _ => (analyticAt_id.meromorphicAt).inv) bPole
      isPlaneKernel_bPole).IsPoleOfYdx 0 := by
  have h : meromorphicOrderAt (fun z : ℂ => z⁻¹ * 2) 0 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
    exact ⟨fun _ => 2, analyticAt_const, two_ne_zero,
      Eventually.of_forall fun z => by
        simp only [sub_zero, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, smul_eq_mul]⟩
  simp only [IsPoleOfYdx, curve, coe_chart_symm, coe_chart, Function.comp_id, id, deriv_two_mul,
    h]
  decide

/-- For `y = 1`, `y dx = 2 dz` has no pole at `0` (order `0` is not negative). -/
theorem not_isPoleOfYdx_one :
    ¬ (curve (fun _ => 1) (fun _ => analyticAt_const.meromorphicAt) bPole
      isPlaneKernel_bPole).IsPoleOfYdx 0 := by
  simp only [IsPoleOfYdx, curve, coe_chart_symm, coe_chart, Function.comp_id, id, deriv_two_mul,
    not_lt]
  exact (analyticAt_const (v := (1 : ℂ) * 2)).meromorphicOrderAt_nonneg

theorem variationAt_x : variationAt (fun (_ : ℂ) (z : ℂ) => 2 * z) = fun _ => 0 := by
  funext q; simp only [variationAt, differentiableAt_const, deriv_fun_mul, deriv_const', zero_mul,
      mul_zero, add_zero]

theorem variationAt_y (v : ℂ → ℂ) : variationAt (fun (t : ℂ) (z : ℂ) => -(t * v z)) = -v := by
  funext q; simp only [variationAt, deriv.fun_neg', differentiableAt_fun_id, differentiableAt_const,
      deriv_fun_mul, deriv_id'', one_mul, deriv_const', mul_zero, add_zero, Pi.neg_apply]

/-- The family `x_t = 2z`, `y_t = -t v(z)`. -/
def lineFamily (v : ℂ → ℂ) (hv : Differentiable ℂ v) : SpectralCurveDeformation ℂ where
  x _ z := 2 * z
  y t z := -(t * v z)
  meromorphicAt_x t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z) _).meromorphicAt
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (analyticAt_const.mul (hv.analyticAt _)).neg.meromorphicAt
  analyticAt_x := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_const.mul analyticAt_snd
  analyticAt_y := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact (analyticAt_fst.mul ((hv.analyticAt p).comp_of_eq analyticAt_snd rfl)).neg
  meromorphicAt_variationAt_x p := by
    rw [variationAt_x]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_y, coe_chart_symm, Function.comp_id]
    exact (hv.analyticAt _).neg.meromorphicAt

theorem lineFamily_variationForm (v : ℂ → ℂ) (hv : Differentiable ℂ v) (p : ℂ) :
    (lineFamily v hv).variationForm p = v p * 2 := by
  show -(variationAt (fun (t : ℂ) (z : ℂ) => -(t * v z)) p *
      deriv ((fun z : ℂ => 2 * z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt (fun (_ : ℂ) (z : ℂ) => 2 * z) p *
      deriv ((fun z : ℂ => -(0 * v z)) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) =
    v p * 2
  rw [variationAt_y, variationAt_x, coe_chart_symm, coe_chart]
  show -((-v) p * deriv (fun z : ℂ => 2 * z) p -
    (fun _ : ℂ => (0 : ℂ)) p * deriv (fun z : ℂ => -(0 * v z)) p) = v p * 2
  rw [deriv_two_mul]; simp only [Pi.neg_apply, neg_mul, zero_mul, neg_zero, deriv_const', mul_zero,
      sub_zero, neg_neg]

/-- The test curves `E_t` of the line family: `x = 2z`, `y_t = -t v`. -/
def lineCurve (v : ℂ → ℂ) (hv : Differentiable ℂ v) (b : ℂ → ℂ → ℂ)
    (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) (t : ℂ) : SpectralCurve ℂ Empty :=
  curve (fun z => -(t * v z)) (fun p => (analyticAt_const.mul (hv.analyticAt p)).neg.meromorphicAt)
    b hb

/-- The line family `y_t = -t η`, with the test curves `E_t`, is a deformation of the test curve
along `η` (`Ω = η dx`, checked against the chart, where `dx = 2 dz`). -/
theorem exists_lineDeformation (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b)
    (η : ℂ → ℂ) (hη : Differentiable ℂ η) :
    ∃ E : (curve₀ b hb).Deformation η, E.family = lineFamily η hη ∧ E.curve = lineCurve η hη b hb :=
  ⟨{ curve := lineCurve η hη b hb
     curve_zero := by
       simp only [lineCurve, zero_mul, neg_zero]
     genus_curve _ := rfl
     family := lineFamily η hη
     x_curve _ := rfl
     y_curve _ := rfl
     variationForm_eq := ⟨univ, isOpen_univ, dense_univ, fun p _ => by
       rw [lineFamily_variationForm, coe_chart_symm, coe_chart]
       show η p * 2 = η p * deriv (fun z : ℂ => 2 * z) p
       rw [deriv_two_mul]⟩
     hasDerivAt_bergman _ _ _ _ hP hQ _ _ _ := by
       rw [rauchBergmanVariation_curve]
       exact hasDerivAt_bergman_of_const _ b (fun _ => rfl) (eventually_eq_of_two_mul hP)
         (eventually_eq_of_two_mul hQ)
     hasDerivAt_holomorphicForm _ _ _ hP _ := by
       rw [rauchHolomorphicFormVariation_curve]
       exact hasDerivAt_holomorphicForm_of_const _ (fun _ => 1) _ (fun _ _ => rfl)
         (eventually_eq_of_two_mul hP) }, rfl, rfl⟩

/-- The constant family is a deformation along `η = 0`. -/
theorem exists_trivialDeformation (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) :
    ∃ E : (curve₀ b hb).Deformation 0, E.family = lineFamily 0 (differentiable_const 0) := by
  obtain ⟨E, hE, -⟩ := exists_lineDeformation b hb (fun _ => 0) (differentiable_const 0)
  exact ⟨E, hE⟩

/-- The line deformation of the test curve along `η`. -/
def lineDeformation (b : ℂ → ℂ → ℂ) (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) (η : ℂ → ℂ)
    (hη : Differentiable ℂ η) : (curve₀ b hb).Deformation η :=
  (exists_lineDeformation b hb η hη).choose

theorem lineDeformation_family (b hb η hη) :
    (lineDeformation b hb η hη).family = lineFamily η hη :=
  (exists_lineDeformation b hb η hη).choose_spec.1

theorem lineDeformation_curve (b hb η hη) :
    (lineDeformation b hb η hη).curve = lineCurve η hη b hb :=
  (exists_lineDeformation b hb η hη).choose_spec.2

/-- A genus-one `κ` read on a curve `C` of genus one. -/
def kappaOn {ι : Type*} (C : SpectralCurve ℂ ι) (h : 1 = C.genus)
    (κ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin C.genus) (Fin C.genus) ℂ :=
  Matrix.reindex (finCongr h) (finCongr h) κ

theorem modifiedBergman_kappaOn {ι : Type*} (C : SpectralCurve ℂ ι) (h : 1 = C.genus)
    (κ : Matrix (Fin 1) (Fin 1) ℂ) (p q : ℂ) :
    C.modifiedBergman (kappaOn C h κ) p q = C.bergman p q + 2 * π * I *
      (C.holomorphicForm (Fin.cast h 0) p * κ 0 0 * C.holomorphicForm (Fin.cast h 0) q) := by
  show C.bergman p q + 2 * π * I * ∑ i, ∑ j,
    C.holomorphicForm i p * kappaOn C h κ i j * C.holomorphicForm j q = _
  rw [← (finCongr h).sum_comp, Fin.sum_univ_one, ← (finCongr h).sum_comp, Fin.sum_univ_one]
  simp only [kappaOn, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_apply]
  rfl

/-- Eq. (5-8) on the test curve (no branch points, so the residue sum is empty) at fixed points
(`x_t = 2z`): along every deformation, `D_Ω B_κ(p, q) = 0` for `p ≠ q`. Rauch's law for the
kernels and forms of `E_t` excludes a kernel drifting with `t` (`B_t = b + t` would give `1`). -/
theorem covariantVariation_modifiedBergman_curve {y hy} (b hb) (η : ℂ → ℂ)
    (E : (curve y hy b hb).Deformation η) (hx : ∀ t, E.family.x t = fun z => 2 * z)
    (κ : Matrix (Fin 1) (Fin 1) ℂ) {p q : ℂ} (hpq : p ≠ q) :
    covariantVariation ((curve y hy b hb).rauchPeriodVariation η) κ
      (fun t κ' => (E.curve t).modifiedBergman (kappaOn (E.curve t) (E.genus_curve t).symm κ')
        p q) = 0 := by
  have hfix : ∀ z : ℂ, ∀ᶠ t in 𝓝 (0 : ℂ), (E.curve t).x z = (curve y hy b hb).x z :=
    fun z => Eventually.of_forall fun t => by rw [E.x_curve, hx]; rfl
  have hB := E.hasDerivAt_bergman (fun _ => p) (fun _ => q) continuousAt_const
    continuousAt_const (hfix p) (hfix q) (not_mem_range_branchPoint _ _ _ _ _)
    (not_mem_range_branchPoint _ _ _ _ _) hpq
  have hu := fun z => E.hasDerivAt_holomorphicForm 0 (fun _ => z) continuousAt_const (hfix z)
    (not_mem_range_branchPoint _ _ _ _ _)
  rw [rauchBergmanVariation_curve] at hB
  simp only [rauchHolomorphicFormVariation_curve] at hu
  unfold covariantVariation
  rw [rauchPeriodVariation_curve]
  erw [Matrix.mul_zero, Matrix.zero_mul, lineDeriv_zero, add_zero]
  refine Eq.trans (congrArg (deriv · 0) (funext fun t => modifiedBergman_kappaOn _ _ _ _ _))
    ((hB.add ((((hu p).mul_const (κ 0 0)).mul (hu q)).const_mul (2 * π * I))).deriv.trans ?_)
  simp only [Fin.isValue, zero_mul, mul_zero, add_zero]

theorem variationAt_shift (u v : ℂ → ℂ) :
    variationAt (fun (t : ℂ) (z : ℂ) => u z - t * v z) = -v := by
  funext q
  simp only [variationAt, Pi.neg_apply]
  exact ((hasDerivAt_id' (0 : ℂ)).mul_const (v q)).const_sub (u q) |>.deriv.trans (by ring)

/-- The family `x_t = 2z`, `y_t = u - t v`, for `u`, `v` meromorphic and holomorphic off a finite
set. -/
def shiftFamily (u v : ℂ → ℂ) (hu : ∀ p, MeromorphicAt u p) (hv : ∀ p, MeromorphicAt v p)
    (s : Set ℂ) (hs : s.Finite) (huv : ∀ p ∉ s, AnalyticAt ℂ u p ∧ AnalyticAt ℂ v p) :
    SpectralCurveDeformation ℂ where
  x _ z := 2 * z
  y t z := u z - t * v z
  meromorphicAt_x t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z) _).meromorphicAt
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (hu p).fun_sub ((MeromorphicAt.const _ p).fun_mul (hv p))
  analyticAt_x := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_const.mul analyticAt_snd
  analyticAt_y := by
    filter_upwards [hs.compl_mem_codiscrete] with p hp
    rw [coe_chart_symm, coe_chart]
    exact ((huv p hp).1.comp_of_eq analyticAt_snd rfl).sub
      (analyticAt_fst.mul ((huv p hp).2.comp_of_eq analyticAt_snd rfl))
  meromorphicAt_variationAt_x p := by
    rw [variationAt_x]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_shift, coe_chart_symm, Function.comp_id]
    exact (hv p).neg

theorem shiftFamily_variationForm (u v hu hv s hs huv) (p : ℂ) :
    (shiftFamily u v hu hv s hs huv).variationForm p = v p * 2 := by
  show -(variationAt (fun (t : ℂ) (z : ℂ) => u z - t * v z) p *
      deriv ((fun z : ℂ => 2 * z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt (fun (_ : ℂ) (z : ℂ) => 2 * z) p *
      deriv ((fun z : ℂ => u z - 0 * v z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) =
    v p * 2
  rw [variationAt_shift, variationAt_x, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_two_mul]
  simp only [Pi.neg_apply, neg_mul, zero_mul, sub_zero, CompTriple.comp_eq, neg_neg]

/-- The shift family `y_t = u - t v`, with the test curves of `y_t`, is a deformation of the test
curve of `u` along any `η` equal to `v` on a dense open set. -/
theorem exists_shiftDeformation (u v hu hv s hs huv) (b : ℂ → ℂ → ℂ)
    (hb : IsPlaneKernel (fun z : ℂ => 2 * z) b) (η : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUd : Dense U)
    (hηv : ∀ p ∈ U, η p = v p) :
    ∃ E : (curve u hu b hb).Deformation η, E.family = shiftFamily u v hu hv s hs huv ∧
      ∀ t, (E.curve t).y = fun z => u z - t * v z :=
  ⟨{ curve := fun t => curve (fun z => u z - t * v z)
       (fun p => (hu p).fun_sub ((MeromorphicAt.const _ p).fun_mul (hv p))) b hb
     curve_zero := by
       congr 1
       funext z
       ring
     genus_curve _ := rfl
     family := shiftFamily u v hu hv s hs huv
     x_curve _ := rfl
     y_curve _ := rfl
     variationForm_eq := ⟨U, hU, hUd, fun p hp => by
       rw [shiftFamily_variationForm, hηv p hp, coe_chart_symm, coe_chart]
       show v p * 2 = v p * deriv (fun z : ℂ => 2 * z) p
       rw [deriv_two_mul]⟩
     hasDerivAt_bergman _ _ _ _ hP hQ _ _ _ := by
       rw [rauchBergmanVariation_curve]
       exact hasDerivAt_bergman_of_const _ b (fun _ => rfl) (eventually_eq_of_two_mul hP)
         (eventually_eq_of_two_mul hQ)
     hasDerivAt_holomorphicForm _ _ _ hP _ := by
       rw [rauchHolomorphicFormVariation_curve]
       exact hasDerivAt_holomorphicForm_of_const _ (fun _ => 1) _ (fun _ _ => rfl)
         (eventually_eq_of_two_mul hP) }, rfl, fun _ => rfl⟩

/-- `Ω = B_κ(·, q)` is the modified kernel: `1/(4 (p - q)²) + 2πi κ₀₀` for the kernel of the
sphere `bPole`, `du = 1`. -/
theorem loopInsertionForm_apply (κ : Matrix (Fin 1) (Fin 1) ℂ) (p q : ℂ) :
    (curve₀ bPole isPlaneKernel_bPole).loopInsertionForm κ q p =
      bPole p q + 2 * π * I * κ 0 0 := by
  simp only [loopInsertionForm, modifiedBergman_curve, Fin.isValue]

/-- At `κ = 0`, `Ω = B(·, q)` is the unmodified kernel. -/
theorem loopInsertionForm_zero (p q : ℂ) :
    (curve₀ bPole isPlaneKernel_bPole).loopInsertionForm
      (0 : Matrix (Fin 1) (Fin 1) ℂ) q p = bPole p q := by
  simp only [loopInsertionForm, modifiedBergman_curve, Matrix.zero_apply, mul_zero, add_zero]

/-- On the branched curve with the kernel of the sphere,
`Ω = B_κ(·, 1) = B(z, 1) + 2πi z⁻¹ κ₀₀ dx = (1/(4z(z - 1)²) + 4πi z⁻¹) dx` at `κ = (2)`. -/
theorem loopInsertionForm_branchCurve :
    (branchCurve bAiry isPlaneKernel_bAiry).loopInsertionForm kappaTwo 1 =
      fun z => bAiry z 1 + 4 * π * I * z⁻¹ := by
  funext z
  show bAiry z 1 + 2 * π * I * ∑ i : Fin 1, ∑ j : Fin 1, z⁻¹ * kappaTwo i j * 1⁻¹ = _
  simp only [kappaTwo, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, inv_one, mul_one]
  ring

/-- Rauch's formula for the loop insertion form on the branched curve with the kernel of the
sphere: `Ω du du / (dx dy) = 4 (Ω/dx) dz = (1/(z - 1)² + 16πi) dz / z`, so
`δτ = 2πi (1 + 16πi)`. The term `1` is the kernel's own `B(z, 1)`. -/
theorem rauchPeriodVariation_loopInsertionForm_branchCurve :
    (branchCurve bAiry isPlaneKernel_bAiry).rauchPeriodVariation
        (fun z => bAiry z 1 + 4 * π * I * z⁻¹) =
      Matrix.of fun _ _ => 2 * π * I * (1 + 16 * π * I) := by
  ext j k
  simp only [rauchPeriodVariation, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
  have hh : DifferentiableOn ℂ (fun w : ℂ => ((w - 1) ^ 2)⁻¹ + 16 * π * I) (Metric.ball 0 1) := by
    intro w hw
    have hne : w - 1 ≠ 0 := by
      intro h
      have h1 : w = 1 := sub_eq_zero.1 h
      rw [h1] at hw
      simp at hw
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [hne])
  rw [residue_eq_of_differentiableOn one_pos hh]
  · norm_num
  · intro w hw0 hw1
    have hne : w - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h, norm_one] at hw1
      exact lt_irrefl _ hw1
    show (bAiry ((OpenPartialHomeomorph.refl ℂ).symm w) 1 +
          4 * π * I * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹) *
        ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ * ((OpenPartialHomeomorph.refl ℂ).symm w)⁻¹ *
        (2 * w) ^ 2 / deriv ((fun z : ℂ => z) ∘ (OpenPartialHomeomorph.refl ℂ).symm) w =
      (((w - 1) ^ 2)⁻¹ + 16 * π * I) / w
    rw [coe_refl_symm, Function.comp_id, id, deriv_id'']
    unfold bAiry
    field_simp
    ring

/-- On the branched curve with the kernel of the sphere, `Ω = B_κ(·, 1)` at `κ = (2)`, so
Rauch's `δτ = 2πi (1 + 16πi)`, and `D_B (t + κ₀₀) = 1 + 4 δτ` along any such deformation. -/
theorem loopInsertion_linear
    (hq : (1 : ℂ) ∉ Set.range (branchCurve bAiry isPlaneKernel_bAiry).branchPoint)
    (E : (branchCurve bAiry isPlaneKernel_bAiry).Deformation
      ((branchCurve bAiry isPlaneKernel_bAiry).loopInsertionForm kappaTwo 1)) :
    (branchCurve bAiry isPlaneKernel_bAiry).loopInsertion kappaTwo 1 hq E
        (fun t κ => t + κ 0 0) =
      1 + 4 * (2 * π * I * (1 + 16 * π * I)) := by
  simp only [loopInsertion, loopInsertionForm_branchCurve,
    rauchPeriodVariation_loopInsertionForm_branchCurve]
  exact (covariantVariation_kappaTwo _).trans rfl

/-- Along any loop-insertion deformation of the test curve (no branch points, so `δτ = 0`),
`D_B (t + κ₀₀) = 1`. -/
theorem loopInsertion_curve (q : ℂ) (b hb)
    (E : (curve₀ b hb).Deformation ((curve₀ b hb).loopInsertionForm kappaTwo q)) :
    (curve₀ b hb).loopInsertion kappaTwo q (not_mem_range_branchPoint q _ _ b hb) E
      (fun t κ => t + κ 0 0) = 1 := by
  simp only [loopInsertion, rauchPeriodVariation_curve]
  exact (covariantVariation_kappaTwo 0).trans (by rw [Matrix.zero_apply, mul_zero, add_zero])

/-- A loop-insertion deformation of the test curve with the kernel of the sphere: the family
`y_t = -t B_κ(·, q)` (a double pole at `q`), with the test curves of `y_t`, deforms `y = 0` along
`Ω = B_κ(·, q)` at `κ = (2)`. -/
theorem exists_loopInsertionDeformation (q : ℂ) :
    ∃ E : (curve₀ bPole isPlaneKernel_bPole).Deformation
        ((curve₀ bPole isPlaneKernel_bPole).loopInsertionForm kappaTwo q),
      ∀ t, (E.curve t).y = fun z => 0 - t * (bPole z q + 2 * π * I * kappaTwo 0 0) := by
  have hne : ∀ p : ℂ, p ∉ ({q} : Set ℂ) → (4 : ℂ) * (p - q) ^ 2 ≠ 0 := fun p hp =>
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.2 hp))
  have hm : ∀ p : ℂ, MeromorphicAt (fun z : ℂ => bPole z q + 2 * π * I * kappaTwo 0 0) p :=
    fun p =>
      ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => 4 * (z - q) ^ 2) p).meromorphicAt.inv).fun_add
        (MeromorphicAt.const _ p)
  obtain ⟨E, -, hE⟩ := exists_shiftDeformation (fun _ => 0)
    (fun z => bPole z q + 2 * π * I * kappaTwo 0 0) meromorphicAt_zero hm {q} (Set.toFinite _)
    (fun p hp => ⟨analyticAt_const,
      ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => 4 * (z - q) ^ 2) p).inv (hne p hp)).add
        analyticAt_const⟩)
    bPole isPlaneKernel_bPole
    ((curve₀ bPole isPlaneKernel_bPole).loopInsertionForm kappaTwo q) univ isOpen_univ dense_univ
    fun p _ => loopInsertionForm_apply kappaTwo p q
  exact ⟨E, hE⟩

/-- Non-vacuity: on the exhibited deformation `y_t = -t B_κ(·, q)`, `D_B (t + κ₀₀) = 1`. -/
theorem loopInsertion_line (q : ℂ) :
    (curve₀ bPole isPlaneKernel_bPole).loopInsertion kappaTwo q
      (not_mem_range_branchPoint q _ _ _ _)
      (exists_loopInsertionDeformation q).choose (fun t κ => t + κ 0 0) = 1 :=
  loopInsertion_curve q _ _ _

/-- `Ω = -2πi du` on the test curve (`du = 1` against `dx`). -/
theorem fillingFractionForm_apply (p : ℂ) :
    (curve₀ bPole isPlaneKernel_bPole).fillingFractionForm 0 p = -(2 * π * I) := by
  show -(2 * π * I) * (1 : ℂ) = _
  ring

/-- The deformation `y_t = 2πi t` (so `δy|_x dx = 2πi du = -Ω`) is one along `-2πi du`. -/
theorem exists_fillingFractionDeformation :
    ∃ E : (curve₀ bPole isPlaneKernel_bPole).Deformation
        ((curve₀ bPole isPlaneKernel_bPole).fillingFractionForm 0),
      ∀ t z, E.family.y t z = 2 * π * I * t := by
  have hd : Differentiable ℂ ((curve₀ bPole isPlaneKernel_bPole).fillingFractionForm 0) := by
    rw [show (curve₀ bPole isPlaneKernel_bPole).fillingFractionForm 0 =
        fun _ => -(2 * π * I) from funext fillingFractionForm_apply]
    fun_prop
  refine ⟨lineDeformation _ _ _ hd, fun t z => ?_⟩
  rw [lineDeformation_family]
  simp only [lineFamily, fillingFractionForm_apply]
  ring

/-- On the branched curve `Ω = -2πi du = -2πi z⁻¹ dx`, so Rauch's `δτ = 8πi · (-2πi)`, and
`D_{-2πi du} (t + κ₀₀) = 1 + 4 δτ` at `κ = (2)` along any such deformation. -/
theorem fillingFractionVariation_linear (b hb)
    (E : (branchCurve b hb).Deformation ((branchCurve b hb).fillingFractionForm 0)) :
    (branchCurve b hb).fillingFractionVariation kappaTwo 0 E (fun t κ => t + κ 0 0) =
      1 + 4 * (8 * π * I * -(2 * π * I)) := by
  have hη : (branchCurve b hb).fillingFractionForm 0 = fun z => -(2 * π * I) * z⁻¹ := rfl
  simp only [fillingFractionVariation, hη, rauchPeriodVariation_branchCurve]
  exact (covariantVariation_kappaTwo _).trans rfl

/-- `w⁻¹` is not holomorphic at `0`: otherwise `w · w⁻¹` would be continuous at `0`, but it
is `1` off `0` and `0` at `0`. -/
theorem not_analyticAt_inv_zero : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹) 0 := by
  intro h
  have : (𝓝[≠] (0 : ℂ)).NeBot := Module.punctured_nhds_neBot ℝ ℂ 0
  have h1 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 (0 * (0 : ℂ)⁻¹)) :=
    (continuousAt_id.mul h.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun w hw =>
        (mul_inv_cancel₀ (Set.mem_compl_singleton_iff.1 hw)).symm)
  have := tendsto_nhds_unique h1 h2
  simp at this

/-- A chart of the maximal analytic atlas of `ℂ` is holomorphic on its source. -/
theorem analyticAt_of_mem_maximalAtlas {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ) {z : ℂ} (hz : z ∈ e.source) :
    AnalyticAt ℂ e z := by
  have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source := contMDiffOn_of_mem_maximalAtlas he
  rw [contMDiffOn_iff_contDiffOn] at h1
  exact (h1.contDiffAt (e.open_source.mem_nhds hz)).analyticAt

/-- In the coordinate of `ℂ`, the `y` of a spectral curve on `ℂ` is holomorphic at each branch
point: `analyticAt_y_branchPoint` read through the square-root chart, which is holomorphic. -/
theorem analyticAt_y_branchPoint_plane {ι : Type*} (S : SpectralCurve ℂ ι) (i : ι) :
    AnalyticAt ℂ S.y (S.branchPoint i) := by
  have hC : AnalyticAt ℂ (S.branchChart i).chart (S.branchPoint i) :=
    analyticAt_of_mem_maximalAtlas (S.branchChart i).mem_maximalAtlas (S.branchChart i).mem_source
  have h := (S.analyticAt_y_branchPoint i).comp_of_eq hC (S.branchChart i).map_base
  refine h.congr ?_
  filter_upwards [(S.branchChart i).chart.open_source.mem_nhds (S.branchChart i).mem_source]
    with q hq
  show S.y ((S.branchChart i).chart.symm ((S.branchChart i).chart q)) = S.y q
  rw [(S.branchChart i).chart.left_inv hq]

/-- Failing case: `x = z²`, `y = z + c/z` with `c ≠ 0` are the `x`, `y` of no spectral curve on
`ℂ`: `0` is a branch point and `y` has a pole there. -/
theorem branchShift_not_spectralCurve {ι : Type*} (S : SpectralCurve ℂ ι) {c : ℂ} (hc : c ≠ 0)
    (hx : S.x = fun z => z ^ 2) : S.y ≠ fun z => z + c * z⁻¹ := by
  intro hy
  have h0 : (0 : ℂ) ∈ Set.range S.branchPoint := by
    rw [S.mem_range_branchPoint, hx, coe_chart_symm, Function.comp_id, coe_chart, id, deriv_sq,
      mul_zero]
    exact ⟨by fun_prop, rfl⟩
  obtain ⟨i, hi⟩ := h0
  have h := analyticAt_y_branchPoint_plane S i
  rw [hi, hy] at h
  exact not_analyticAt_inv_zero (((analyticAt_const (v := c⁻¹)).mul (h.sub analyticAt_id)).congr
    (Eventually.of_forall fun w => by
      show c⁻¹ * (w + c * w⁻¹ - w) = w⁻¹
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hc]))

theorem variationAt_sq : variationAt (fun (_ : ℂ) (z : ℂ) => z ^ 2) = fun _ => 0 := by
  funext q; simp only [variationAt, differentiableAt_const, deriv_fun_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, deriv_const', mul_zero]

theorem variationAt_branchShift (c : ℂ) :
    variationAt (fun (t : ℂ) (z : ℂ) => z + c * t * z⁻¹) = fun z => c * z⁻¹ := by
  funext q
  simp only [variationAt]
  exact ((((hasDerivAt_id' (0 : ℂ)).const_mul c).mul_const q⁻¹).const_add q).deriv.trans
    (by ring)

/-- The family `x_t = z²`, `y_t = z + c t / z` on the branched test curve. -/
def branchShiftFamily (c : ℂ) : SpectralCurveDeformation ℂ where
  x _ z := z ^ 2
  y t z := z + c * t * z⁻¹
  meromorphicAt_x t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z ^ 2) _).meromorphicAt
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact analyticAt_id.meromorphicAt.fun_add
      ((MeromorphicAt.const _ p).fun_mul analyticAt_id.meromorphicAt.inv)
  analyticAt_x := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_snd.pow 2
  analyticAt_y := by
    filter_upwards [(Set.toFinite ({0} : Set ℂ)).compl_mem_codiscrete] with p hp
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_snd.add ((analyticAt_const.mul analyticAt_fst).mul (analyticAt_snd.inv hp))
  meromorphicAt_variationAt_x p := by
    rw [variationAt_sq]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_branchShift, coe_chart_symm, Function.comp_id]
    exact (MeromorphicAt.const _ p).fun_mul analyticAt_id.meromorphicAt.inv

theorem branchShiftFamily_variationForm (c p : ℂ) :
    (branchShiftFamily c).variationForm p = -c * p⁻¹ * (2 * p) := by
  show -(variationAt (fun (t : ℂ) (z : ℂ) => z + c * t * z⁻¹) p *
      deriv ((fun z : ℂ => z ^ 2) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt (fun (_ : ℂ) (z : ℂ) => z ^ 2) p *
      deriv ((fun z : ℂ => z + c * 0 * z⁻¹) ∘ (extChartAt 𝓘(ℂ) p).symm)
        (extChartAt 𝓘(ℂ) p p)) = _
  rw [variationAt_branchShift, variationAt_sq, coe_chart_symm, coe_chart, Function.comp_id, id]
  simp only [deriv_pow_field, zero_mul, sub_zero]
  ring

/-- Failing case: the family `x_t = z²`, `y_t = z + c t / z` with `c ≠ 0` is the family of no
deformation, of any curve along any form: its member at `t = 1` would be a spectral curve with
`y = z + c/z`. -/
theorem not_deformation_branchShiftFamily {ι : Type*} [Fintype ι] (S : SpectralCurve ℂ ι)
    (η : ℂ → ℂ) (E : S.Deformation η) {c : ℂ} (hc : c ≠ 0) : E.family ≠ branchShiftFamily c := by
  intro hE
  refine branchShift_not_spectralCurve (E.curve 1) (c := c * 1) (mul_ne_zero hc one_ne_zero) ?_ ?_
  · exact (E.x_curve 1).trans (congrArg (fun F : SpectralCurveDeformation ℂ => F.x 1) hE)
  · exact (E.y_curve 1).trans (congrArg (fun F : SpectralCurveDeformation ℂ => F.y 1) hE)

/-- On `x = z²`, fixing `x` fixes a point `P 0 ≠ 0` moving continuously. -/
theorem eventually_eq_of_sq {P : ℂ → ℂ} (hc : ContinuousAt P 0) (h0 : P 0 ≠ 0)
    (h : ∀ᶠ t in 𝓝 0, P t ^ 2 = P 0 ^ 2) : ∀ᶠ t in 𝓝 (0 : ℂ), P t = P 0 := by
  have hpos : 0 < ‖P 0‖ := norm_pos_iff.2 h0
  filter_upwards [h, hc.eventually (Metric.ball_mem_nhds (P 0) hpos)] with t ht hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h1 | h1
  · exact h1
  · rw [h1, dist_eq_norm, show -P 0 - P 0 = -(2 * P 0) by ring, norm_neg,
      norm_mul, Complex.norm_two] at hb
    linarith

/-- The hypothesis `hq` of `loopInsertion_linear` holds: `1` is not the branch point. -/
theorem one_not_mem_range_branchPoint :
    (1 : ℂ) ∉ Set.range (branchCurve bAiry isPlaneKernel_bAiry).branchPoint :=
  fun ⟨_, h⟩ => zero_ne_one h

/-- The segment from `0` to `1` in `ℂ`. -/
def seg : Path (0 : ℂ) 1 :=
  Path.ofLine (f := fun t : ℝ => (t : ℂ)) continuous_ofReal.continuousOn
    (by simp only [ofReal_zero]) (by simp only [ofReal_one])

theorem seg_extend {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : seg.extend t = t := by
  rw [Path.extend_apply _ ht]; rfl

theorem deriv_seg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv ((fun z : ℂ => 2 * z) ∘ seg.extend) t = 2 := by
  have h : HasDerivAt (fun s : ℝ => 2 * ((s : ℝ) : ℂ)) (2 * ((1 : ℝ) : ℂ)) t :=
    ((hasDerivAt_id t).ofReal_comp).const_mul 2
  have hev : (fun z : ℂ => 2 * z) ∘ seg.extend =ᶠ[𝓝 t] fun s : ℝ => 2 * (s : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [Function.comp_apply, seg_extend (Ioo_subset_Icc_self hs)]
  simpa only [ofReal_one, mul_one] using (h.congr_of_eventuallyEq hev).deriv

/-- On the test curve, `Ω(p) = ∫_0^1 B_κ(p, q) dx(q) = ∫₀¹ (b(p, t) + 2πi κ₀₀) · 2 dt`. -/
theorem temperatureForm_curve {y hy} (b hb) (κ : Matrix (Fin 1) (Fin 1) ℂ) (p : ℂ) :
    (curve y hy b hb).temperatureForm κ seg p =
      ∫ t in (0 : ℝ)..1, (b p t + 2 * π * I * κ 0 0) * 2 := by
  simp only [SpectralCurve.temperatureForm]
  apply intervalIntegral.integral_congr_ae
  have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp only [ne_eq, Decidable.not_not, ofPred_eq_eq_singleton, measure_singleton]
  filter_upwards [h1] with t ht1 htI
  rw [uIoc_of_le zero_le_one] at htI
  have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩
  rw [modifiedBergman_curve, seg_extend (Ioo_subset_Icc_self htIoo)]
  show _ * deriv ((fun z : ℂ => 2 * z) ∘ seg.extend) t = _
  rw [deriv_seg htIoo]

/-- `y = 1/(2z(z - 1))`, so `y dx = dz / (z(z - 1))` has simple poles at `0` and `1`. -/
def yPole (z : ℂ) : ℂ := (2 * z * (z - 1))⁻¹

theorem meromorphicAt_yPole (p : ℂ) : MeromorphicAt yPole p :=
  (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z * (z - 1)) p).meromorphicAt.inv

/-- The deformed curves `y_t = (1 - t) y` with the double-pole kernel. -/
def poleCurve (t : ℂ) : SpectralCurve ℂ Empty :=
  curve (fun z => (1 - t) * yPole z)
    (fun p => (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p)) bPole isPlaneKernel_bPole

theorem variationAt_poleFamily :
    variationAt (fun (t : ℂ) (z : ℂ) => (1 - t) * yPole z) = fun z => -yPole z := by
  funext q
  simp only [variationAt]
  exact (((hasDerivAt_id' (0 : ℂ)).const_sub 1).mul_const (yPole q)).deriv.trans (by ring)

/-- The family `x_t = 2z`, `y_t = (1 - t) y`, holomorphic off `{0, 1}`. -/
def poleFamily : SpectralCurveDeformation ℂ where
  x _ z := 2 * z
  y t z := (1 - t) * yPole z
  meromorphicAt_x t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z) _).meromorphicAt
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p)
  analyticAt_x := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_const.mul analyticAt_snd
  analyticAt_y := by
    filter_upwards [(Set.toFinite ({0, 1} : Set ℂ)).compl_mem_codiscrete] with p hp
    rw [coe_chart_symm, coe_chart]
    have h0 : p ≠ 0 := fun h => hp (by simp only [h, mem_insert_iff, mem_singleton_iff, zero_ne_one,
        or_false])
    have h1 : p - 1 ≠ 0 := fun h => hp (by simp only [sub_eq_zero.1 h, mem_insert_iff, one_ne_zero,
        mem_singleton_iff, or_true])
    have hy : AnalyticAt ℂ yPole p :=
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z * (z - 1)) p).inv
        (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1)
    exact (analyticAt_const.sub analyticAt_fst).mul (hy.comp_of_eq analyticAt_snd rfl)
  meromorphicAt_variationAt_x p := by
    rw [variationAt_x]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_poleFamily, coe_chart_symm, Function.comp_id]
    exact (meromorphicAt_yPole p).neg

theorem poleFamily_variationForm (p : ℂ) : poleFamily.variationForm p = 2 * yPole p := by
  show -(variationAt (fun (t : ℂ) (z : ℂ) => (1 - t) * yPole z) p *
      deriv ((fun z : ℂ => 2 * z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt (fun (_ : ℂ) (z : ℂ) => 2 * z) p *
      deriv ((fun z : ℂ => (1 - 0) * yPole z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) =
    2 * yPole p
  rw [variationAt_poleFamily, variationAt_x, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_two_mul]
  ring

/-- Off the real line, `Ω(p) = ∫₀¹ dt / (2(p - t)²) = ½ (1/(p - 1) - 1/p) = y(p)`. -/
theorem temperatureForm_poleCurve {p : ℂ} (hp : p.im ≠ 0) :
    (poleCurve 0).temperatureForm 0 seg p = yPole p := by
  have hne : ∀ t : ℝ, p - t ≠ 0 := fun t h => hp (by
    simpa only [sub_im, ofReal_im, sub_zero, zero_im] using congrArg im h)
  refine (temperatureForm_curve (hy := fun p => (MeromorphicAt.const _ p).fun_mul
    (meromorphicAt_yPole p)) bPole isPlaneKernel_bPole 0 p).trans ?_
  simp only [Matrix.zero_apply, mul_zero, add_zero, bPole]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (2 * (p - t))⁻¹)]
  · have h0 : p ≠ 0 := by simpa only [ne_eq, ofReal_zero, sub_zero] using hne 0
    have h1 : p - 1 ≠ 0 := by simpa only [ne_eq, ofReal_one] using hne 1
    simp only [yPole, ofReal_one, ofReal_zero, sub_zero]
    rw [inv_sub_inv (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h0),
      div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h0))]
    field_simp
    ring
  · intro t _
    have h := (((hasDerivAt_id (t : ℂ)).const_sub p).const_mul 2).inv
      (mul_ne_zero two_ne_zero (hne t))
    refine h.comp_ofReal.congr_deriv ?_
    have ht := hne t
    simp only [id]
    field_simp
    ring
  · refine (Continuous.continuousOn ?_).intervalIntegrable
    exact ((continuous_const.mul ((continuous_const.sub continuous_ofReal).pow 2)).inv₀
      fun t => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne t))).mul continuous_const

theorem dense_im_ne_zero : Dense {p : ℂ | p.im ≠ 0} := by
  have h : {p : ℂ | p.im ≠ 0} = (im ⁻¹' {0})ᶜ := rfl
  rw [h, ← interior_eq_empty_iff_dense_compl, interior_preimage_im, interior_singleton,
    preimage_empty]

/-- Non-vacuity of temperature deformations for a kernel with the diagonal double pole: the family
`y_t = (1 - t) y` deforms the curve `y dx = dz / (z(z - 1))`, `B = dz dz / (p - q)²` along
`Ω = -dS_{0,1}`, the temperature form of the segment from `0` to `1` (equal to `Ω` off the real
line; on the segment it is the junk `0`). -/
theorem exists_temperatureDeformation :
    ∃ E : (poleCurve 0).Deformation ((poleCurve 0).temperatureForm 0 seg),
      E.family = poleFamily ∧ E.curve = poleCurve :=
  ⟨{ curve := poleCurve
     curve_zero := rfl
     genus_curve _ := rfl
     family := poleFamily
     x_curve _ := rfl
     y_curve _ := rfl
     variationForm_eq := ⟨{p : ℂ | p.im ≠ 0}, isOpen_ne_fun continuous_im continuous_const,
       dense_im_ne_zero, fun p hp => by
         rw [poleFamily_variationForm, temperatureForm_poleCurve hp, coe_chart_symm, coe_chart]
         show 2 * yPole p = yPole p * deriv (fun z : ℂ => 2 * z) p
         rw [deriv_two_mul, mul_comm]⟩
     hasDerivAt_bergman _ _ _ _ hP hQ _ _ _ := by
       convert hasDerivAt_bergman_of_const poleCurve bPole (fun _ => rfl)
         (eventually_eq_of_two_mul hP)
         (eventually_eq_of_two_mul hQ) using 1
       exact rauchBergmanVariation_curve _ _ _ _ _ _ _
     hasDerivAt_holomorphicForm _ _ _ hP _ := by
       convert hasDerivAt_holomorphicForm_of_const poleCurve (fun _ => 1) _ (fun _ _ => rfl)
         (eventually_eq_of_two_mul hP) using 1
       exact rauchHolomorphicFormVariation_curve _ _ _ _ _ _ _ }, rfl, rfl⟩

/-- `y dx = dz / (z(z - 1))` has a pole at `0`. -/
theorem isPoleOfYdx_poleCurve_zero : (poleCurve 0).IsPoleOfYdx 0 := by
  have h : meromorphicOrderAt (fun z : ℂ => (1 - 0) * yPole z * 2) 0 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (((MeromorphicAt.const _ _).fun_mul
      (meromorphicAt_yPole 0)).fun_mul (MeromorphicAt.const _ _))]
    refine ⟨fun z => (z - 1)⁻¹, by fun_prop (disch := norm_num), by norm_num,
      Eventually.of_forall fun z => ?_⟩
    simp only [yPole, sub_zero, zpow_neg_one, smul_eq_mul, mul_inv]
    ring
  simp only [IsPoleOfYdx, poleCurve, curve, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_two_mul, h]
  decide

/-- `y dx = dz / (z(z - 1))` has a pole at `1`. -/
theorem isPoleOfYdx_poleCurve_one : (poleCurve 0).IsPoleOfYdx 1 := by
  have h : meromorphicOrderAt (fun z : ℂ => (1 - 0) * yPole z * 2) 1 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (((MeromorphicAt.const _ _).fun_mul
      (meromorphicAt_yPole 1)).fun_mul (MeromorphicAt.const _ _))]
    refine ⟨fun z => z⁻¹, by fun_prop (disch := norm_num), by norm_num,
      Eventually.of_forall fun z => ?_⟩
    simp only [yPole, zpow_neg_one, smul_eq_mul, mul_inv]
    ring
  simp only [IsPoleOfYdx, poleCurve, curve, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_two_mul, h]
  decide

theorem contMDiffOn_seg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 seg.extend (Icc 0 1) := by
  rw [contMDiffOn_iff_contDiffOn]
  exact ofRealCLM.contDiff.contDiffOn.congr fun t ht => seg_extend ht

/-- The temperature variation applies to this deformation (poles `0 ≠ 1` of `y dx`, a `C¹`
segment): along it, `D_{-dS_{0,1}} t = 1`. -/
theorem temperatureVariation_poleCurve :
    (poleCurve 0).temperatureVariation 0 zero_ne_one isPoleOfYdx_poleCurve_zero
      isPoleOfYdx_poleCurve_one seg contMDiffOn_seg (disjoint_range_branchPoint _ _ _ _ _)
      exists_temperatureDeformation.choose
      (fun t _ => t) = 1 :=
  covariantVariation_time _ _

theorem intervalIntegrable_bPole {p : ℂ} (hp : p.im ≠ 0) :
    IntervalIntegrable (fun t : ℝ => bPole p t * 2) volume 0 1 := by
  have hne : ∀ t : ℝ, p - t ≠ 0 := fun t h => hp (by
    simpa only [sub_im, ofReal_im, sub_zero, zero_im] using congrArg im h)
  refine (Continuous.continuousOn ?_).intervalIntegrable
  exact ((continuous_const.mul ((continuous_const.sub continuous_ofReal).pow 2)).inv₀
    fun t => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne t))).mul continuous_const

/-- The modified kernel enters the temperature form of `poleCurve 0`: off the real line,
`Ω(p) = y(p) + ∫₀¹ 2πi κ₀₀ dx = y(p) + 4πi κ₀₀`. -/
theorem temperatureForm_poleCurve_kappa (κ : Matrix (Fin 1) (Fin 1) ℂ) {p : ℂ} (hp : p.im ≠ 0) :
    (poleCurve 0).temperatureForm κ seg p = yPole p + 4 * π * I * κ 0 0 := by
  have hy : ∀ p, MeromorphicAt (fun z => (1 - 0) * yPole z) p :=
    fun p => (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p)
  have h0 := (temperatureForm_curve (hy := hy) bPole isPlaneKernel_bPole 0 p).symm.trans
    (temperatureForm_poleCurve hp)
  refine (temperatureForm_curve (hy := hy) bPole isPlaneKernel_bPole κ p).trans ?_
  simp only [Matrix.zero_apply, mul_zero, add_zero] at h0
  simp only [add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_bPole hp) intervalIntegrable_const, h0,
    intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- `Ω(p) = ∫_0^1 B(p, q) dx(q) = ∫₀¹ dt / (2(p - t)²) = ½ (1/(p - 1) - 1/p)` off the real line,
for the kernel of the sphere, `κ = 0`, `x = 2z`, on the test curve with `y = 0`: the path runs
from `α = 0` to `α' = 1` (the reversed path gives the opposite sign). -/
theorem temperatureForm_apply {p : ℂ} (hp : p.im ≠ 0) :
    (curve₀ bPole isPlaneKernel_bPole).temperatureForm
      (0 : Matrix (Fin 1) (Fin 1) ℂ) seg p = yPole p := by
  have hy : ∀ p, MeromorphicAt (fun z => (1 - 0) * yPole z) p :=
    fun p => (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p)
  exact (temperatureForm_curve (hy := meromorphicAt_zero) bPole isPlaneKernel_bPole 0 p).trans
    ((temperatureForm_curve (hy := hy) bPole isPlaneKernel_bPole 0 p).symm.trans
      (temperatureForm_poleCurve hp))

/-- The modified kernel enters, on the test curve with `y = 0`: off the real line,
`Ω(p) = ∫_0^1 (B(p, q) + 2πi κ₀₀) dx(q) = ½ (1/(p - 1) - 1/p) + 4πi κ₀₀`. -/
theorem temperatureForm_kappa (κ : Matrix (Fin 1) (Fin 1) ℂ) {p : ℂ} (hp : p.im ≠ 0) :
    (curve₀ bPole isPlaneKernel_bPole).temperatureForm κ seg p = yPole p + 4 * π * I * κ 0 0 := by
  have hy : ∀ p, MeromorphicAt (fun z => (1 - 0) * yPole z) p :=
    fun p => (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p)
  exact (temperatureForm_curve (hy := meromorphicAt_zero) bPole isPlaneKernel_bPole κ p).trans
    ((temperatureForm_curve (hy := hy) bPole isPlaneKernel_bPole κ p).symm.trans
      (temperatureForm_poleCurve_kappa κ hp))

theorem analyticAt_yPole {p : ℂ} (hp : p ∉ ({0, 1} : Set ℂ)) : AnalyticAt ℂ yPole p := by
  have h0 : p ≠ 0 := fun h => hp (by simp only [h, mem_insert_iff, mem_singleton_iff, zero_ne_one,
      or_false])
  have h1 : p - 1 ≠ 0 := fun h => hp (by simp only [sub_eq_zero.1 h, mem_insert_iff, one_ne_zero,
      mem_singleton_iff, or_true])
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z * (z - 1)) p).inv
    (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1)

/-- A temperature deformation of `poleCurve 0` for every `κ`: the family
`y_t = y - t (y + 4πi κ₀₀)` deforms `y dx = dz / (z(z - 1))` along `Ω = -dS_{0,1}` with the
kernel `B_κ`, the temperature form of the segment from `0` to `1`. -/
theorem exists_temperatureDeformation_kappa (κ : Matrix (Fin 1) (Fin 1) ℂ) :
    ∃ E : (poleCurve 0).Deformation ((poleCurve 0).temperatureForm κ seg),
      ∀ t, (E.curve t).y = fun z => (1 - 0) * yPole z - t * (yPole z + 4 * π * I * κ 0 0) := by
  obtain ⟨E, -, hE⟩ := exists_shiftDeformation (fun z => (1 - 0) * yPole z)
    (fun z => yPole z + 4 * π * I * κ 0 0)
    (fun p => (MeromorphicAt.const _ p).fun_mul (meromorphicAt_yPole p))
    (fun p => (meromorphicAt_yPole p).fun_add (MeromorphicAt.const _ p)) {0, 1}
    (Set.toFinite _) (fun p hp => ⟨analyticAt_const.mul (analyticAt_yPole hp),
      (analyticAt_yPole hp).add analyticAt_const⟩) bPole isPlaneKernel_bPole
    ((poleCurve 0).temperatureForm κ seg) {p : ℂ | p.im ≠ 0}
    (isOpen_ne_fun continuous_im continuous_const) dense_im_ne_zero
    fun p hp => temperatureForm_poleCurve_kappa κ hp
  exact ⟨E, hE⟩

instance (t : ℂ) : NeZero (poleCurve t).genus :=
  ⟨one_ne_zero⟩

theorem rauchPeriodVariation_poleCurve (η : ℂ → ℂ) : (poleCurve 0).rauchPeriodVariation η = 0 :=
  rauchPeriodVariation_curve _ _ _ _ η

/-- `D_{-dS_{0,1}} (t + κ₀₀) = 1` at `κ = (2)` along the exhibited temperature deformation:
`poleCurve` has no branch points, so Rauch's `δτ = 0` and the `κ`-term vanishes. -/
theorem temperatureVariation_poleCurve_kappaTwo :
    (poleCurve 0).temperatureVariation kappaTwo zero_ne_one isPoleOfYdx_poleCurve_zero
      isPoleOfYdx_poleCurve_one seg contMDiffOn_seg (disjoint_range_branchPoint _ _ _ _ _)
      (exists_temperatureDeformation_kappa kappaTwo).choose (fun t κ => t + κ 0 0) = 1 := by
  simp only [temperatureVariation, rauchPeriodVariation_poleCurve]
  exact (covariantVariation_kappaTwo 0).trans (by rw [Matrix.zero_apply, mul_zero, add_zero])

/-- `D_{-dS_{0,1}} (t κ₀₀) = κ₀₀ = 2` at `κ = (2)`: the `t`-derivative is taken at the given `κ`. -/
theorem temperatureVariation_poleCurve_mul :
    (poleCurve 0).temperatureVariation kappaTwo zero_ne_one isPoleOfYdx_poleCurve_zero
      isPoleOfYdx_poleCurve_one seg contMDiffOn_seg (disjoint_range_branchPoint _ _ _ _ _)
      (exists_temperatureDeformation_kappa kappaTwo).choose (fun t κ => t * κ 0 0) = 2 := by
  simp only [temperatureVariation, rauchPeriodVariation_poleCurve, covariantVariation, lineDeriv,
    zero_mul, deriv_const, add_zero]
  simp only [kappaTwo, Fin.isValue, differentiableAt_fun_id, differentiableAt_const, deriv_fun_mul,
      deriv_id'', one_mul, deriv_const', mul_zero, add_zero]
  rfl

/-- A point of the ball of radius `‖p‖` at `0` is not `p`. -/
theorem sub_ne_zero_of_mem_ball {p w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) ‖p‖) : p - w ≠ 0 := by
  intro h
  have : w = p := by linear_combination -h
  rw [this] at hw
  simp at hw

/-- `Res_{q→0} B(p, q) z(q)² dx(q)` with `z = 1/ζ`, `ζ = id`, the kernel of the sphere, `κ = 0`,
`dx = 2 dz`: `Res_{w→0} w⁻² dw / (2 (p - w)²) = 1/p³` for `p ≠ 0` (a double pole of the
integrand; with `ζ^k` in place of `z^k` the residue would be `0`). -/
theorem poleModulusForm_apply {p : ℂ} (hp : p ≠ 0) :
    (curve₀ bPole isPlaneKernel_bPole).poleModulusForm
      (0 : Matrix (Fin 1) (Fin 1) ℂ) (OpenPartialHomeomorph.refl ℂ) 2 p = 1 / p ^ 3 := by
  show residue _ 0 = _
  have h1 : HasDerivAt (fun w : ℂ => p - w) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub p
  have h2 : HasDerivAt (fun w : ℂ => ((p - w) ^ 2)⁻¹) (2 / p ^ 3) 0 := by
    refine ((h1.pow 2).inv (by simpa using hp)).congr_deriv ?_
    simp
    field_simp
  have hg : DifferentiableOn ℂ (fun w : ℂ => ((p - w) ^ 2)⁻¹ / 2) (Metric.ball 0 ‖p‖) := by
    intro w hw
    have hne : p - w ≠ 0 := sub_ne_zero_of_mem_ball hw
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [hne])
  rw [residue_eq_deriv (norm_pos_iff.2 hp) hg ?_]
  · rw [(h2.div_const 2).deriv]
    ring
  · intro w _
    rw [modifiedBergman_curve, coe_refl_symm, Function.comp_id]
    show (bPole p (id w) + 2 * π * I * (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * w⁻¹ ^ 2 *
      deriv (fun z : ℂ => 2 * z) w = ((p - w) ^ 2)⁻¹ / 2 / w ^ 2
    rw [deriv_two_mul]
    simp only [id_eq, Matrix.zero_apply, mul_zero, add_zero, bPole]
    rw [mul_inv]
    ring

/-- The modified kernel enters: for the kernel of the sphere and `k = 1`,
`Res_{w→0} (1/(4 (p - w)²) + 2πi κ₀₀) w⁻¹ · 2 dw = 1/(2p²) + 4πi κ₀₀` for `p ≠ 0`. -/
theorem poleModulusForm_kappa (κ : Matrix (Fin 1) (Fin 1) ℂ) {p : ℂ} (hp : p ≠ 0) :
    (curve₀ bPole isPlaneKernel_bPole).poleModulusForm κ (OpenPartialHomeomorph.refl ℂ) 1 p =
      (2 * p ^ 2)⁻¹ + 4 * π * I * κ 0 0 := by
  show residue _ 0 = _
  have hh : DifferentiableOn ℂ (fun w : ℂ => (2 * (p - w) ^ 2)⁻¹ + 4 * π * I * κ 0 0)
      (Metric.ball 0 ‖p‖) := by
    intro w hw
    have hne : p - w ≠ 0 := sub_ne_zero_of_mem_ball hw
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [hne])
  rw [residue_eq_of_differentiableOn (norm_pos_iff.2 hp) hh ?_]
  · simp only [sub_zero]
  · intro w _ _
    rw [modifiedBergman_curve, coe_refl_symm, Function.comp_id]
    show (bPole p (id w) + 2 * π * I * κ 0 0) * w⁻¹ ^ 1 * deriv (fun z : ℂ => 2 * z) w =
      ((2 * (p - w) ^ 2)⁻¹ + 4 * π * I * κ 0 0) / w
    rw [deriv_two_mul]
    simp only [id_eq, pow_one, bPole]
    rw [mul_inv, mul_inv]
    ring

/-- The test curve `y = 1/z`, `x = 2z`, the kernel of the sphere: `y dx = 2 dz / z` has a pole
at `0`. -/
abbrev invCurve : SpectralCurve ℂ Empty :=
  curve (fun z => z⁻¹) (fun _ => (analyticAt_id.meromorphicAt).inv) bPole isPlaneKernel_bPole

/-- On `invCurve`, `Res_{q→0} B_κ(p, q) z(q) dx(q) = 1/(2p²) + 4πi κ₀₀` for `p ≠ 0` (`ζ = id`,
`k = 1`): against `dx = 2 dp` this is `dp/p² + 4πi κ₀₀ dx`, with the double pole at `α = 0`. -/
theorem poleModulusForm_invCurve (κ : Matrix (Fin 1) (Fin 1) ℂ) {p : ℂ} (hp : p ≠ 0) :
    invCurve.poleModulusForm κ (OpenPartialHomeomorph.refl ℂ) 1 p =
      (2 * p ^ 2)⁻¹ + 4 * π * I * κ 0 0 :=
  poleModulusForm_kappa κ hp

theorem refl_mem_maximalAtlas :
    OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  simpa only [chartAt_self_eq] using
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)

/-- A pole-modulus deformation at the genuine pole `0` of `y dx = 2 dz / z`: the family
`y_t = 1/z - t (1/(2z²) + 4πi κ₀₀)` deforms `invCurve` along
`Ω = Res_{q→0} B_κ(·, q) z(q) dx(q)` (equal to it off the pole `0`). -/
theorem exists_poleModulusDeformation (κ : Matrix (Fin 1) (Fin 1) ℂ) :
    ∃ E : invCurve.Deformation (invCurve.poleModulusForm κ (OpenPartialHomeomorph.refl ℂ) 1),
      ∀ t, (E.curve t).y = fun z => z⁻¹ - t * ((2 * z ^ 2)⁻¹ + 4 * π * I * κ 0 0) := by
  have hne : ∀ p : ℂ, p ∉ ({0} : Set ℂ) → (2 : ℂ) * p ^ 2 ≠ 0 := fun p hp =>
    mul_ne_zero two_ne_zero (pow_ne_zero 2 hp)
  have hm : ∀ p : ℂ, MeromorphicAt (fun z : ℂ => (2 * z ^ 2)⁻¹ + 4 * π * I * κ 0 0) p :=
    fun p => ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z ^ 2) p).meromorphicAt.inv).fun_add
      (MeromorphicAt.const _ p)
  obtain ⟨E, -, hE⟩ := exists_shiftDeformation (fun z => z⁻¹)
    (fun z => (2 * z ^ 2)⁻¹ + 4 * π * I * κ 0 0)
    (fun _ => (analyticAt_id.meromorphicAt).inv) hm {0}
    (Set.toFinite _) (fun p hp => ⟨analyticAt_id.inv hp,
      ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => 2 * z ^ 2) p).inv (hne p hp)).add
        analyticAt_const⟩) bPole isPlaneKernel_bPole
    (invCurve.poleModulusForm κ (OpenPartialHomeomorph.refl ℂ) 1) {0}ᶜ isOpen_compl_singleton
    (dense_compl_singleton 0) fun p hp => poleModulusForm_invCurve κ (p := p) hp
  exact ⟨E, hE⟩

/-- `D_{-B_{0,1}} (t + κ₀₀) = 1` at `κ = (2)` along the exhibited pole-modulus deformation
(`invCurve` has no branch points, so `δτ = 0`). -/
theorem poleModulusVariation_invCurve :
    invCurve.poleModulusVariation kappaTwo isPoleOfYdx_inv (OpenPartialHomeomorph.refl ℂ)
      refl_mem_maximalAtlas trivial rfl 1 le_rfl (exists_poleModulusDeformation kappaTwo).choose
      (fun t κ => t + κ 0 0) = 1 := by
  simp only [poleModulusVariation, rauchPeriodVariation_curve]
  exact (covariantVariation_kappaTwo 0).trans (by rw [Matrix.zero_apply, mul_zero, add_zero])

/-- `D_{-B_{0,1}} (t κ₀₀) = κ₀₀ = 2` at `κ = (2)` along the exhibited deformation. -/
theorem poleModulusVariation_invCurve_mul :
    invCurve.poleModulusVariation kappaTwo isPoleOfYdx_inv (OpenPartialHomeomorph.refl ℂ)
      refl_mem_maximalAtlas trivial rfl 1 le_rfl (exists_poleModulusDeformation kappaTwo).choose
      (fun t κ => t * κ 0 0) = 2 := by
  simp only [poleModulusVariation, rauchPeriodVariation_curve, covariantVariation, lineDeriv,
    zero_mul, deriv_const, add_zero]
  simp only [kappaTwo, Fin.isValue, differentiableAt_fun_id, differentiableAt_const, deriv_fun_mul,
      deriv_id'', one_mul, deriv_const', mul_zero, add_zero]
  rfl

/-- The temperature deformation of `y dx = dz/(z(z - 1))`, `B = dz dz'/(z - z')²` on `x = 2z`
along `Ω = -dS_{0,1}`. -/
def temperatureDeformation : (poleCurve 0).Deformation ((poleCurve 0).temperatureForm 0 seg) :=
  exists_temperatureDeformation.choose

theorem temperatureDeformation_family : temperatureDeformation.family = poleFamily :=
  exists_temperatureDeformation.choose_spec.1

theorem temperatureDeformation_curve : temperatureDeformation.curve = poleCurve :=
  exists_temperatureDeformation.choose_spec.2

/-- Along the rowed inhabitant the variation form is `Ω = 2 y dz = dz/(z(z - 1))`
against the identity chart, not `0`. -/
theorem temperatureDeformation_variationForm (p : ℂ) :
    temperatureDeformation.family.variationForm p = 2 * yPole p := by
  rw [temperatureDeformation_family]
  exact poleFamily_variationForm p

namespace GaussPrep

/-- An open partial homeomorphism of `ℂ`, analytic with analytic inverse, is a chart of the
analytic manifold `ℂ`. -/
theorem mem_maximalAtlas_of_analytic (e : OpenPartialHomeomorph ℂ ℂ)
    (h₁ : AnalyticOnNhd ℂ e e.source) (h₂ : AnalyticOnNhd ℂ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  have key : ∀ (f : OpenPartialHomeomorph ℂ ℂ), AnalyticOnNhd ℂ f f.source →
      AnalyticOnNhd ℂ f.symm f.target → f ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    intro f hf hf'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨((hf.contDiffOn_of_completeSpace (n := ω)).mono fun x hx => ?_).congr
      fun x _ => ?_, ((hf'.contDiffOn_of_completeSpace (n := ω)).mono fun x hx => ?_).congr
      fun x _ => ?_⟩
    · simpa [mfld_simps] using hx.1
    · simp [mfld_simps]
    · simpa [mfld_simps] using hx.1
    · simp [mfld_simps]
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he'
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl,
    OpenPartialHomeomorph.refl_trans]
  refine ⟨key e.symm (by simpa only [OpenPartialHomeomorph.symm_source] using h₂) ?_,
    key e h₁ h₂⟩
  simpa only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target] using h₁

/-- The principal square root `√z = z ^ (1/2)`. -/
def rt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2

theorem rt_zero : rt 0 = 0 := Complex.zero_cpow (by norm_num)

theorem rt_one : rt 1 = 1 := Complex.one_cpow _

theorem rt_ne_zero {z : ℂ} (hz : z ≠ 0) : rt z ≠ 0 := fun h =>
  hz ((Complex.cpow_eq_zero_iff _ _).1 h).1

/-- `√(v²) = v` when `Re v > 0`. -/
theorem rt_sq_of_re_pos {v : ℂ} (hv : 0 < v.re) : rt (v ^ 2) = v := Complex.sq_cpow_two_inv hv

theorem two_inv_eq_ofReal : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl

/-- `Re √z = |z|^{1/2} cos(arg z / 2) ≥ 0`. -/
theorem re_rt_nonneg (z : ℂ) : 0 ≤ (rt z).re := by
  by_cases hz : z = 0
  · simp [hz, rt_zero]
  rw [rt, Complex.cpow_def_of_ne_zero hz, Complex.exp_re, two_inv_eq_ofReal]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.log_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := Complex.neg_pi_lt_arg z; linarith
  · have := Complex.arg_le_pi z; linarith

/-- Off the slit plane (`z ≤ 0` real) the principal square root is purely imaginary. -/
theorem re_rt_eq_zero {z : ℂ} (hz : z ∉ slitPlane) : (rt z).re = 0 := by
  by_cases h0 : z = 0
  · simp [h0, rt_zero]
  have hz' : z.re < 0 ∧ z.im = 0 := by
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
    refine ⟨lt_of_le_of_ne hz.1 fun h => h0 (Complex.ext (by simpa using h) (by simpa using hz.2)),
      hz.2⟩
  have harg : z.arg = π := Complex.arg_eq_pi_iff.2 hz'
  rw [rt, Complex.cpow_def_of_ne_zero h0, Complex.exp_re, two_inv_eq_ofReal]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.log_im, harg]
  have hc : Real.cos (π * 2⁻¹) = 0 := by rw [← div_eq_mul_inv]; exact Real.cos_pi_div_two
  simp [hc]

theorem mem_slitPlane_of_re_rt_pos {z : ℂ} (h : 0 < (rt z).re) : z ∈ slitPlane := by
  by_contra hz
  rw [re_rt_eq_zero hz] at h
  exact lt_irrefl _ h

/-- `(Re √u)² ≥ Re u`. -/
theorem re_le_re_rt_sq (u : ℂ) : u.re ≤ (rt u).re ^ 2 := by
  have h := congrArg Complex.re (rt_sq u)
  rw [sq, Complex.mul_re] at h
  nlinarith [sq_nonneg (rt u).im]

theorem analyticAt_rt {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ rt z :=
  analyticAt_id.cpow analyticAt_const hz

/-- `ζ₊(z) = (z - 1)/√z`, so that `ζ₊² = (z - 1)²/z = x - 2`. -/
def zetaP (z : ℂ) : ℂ := (z - 1) / rt z

/-- The inverse chart `ψ₊(w) = ((w + √(w² + 4))/2)²`. -/
def psiP (w : ℂ) : ℂ := ((w + rt (w ^ 2 + 4)) / 2) ^ 2

/-- The target of both charts: the open unit disc. -/
def tgt : Set ℂ := Metric.ball 0 1

theorem mem_tgt {w : ℂ} : w ∈ tgt ↔ ‖w‖ < 1 := by
  simp [tgt, Metric.mem_ball]

theorem isOpen_tgt : IsOpen tgt := Metric.isOpen_ball

theorem zero_mem_tgt : (0 : ℂ) ∈ tgt := mem_tgt.2 (by simp)

theorem neg_mem_tgt {w : ℂ} (hw : w ∈ tgt) : -w ∈ tgt := by
  rw [mem_tgt, norm_neg]; exact mem_tgt.1 hw

/-- The source of `ζ₊`: `Re √z > 0` (a half-sheet of the square root) and `ζ₊ z` in the
disc. -/
def srcP : Set ℂ := {z | 0 < (rt z).re ∧ zetaP z ∈ tgt}

theorem re_sq_add_four_pos {w : ℂ} (hw : w ∈ tgt) : 3 < (w ^ 2 + 4).re := by
  have h1 : w.im * w.im < 1 := by
    have h := Complex.abs_im_le_norm w
    have h' := mem_tgt.1 hw
    nlinarith [abs_nonneg w.im, sq_abs w.im]
  rw [Complex.add_re, sq, Complex.mul_re]
  have : (4 : ℂ).re = 4 := by norm_num
  rw [this]
  nlinarith [mul_self_nonneg w.re]

theorem sq_add_four_mem_slitPlane {w : ℂ} (hw : w ∈ tgt) : w ^ 2 + 4 ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [re_sq_add_four_pos hw]))

theorem one_lt_re_rt_sq_add_four {w : ℂ} (hw : w ∈ tgt) : 1 < (rt (w ^ 2 + 4)).re := by
  have h1 := re_le_re_rt_sq (w ^ 2 + 4)
  have h2 := re_sq_add_four_pos hw
  have h3 := re_rt_nonneg (w ^ 2 + 4)
  nlinarith

/-- `s(w) = (w + √(w² + 4))/2` has positive real part on the disc. -/
theorem re_sP_pos {w : ℂ} (hw : w ∈ tgt) : 0 < ((w + rt (w ^ 2 + 4)) / 2).re := by
  have h1 := one_lt_re_rt_sq_add_four hw
  have h2 : -1 < w.re := by
    have h := Complex.abs_re_le_norm w
    have h' := mem_tgt.1 hw
    linarith [neg_le_abs w.re]
  have : ((w + rt (w ^ 2 + 4)) / 2).re = (w.re + (rt (w ^ 2 + 4)).re) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re]
  rw [this]; linarith

theorem sP_ne_zero {w : ℂ} (hw : w ∈ tgt) : (w + rt (w ^ 2 + 4)) / 2 ≠ 0 := fun h => by
  have := re_sP_pos hw; rw [h] at this; simp at this

/-- `ζ₊ ∘ ψ₊ = id` on the disc. -/
theorem zetaP_psiP {w : ℂ} (hw : w ∈ tgt) : zetaP (psiP w) = w := by
  have hs0 : (w + rt (w ^ 2 + 4)) / 2 ≠ 0 := sP_ne_zero hw
  have hq : rt (w ^ 2 + 4) ^ 2 = w ^ 2 + 4 := rt_sq _
  rw [zetaP, psiP, rt_sq_of_re_pos (re_sP_pos hw), div_eq_iff hs0]
  linear_combination (1 / 4 : ℂ) * hq

/-- `ψ₊ ∘ ζ₊ = id` on the source. -/
theorem psiP_zetaP {z : ℂ} (hz : z ∈ srcP) : psiP (zetaP z) = z := by
  obtain ⟨h1, -⟩ := hz
  obtain ⟨s, hs⟩ : ∃ s, rt z = s := ⟨_, rfl⟩
  have hz' : z = s ^ 2 := by rw [← hs, rt_sq]
  subst hz'
  rw [hs] at h1
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hv : 0 < (s + s⁻¹).re := by
    rw [Complex.add_re, Complex.inv_re]
    exact add_pos h1 (div_pos h1 (Complex.normSq_pos.2 hs0))
  have e1 : (s ^ 2 - 1) / s = s - s⁻¹ := by rw [sub_div, sq, mul_self_div_self, one_div]
  have hζ : zetaP (s ^ 2) ^ 2 + 4 = (s + s⁻¹) ^ 2 := by
    rw [zetaP, hs, e1]
    linear_combination (-4 : ℂ) * mul_inv_cancel₀ hs0
  rw [psiP, hζ, rt_sq_of_re_pos hv, zetaP, hs, e1]
  ring

theorem psiP_mem_srcP {w : ℂ} (hw : w ∈ tgt) : psiP w ∈ srcP := by
  refine ⟨?_, by rw [zetaP_psiP hw]; exact hw⟩
  rw [psiP, rt_sq_of_re_pos (re_sP_pos hw)]
  exact re_sP_pos hw

theorem analyticAt_zetaP {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ zetaP z :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_rt hz)
    (rt_ne_zero (Complex.slitPlane_ne_zero hz))

theorem analyticAt_psiP {w : ℂ} (hw : w ∈ tgt) : AnalyticAt ℂ psiP w :=
  ((analyticAt_id.add ((analyticAt_rt (sq_add_four_mem_slitPlane hw)).comp_of_eq
    ((analyticAt_id.pow 2).add analyticAt_const) rfl)).div analyticAt_const two_ne_zero).pow 2

theorem continuousOn_rt : ContinuousOn rt slitPlane :=
  fun _ hz => (analyticAt_rt hz).continuousAt.continuousWithinAt

theorem isOpen_srcP : IsOpen srcP := by
  have hA : IsOpen (slitPlane ∩ rt ⁻¹' {u : ℂ | 0 < u.re}) :=
    continuousOn_rt.isOpen_inter_preimage Complex.isOpen_slitPlane
      (isOpen_lt continuous_const Complex.continuous_re)
  have hζ : ContinuousOn zetaP slitPlane :=
    fun _ hz => (analyticAt_zetaP hz).continuousAt.continuousWithinAt
  have hB : IsOpen (slitPlane ∩ zetaP ⁻¹' tgt) :=
    hζ.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_tgt
  convert hA.inter hB using 1
  ext z
  simp only [srcP, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩
    have := mem_slitPlane_of_re_rt_pos h1
    exact ⟨⟨this, h1⟩, this, h2⟩
  · rintro ⟨⟨-, h1⟩, -, h2⟩
    exact ⟨h1, h2⟩

/-- The chart `ζ₊` as an open partial homeomorphism of `ℂ`. -/
def chartP : OpenPartialHomeomorph ℂ ℂ where
  toFun := zetaP
  invFun := psiP
  source := srcP
  target := tgt
  map_source' _ hz := hz.2
  map_target' _ hw := psiP_mem_srcP hw
  left_inv' _ hz := psiP_zetaP hz
  right_inv' _ hw := zetaP_psiP hw
  open_source := isOpen_srcP
  open_target := isOpen_tgt
  continuousOn_toFun _ hz :=
    (analyticAt_zetaP (mem_slitPlane_of_re_rt_pos hz.1)).continuousAt.continuousWithinAt
  continuousOn_invFun _ hw := (analyticAt_psiP hw).continuousAt.continuousWithinAt

theorem chartP_mem_maximalAtlas : chartP ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ :=
  mem_maximalAtlas_of_analytic chartP
    (fun _ hz => analyticAt_zetaP (mem_slitPlane_of_re_rt_pos hz.1))
    (fun _ hw => analyticAt_psiP hw)

/-- `x = z + 1/z` (Eynard–Orantin §10.1.2: the Gaussian one-cut curve `y² = x²/4 - 1`). -/
def gaussX (z : ℂ) : ℂ := z + z⁻¹

/-- `y = (z - 1/z)/2`. -/
def gaussY₀ (z : ℂ) : ℂ := (z - z⁻¹) / 2

/-- `η = 1/(2y) = z/(z² - 1)`: `Ω = η dx = dz/z`, the temperature variation form. -/
def gaussEta (z : ℂ) : ℂ := z / (z ^ 2 - 1)

/-- The deformed `y_t = y - t η` (the first-order temperature deformation `T = 1 + t`). -/
def gaussY (t z : ℂ) : ℂ := gaussY₀ z - t * gaussEta z

theorem one_mem_srcP : (1 : ℂ) ∈ srcP := by
  refine ⟨by rw [rt_one]; simp, ?_⟩
  rw [zetaP, sub_self, zero_div]; exact zero_mem_tgt

theorem zetaP_one : zetaP 1 = 0 := by rw [zetaP, sub_self, zero_div]

/-- `x = 2 + ζ₊²` on the source of `ζ₊`. -/
theorem gaussX_eq_sq_zetaP {q : ℂ} (hq : q ∈ srcP) : gaussX q = gaussX 1 + zetaP q ^ 2 := by
  have hq0 : q ≠ 0 := fun h => by
    have := hq.1; rw [h, rt_zero] at this; simp at this
  rw [gaussX, gaussX, zetaP, div_pow, rt_sq, inv_one]
  field_simp
  ring

/-- The square-root chart of `x = z + 1/z` at the branch point `1`. -/
def branchChartP : SimpleBranchChart gaussX 1 where
  chart := chartP
  mem_maximalAtlas := chartP_mem_maximalAtlas
  mem_source := one_mem_srcP
  map_base := zetaP_one
  neg_mem_target _ hw := neg_mem_tgt hw
  eq_sq _ hq := gaussX_eq_sq_zetaP hq

/-- `ζ₋(z) = -i ζ₊(-z)`, so that `ζ₋² = -ζ₊(-z)² = -(x(-z) - 2) = x(z) + 2`. -/
def zetaM (z : ℂ) : ℂ := -I * zetaP (-z)

/-- The inverse chart `ψ₋(w) = -ψ₊(i w)`. -/
def psiM (w : ℂ) : ℂ := -psiP (I * w)

/-- The source of `ζ₋`: `-z` in the source of `ζ₊`. -/
def srcM : Set ℂ := (fun z => -z) ⁻¹' srcP

/-- The target of `ζ₋`: `i w` in the disc (which is the disc). -/
def tgtM : Set ℂ := (fun w => I * w) ⁻¹' tgt

theorem mem_srcM {z : ℂ} : z ∈ srcM ↔ -z ∈ srcP := Iff.rfl

theorem mem_tgtM {w : ℂ} : w ∈ tgtM ↔ I * w ∈ tgt := Iff.rfl

theorem isOpen_srcM : IsOpen srcM := isOpen_srcP.preimage continuous_neg

theorem isOpen_tgtM : IsOpen tgtM := isOpen_tgt.preimage (continuous_const.mul continuous_id)

theorem I_mul_neg_I_mul (a : ℂ) : I * (-I * a) = a := by
  linear_combination (-a) * Complex.I_mul_I

theorem neg_I_mul_I_mul (a : ℂ) : -I * (I * a) = a := by
  linear_combination (-a) * Complex.I_mul_I

theorem zetaM_mem_tgtM {z : ℂ} (hz : z ∈ srcM) : zetaM z ∈ tgtM := by
  rw [mem_tgtM, zetaM, I_mul_neg_I_mul]; exact hz.2

theorem psiM_mem_srcM {w : ℂ} (hw : w ∈ tgtM) : psiM w ∈ srcM := by
  rw [mem_srcM, psiM, neg_neg]; exact psiP_mem_srcP hw

theorem psiM_zetaM {z : ℂ} (hz : z ∈ srcM) : psiM (zetaM z) = z := by
  rw [psiM, zetaM, I_mul_neg_I_mul, psiP_zetaP hz, neg_neg]

theorem zetaM_psiM {w : ℂ} (hw : w ∈ tgtM) : zetaM (psiM w) = w := by
  rw [zetaM, psiM, neg_neg, zetaP_psiP hw, neg_I_mul_I_mul]

theorem analyticAt_neg' (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => -z) z := analyticAt_id.neg

theorem analyticAt_zetaM {z : ℂ} (hz : -z ∈ slitPlane) : AnalyticAt ℂ zetaM z :=
  analyticAt_const.mul ((analyticAt_zetaP hz).comp_of_eq (analyticAt_neg' z) rfl)

theorem analyticAt_psiM {w : ℂ} (hw : I * w ∈ tgt) : AnalyticAt ℂ psiM w :=
  ((analyticAt_psiP hw).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl).neg

/-- The chart `ζ₋` as an open partial homeomorphism of `ℂ`. -/
def chartM : OpenPartialHomeomorph ℂ ℂ where
  toFun := zetaM
  invFun := psiM
  source := srcM
  target := tgtM
  map_source' _ hz := zetaM_mem_tgtM hz
  map_target' _ hw := psiM_mem_srcM hw
  left_inv' _ hz := psiM_zetaM hz
  right_inv' _ hw := zetaM_psiM hw
  open_source := isOpen_srcM
  open_target := isOpen_tgtM
  continuousOn_toFun _ hz :=
    (analyticAt_zetaM (mem_slitPlane_of_re_rt_pos hz.1)).continuousAt.continuousWithinAt
  continuousOn_invFun _ hw := (analyticAt_psiM hw).continuousAt.continuousWithinAt

theorem chartM_mem_maximalAtlas : chartM ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ :=
  mem_maximalAtlas_of_analytic chartM
    (fun _ hz => analyticAt_zetaM (mem_slitPlane_of_re_rt_pos hz.1))
    (fun _ hw => analyticAt_psiM hw)

theorem neg_one_mem_srcM : (-1 : ℂ) ∈ srcM := by rw [mem_srcM, neg_neg]; exact one_mem_srcP

theorem zetaM_neg_one : zetaM (-1) = 0 := by rw [zetaM, neg_neg, zetaP_one, mul_zero]

/-- `x = -2 + ζ₋²` on the source of `ζ₋`. -/
theorem gaussX_eq_sq_zetaM {q : ℂ} (hq : q ∈ srcM) :
    gaussX q = gaussX (-1) + zetaM q ^ 2 := by
  have h := gaussX_eq_sq_zetaP hq
  simp only [gaussX, zetaM] at h ⊢
  rw [neg_inv.symm] at h
  rw [show ((-1 : ℂ))⁻¹ = -1 by norm_num]
  linear_combination (-1 : ℂ) * h - zetaP (-q) ^ 2 * Complex.I_sq

/-- The square-root chart of `x = z + 1/z` at the branch point `-1`. -/
def branchChartM : SimpleBranchChart gaussX (-1) where
  chart := chartM
  mem_maximalAtlas := chartM_mem_maximalAtlas
  mem_source := neg_one_mem_srcM
  map_base := zetaM_neg_one
  neg_mem_target w hw := by
    have hw' : I * w ∈ tgt := hw
    show I * -w ∈ tgt
    rw [mul_neg]; exact neg_mem_tgt hw'
  eq_sq _ hq := gaussX_eq_sq_zetaM hq

/-- The two branch points of `x = z + 1/z`, named: `plus ↦ 1`, `minus ↦ -1`. -/
inductive GaussBranch
  | plus
  | minus
  deriving DecidableEq

instance : Fintype GaussBranch :=
  ⟨{GaussBranch.plus, GaussBranch.minus}, fun x => by cases x <;> simp⟩

/-- `a_plus = 1`, `a_minus = -1`. -/
def gaussBranchPoint : GaussBranch → ℂ
  | .plus => 1
  | .minus => -1

@[simp] theorem gaussBranchPoint_plus : gaussBranchPoint .plus = 1 := rfl

@[simp] theorem gaussBranchPoint_minus : gaussBranchPoint .minus = -1 := rfl

theorem gaussBranchPoint_injective : Function.Injective gaussBranchPoint := by
  intro a b h
  cases a <;> cases b <;> simp only [gaussBranchPoint_plus, gaussBranchPoint_minus] at h <;>
    first | rfl | norm_num at h

theorem mem_range_gaussBranchPoint_iff (p : ℂ) :
    p ∈ Set.range gaussBranchPoint ↔ p = 1 ∨ p = -1 := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.plus, rfl⟩
    · exact ⟨.minus, rfl⟩

/-- The square-root chart at each branch point. -/
def gaussBranchChart : ∀ i, SimpleBranchChart gaussX (gaussBranchPoint i)
  | .plus => branchChartP
  | .minus => branchChartM

/-- `x = z + 1/z` has a pole at `0`. -/
theorem not_analyticAt_gaussX_zero : ¬ AnalyticAt ℂ gaussX 0 := fun h =>
  not_analyticAt_inv_zero ((h.sub analyticAt_id).congr (Eventually.of_forall fun w => by
    simp [gaussX]))

theorem analyticAt_gaussX {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ gaussX z :=
  analyticAt_id.add (analyticAt_id.inv hz)

theorem hasDerivAt_gaussX {z : ℂ} (hz : z ≠ 0) : HasDerivAt gaussX (1 - (z ^ 2)⁻¹) z :=
  ((hasDerivAt_id z).add (hasDerivAt_inv hz)).congr_deriv (by ring)

theorem meromorphicAt_gaussX (p : ℂ) : MeromorphicAt gaussX p :=
  analyticAt_id.meromorphicAt.add analyticAt_id.meromorphicAt.inv

theorem meromorphicAt_gaussY₀ (p : ℂ) : MeromorphicAt gaussY₀ p :=
  (analyticAt_id.meromorphicAt.sub analyticAt_id.meromorphicAt.inv).div (MeromorphicAt.const 2 p)

theorem meromorphicAt_gaussEta (p : ℂ) : MeromorphicAt gaussEta p :=
  analyticAt_id.meromorphicAt.div ((analyticAt_id.pow 2).sub analyticAt_const).meromorphicAt

theorem meromorphicAt_gaussY (t p : ℂ) : MeromorphicAt (gaussY t) p :=
  (meromorphicAt_gaussY₀ p).sub ((MeromorphicAt.const t p).mul (meromorphicAt_gaussEta p))

theorem sq_sub_one_ne_zero {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : z ^ 2 - 1 ≠ 0 := fun h => by
  have : z ^ 2 = 1 := sub_eq_zero.1 h
  rw [sq, mul_self_eq_one_iff] at this
  rcases this with h | h
  · exact h1 h
  · exact h2 h

/-- The branch points of `x = z + 1/z` are exactly `±1`: `dx = (1 - z⁻²) dz` vanishes there,
and `0` is a pole, not a zero of `dx`. -/
theorem gaussX_mem_range_iff (p : ℂ) : p ∈ Set.range gaussBranchPoint ↔
    AnalyticAt ℂ (gaussX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      deriv (gaussX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0 := by
  rw [coe_chart_symm, Function.comp_id, coe_chart, id, mem_range_gaussBranchPoint_iff]
  by_cases hp : p = 0
  · subst hp
    constructor
    · rintro (h | h) <;> norm_num at h
    · rintro ⟨h, -⟩
      exact (not_analyticAt_gaussX_zero h).elim
  · rw [(hasDerivAt_gaussX hp).deriv]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨analyticAt_gaussX (by norm_num), by norm_num⟩
    · rintro ⟨-, h⟩
      have h2 : p ^ 2 = 1 := inv_eq_one.1 (sub_eq_zero.1 h).symm
      rwa [sq, mul_self_eq_one_iff] at h2

theorem ne_zero_of_mem_srcP {q : ℂ} (hq : q ∈ srcP) : q ≠ 0 := fun h => by
  have := hq.1; rw [h, rt_zero] at this; simp at this

theorem neg_one_not_mem_srcP : (-1 : ℂ) ∉ srcP := fun h => by
  have h1 := h.1
  rw [re_rt_eq_zero (by rw [Complex.mem_slitPlane_iff]; norm_num)] at h1
  exact lt_irrefl _ h1

/-- `ψ₊(w) ≠ ±1` for `w ≠ 0` in the disc (`ψ₊` is injective with `ψ₊(0) = 1`, and `-1` is
off the source). -/
theorem psiP_sq_ne_one {w : ℂ} (hw : w ∈ tgt) (hw0 : w ≠ 0) : psiP w ^ 2 ≠ 1 := fun h => by
  rw [sq, mul_self_eq_one_iff] at h
  rcases h with h | h
  · apply hw0
    rw [← zetaP_psiP hw, h, zetaP_one]
  · exact neg_one_not_mem_srcP (h ▸ psiP_mem_srcP hw)

/-- `ζ⁻¹(0) = a` for a square-root chart `ζ` at `a`. -/
theorem chart_symm_zero {f : ℂ → ℂ} {a : ℂ} (C : SimpleBranchChart f a) :
    C.chart.symm 0 = a := by
  rw [← C.map_base]; exact C.chart.left_inv C.mem_source

/-- Rauch's primitive condition in a square-root chart `ζ` of `x = z + 1/z` at `a`: if
`Φ' = y x'` on an open set `V ∋ a` off `0` and `±1`, then `(Φ ∘ ζ⁻¹)' = y(ζ⁻¹ z) · 2z` near
`0`, because `x ∘ ζ⁻¹ = x(a) + z²`. -/
theorem hasDerivAt_comp_chart_symm {a : ℂ} (C : SimpleBranchChart gaussX a)
    (hC : ∀ w ∈ C.chart.target, AnalyticAt ℂ C.chart.symm w)
    (h0 : (0 : ℂ) ∈ C.chart.target)
    (hgood : ∀ z ∈ C.chart.target, z ≠ 0 → C.chart.symm z ≠ 0 ∧ C.chart.symm z ^ 2 ≠ 1)
    (V : Set ℂ) (hV : IsOpen V) (haV : a ∈ V) (y Φ : ℂ → ℂ)
    (hΦ : ∀ z ∈ V, z ≠ 0 → z ^ 2 ≠ 1 → HasDerivAt Φ (y z * (1 - (z ^ 2)⁻¹)) z) :
    ∀ᶠ z in 𝓝[≠] 0, HasDerivAt (Φ ∘ C.chart.symm) (y (C.chart.symm z) * (2 * z)) z := by
  have hV' : C.chart.symm ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
    (hC 0 h0).continuousAt.preimage_mem_nhds (hV.mem_nhds (by rw [chart_symm_zero C]; exact haV))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (C.chart.open_target.mem_nhds h0),
    eventually_nhdsWithin_of_eventually_nhds hV', self_mem_nhdsWithin] with z hz hzV (hz0 : z ≠ 0)
  obtain ⟨hp0, hp1⟩ := hgood z hz hz0
  have hψ : HasDerivAt C.chart.symm (deriv C.chart.symm z) z :=
    (hC z hz).differentiableAt.hasDerivAt
  have hx : HasDerivAt (gaussX ∘ C.chart.symm)
      ((1 - (C.chart.symm z ^ 2)⁻¹) * deriv C.chart.symm z) z :=
    (hasDerivAt_gaussX hp0).comp z hψ
  have hx' : HasDerivAt (gaussX ∘ C.chart.symm) (2 * z) z := by
    refine (((hasDerivAt_pow 2 z).const_add (gaussX a)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [C.chart.open_target.mem_nhds hz] with w hw
      rw [Function.comp_apply, C.eq_sq _ (C.chart.map_target hw), C.chart.right_inv hw]
    · simp
  have hkey := hx.unique hx'
  refine ((hΦ _ hzV hp0 hp1).comp z hψ).congr_deriv ?_
  rw [mul_assoc, hkey]

/-- `0` is in the target of `ζ₊`, and `ψ₊` is analytic there. -/
theorem zero_mem_chartP_target : (0 : ℂ) ∈ chartP.target := zero_mem_tgt

theorem analyticAt_chartP_symm {w : ℂ} (hw : w ∈ chartP.target) :
    AnalyticAt ℂ chartP.symm w := analyticAt_psiP hw

theorem chartP_symm_good {z : ℂ} (hz : z ∈ chartP.target) (hz0 : z ≠ 0) :
    chartP.symm z ≠ 0 ∧ chartP.symm z ^ 2 ≠ 1 :=
  ⟨ne_zero_of_mem_srcP (psiP_mem_srcP hz), psiP_sq_ne_one hz hz0⟩

theorem zero_mem_chartM_target : (0 : ℂ) ∈ chartM.target := by
  show I * 0 ∈ tgt
  rw [mul_zero]; exact zero_mem_tgt

theorem analyticAt_chartM_symm {w : ℂ} (hw : w ∈ chartM.target) :
    AnalyticAt ℂ chartM.symm w := analyticAt_psiM hw

theorem chartM_symm_good {z : ℂ} (hz : z ∈ chartM.target) (hz0 : z ≠ 0) :
    chartM.symm z ≠ 0 ∧ chartM.symm z ^ 2 ≠ 1 := by
  have hz' : I * z ∈ tgt := hz
  have hz0' : I * z ≠ 0 := mul_ne_zero I_ne_zero hz0
  refine ⟨neg_ne_zero.2 (ne_zero_of_mem_srcP (psiP_mem_srcP hz')), ?_⟩
  show (-psiP (I * z)) ^ 2 ≠ 1
  rw [neg_sq]; exact psiP_sq_ne_one hz' hz0'

/-- The open set `Re z ≠ 0`, where the piecewise logarithm below is holomorphic. -/
def offAxis : Set ℂ := {z | z.re ≠ 0}

theorem isOpen_offAxis : IsOpen offAxis := isOpen_ne_fun Complex.continuous_re continuous_const

/-- Rauch's primitive condition at both branch points, for `Φ' = y x'` off the imaginary
axis. -/
theorem hasDerivAt_primitive_gauss (y Φ : ℂ → ℂ)
    (hΦ : ∀ z ∈ offAxis, z ≠ 0 → z ^ 2 ≠ 1 →
      HasDerivAt Φ (y z * (1 - (z ^ 2)⁻¹)) z)
    (i : GaussBranch) :
    ∀ᶠ z in 𝓝[≠] 0, HasDerivAt (Φ ∘ (gaussBranchChart i).chart.symm)
      (y ((gaussBranchChart i).chart.symm z) * (2 * z)) z := by
  cases i
  · exact hasDerivAt_comp_chart_symm branchChartP (fun _ hw => analyticAt_chartP_symm hw)
      zero_mem_chartP_target (fun _ hz hz0 => chartP_symm_good hz hz0) offAxis isOpen_offAxis
      (by simp [offAxis]) y Φ hΦ
  · exact hasDerivAt_comp_chart_symm branchChartM (fun _ hw => analyticAt_chartM_symm hw)
      zero_mem_chartM_target (fun _ hz hz0 => chartM_symm_good hz hz0) offAxis isOpen_offAxis
      (by simp [offAxis]) y Φ hΦ

/-- The Bergman kernel of the sphere, `dz dz'/(z - z')²`, against `dx dx'` with
`dx = (z² - 1)/z² dz`. -/
def gaussB (p q : ℂ) : ℂ := p ^ 2 * q ^ 2 / ((p - q) ^ 2 * (p ^ 2 - 1) * (q ^ 2 - 1))

theorem gaussB_symm (p q : ℂ) : gaussB p q = gaussB q p := by
  unfold gaussB; ring

/-- A branch of `log` holomorphic near each branch point: `log z` for `Re z > 0`, `log(-z)`
for `Re z ≤ 0`; both have derivative `1/z` off the imaginary axis. -/
def gaussLog (z : ℂ) : ℂ := if 0 < z.re then log z else log (-z)

theorem hasDerivAt_gaussLog {z : ℂ} (hz : z ∈ offAxis) : HasDerivAt gaussLog z⁻¹ z := by
  rcases lt_or_gt_of_ne (hz : z.re ≠ 0) with h | h
  · have hs : -z ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    refine (((Complex.hasStrictDerivAt_log hs).hasDerivAt.comp z (hasDerivAt_neg z)).congr_deriv
      (by rw [inv_neg]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
    have hw' : ¬ 0 < w.re := not_lt.2 (le_of_lt hw)
    simp [gaussLog, hw']
  · have hs : z ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl h)
    refine (Complex.hasStrictDerivAt_log hs).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
    simp [gaussLog, hw]

/-- `Φ_t = z²/4 - 1/(4z²) - (1 + t) log z`: a primitive of `y_t dx = (y - t η) dx`, since
`y dx = ½(z - 2/z + z⁻³) dz` and `η dx = dz/z`. -/
def gaussPhiT (t z : ℂ) : ℂ := z ^ 2 / 4 - (4 * z ^ 2)⁻¹ - gaussLog z - t * gaussLog z

theorem hasDerivAt_gaussPhiT (t : ℂ) {z : ℂ} (hz : z ∈ offAxis) (hz0 : z ≠ 0)
    (hz1 : z ^ 2 ≠ 1) : HasDerivAt (gaussPhiT t) (gaussY t z * (1 - (z ^ 2)⁻¹)) z := by
  have hL := hasDerivAt_gaussLog hz
  have h4 : (4 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
  have hz1' : z ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hz1
  refine (((((hasDerivAt_pow 2 z).div_const 4).sub
    (((hasDerivAt_pow 2 z).const_mul 4).inv h4)).sub hL).sub (hL.const_mul t)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, gaussY, gaussY₀, gaussEta]
  field_simp
  ring

/-- `w⁻¹` is not continuous at `0`. -/
theorem not_continuousAt_inv_zero : ¬ ContinuousAt (fun w : ℂ => w⁻¹) 0 := by
  intro h
  have : (𝓝[≠] (0 : ℂ)).NeBot := Module.punctured_nhds_neBot ℝ ℂ 0
  have h1 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 (0 * (0 : ℂ)⁻¹)) :=
    (continuousAt_id.mul h).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun w hw =>
        (mul_inv_cancel₀ (Set.mem_compl_singleton_iff.1 hw)).symm)
  have := tendsto_nhds_unique h1 h2
  simp at this

/-- At its pole `0`, `x = z + 1/z` is not differentiable, so `deriv` takes its junk value `0`
there: the guard `dx ≠ 0` of the kernel clauses fails at `0`. -/
theorem deriv_gaussX_zero : deriv gaussX 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro h
  have h1 : ContinuousAt (fun w : ℂ => gaussX w - w) 0 := h.continuousAt.sub continuousAt_id
  have h2 : (fun w : ℂ => gaussX w - w) = fun w => w⁻¹ := by
    funext w
    simp [gaussX]
  rw [h2] at h1
  exact not_continuousAt_inv_zero h1

/-- Against `dz dw` the kernel `gaussB` is `1/(z - w)²` wherever `dx ≠ 0`. -/
theorem gaussB_mul_deriv (z w : ℂ) (hne : z ≠ w) (h1 : deriv gaussX z ≠ 0)
    (h2 : deriv gaussX w ≠ 0) :
    gaussB z w * deriv gaussX z * deriv gaussX w = ((z - w) ^ 2)⁻¹ := by
  have hz : z ≠ 0 := fun h => h1 (by rw [h, deriv_gaussX_zero])
  have hw : w ≠ 0 := fun h => h2 (by rw [h, deriv_gaussX_zero])
  rw [(hasDerivAt_gaussX hz).deriv] at h1 ⊢
  rw [(hasDerivAt_gaussX hw).deriv] at h2 ⊢
  have hz1 : z ^ 2 - 1 ≠ 0 := fun h => h1 (by rw [sub_eq_zero.1 h, inv_one, sub_self])
  have hw1 : w ^ 2 - 1 ≠ 0 := fun h => h2 (by rw [sub_eq_zero.1 h, inv_one, sub_self])
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  unfold gaussB
  field_simp

/-- `gaussB` has the pole clauses on `x = z + 1/z`. -/
theorem isPlaneKernel_gaussB : IsPlaneKernel gaussX gaussB :=
  isPlaneKernel_of_sphere gaussB_symm gaussB_mul_deriv

theorem analyticAt_gaussY₀ {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ gaussY₀ z :=
  (analyticAt_id.sub (analyticAt_id.inv hz)).div analyticAt_const two_ne_zero

theorem hasDerivAt_gaussY₀ {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt gaussY₀ ((1 + (z ^ 2)⁻¹) / 2) z :=
  (((hasDerivAt_id z).sub (hasDerivAt_inv hz)).div_const 2).congr_deriv (by ring)

/-- The two `y` fields of `SpectralCurve` at a branch point `a` of the plane, from the coordinate
of `ℂ`: if `y` is holomorphic at `a` with `y'(a) ≠ 0`, then in a square-root chart `ζ` at `a`
(differentiable at `a`, with inverse holomorphic at `0`) `y ∘ ζ⁻¹` is holomorphic at `0` with
non-zero derivative there. -/
theorem y_fields_of_plane {f : ℂ → ℂ} {a : ℂ} (C : SimpleBranchChart f a)
    (hψ : AnalyticAt ℂ C.chart.symm 0) (hζ : DifferentiableAt ℂ C.chart a) {y : ℂ → ℂ} {y' : ℂ}
    (hya : AnalyticAt ℂ y a) (hy : HasDerivAt y y' a) (hy' : y' ≠ 0) :
    AnalyticAt ℂ (y ∘ C.chart.symm) 0 ∧ deriv (y ∘ C.chart.symm) 0 ≠ 0 := by
  have h0 : C.chart.symm 0 = a := chart_symm_zero C
  have h0t : (0 : ℂ) ∈ C.chart.target := by
    rw [← C.map_base]; exact C.chart.map_source C.mem_source
  refine ⟨hya.comp_of_eq hψ h0, ?_⟩
  have hψd : HasDerivAt C.chart.symm (deriv C.chart.symm 0) 0 := hψ.differentiableAt.hasDerivAt
  have hζd : HasDerivAt C.chart (deriv C.chart a) (C.chart.symm 0) := by
    rw [h0]; exact hζ.hasDerivAt
  have hyd : HasDerivAt y y' (C.chart.symm 0) := by
    rw [h0]; exact hy
  have hid : (C.chart ∘ C.chart.symm) =ᶠ[𝓝 0] id := by
    filter_upwards [C.chart.open_target.mem_nhds h0t] with w hw
    exact C.chart.right_inv hw
  have h2 : deriv C.chart a * deriv C.chart.symm 0 = 1 :=
    (hζd.comp 0 hψd).unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hid)
  have hψ0 : deriv C.chart.symm 0 ≠ 0 := fun h => by
    rw [h, mul_zero] at h2; exact zero_ne_one h2
  rw [(hyd.comp 0 hψd).deriv]
  exact mul_ne_zero hy' hψ0

/-- At both branch points `±1`, `y = (z - 1/z)/2` is holomorphic in the square-root coordinate
with non-zero derivative (`y'(±1) = 1` in the coordinate `z`). -/
theorem gauss_y_fields (i : GaussBranch) :
    AnalyticAt ℂ (gaussY₀ ∘ (gaussBranchChart i).chart.symm) 0 ∧
      deriv (gaussY₀ ∘ (gaussBranchChart i).chart.symm) 0 ≠ 0 := by
  cases i
  · exact y_fields_of_plane branchChartP (analyticAt_chartP_symm zero_mem_chartP_target)
      (analyticAt_zetaP (mem_slitPlane_of_re_rt_pos one_mem_srcP.1)).differentiableAt
      (analyticAt_gaussY₀ one_ne_zero) (hasDerivAt_gaussY₀ one_ne_zero) (by norm_num)
  · exact y_fields_of_plane branchChartM (analyticAt_chartM_symm zero_mem_chartM_target)
      (analyticAt_zetaM (mem_slitPlane_of_re_rt_pos neg_one_mem_srcM.1)).differentiableAt
      (analyticAt_gaussY₀ (by norm_num)) (hasDerivAt_gaussY₀ (by norm_num)) (by norm_num)

/-- The Gaussian spectral curve `y² = x²/4 - 1` (`x = z + 1/z`, `y = (z - 1/z)/2`) with the
sphere's Bergman kernel and `Φ = z²/4 - 1/(4z²) - log z`: the branch points `±1` with their
square-root charts, genus `0`.
See more: eynard-orantin-topological-recursion, §10.1.2, Eqs. (10-10)–(10-12) (the one-cut
Gaussian curve) and Definition 4.2. -/
def gaussianCurve : SpectralCurve ℂ GaussBranch where
  x := gaussX
  y := gaussY₀
  meromorphicAt_x p := by
    rw [coe_chart_symm, Function.comp_id]; exact meromorphicAt_gaussX p
  meromorphicAt_y p := by
    rw [coe_chart_symm, Function.comp_id]; exact meromorphicAt_gaussY₀ p
  branchPoint := gaussBranchPoint
  branchPoint_injective := gaussBranchPoint_injective
  mem_range_branchPoint := gaussX_mem_range_iff
  branchChart := gaussBranchChart
  analyticAt_y_branchPoint i := (gauss_y_fields i).1
  deriv_y_branchPoint_ne_zero i := (gauss_y_fields i).2
  bergman := gaussB
  bergman_symm := gaussB_symm
  bergman_diag := isPlaneKernel_gaussB.bergman_diag
  bergman_offDiag := isPlaneKernel_gaussB.bergman_offDiag
  genus := 0
  holomorphicForm j := j.elim0
  holomorphicForm_analytic j := j.elim0
  primitive := gaussPhiT 0
  hasDerivAt_primitive := hasDerivAt_primitive_gauss gaussY₀ (gaussPhiT 0)
    (fun z hz hz0 hz1 => (hasDerivAt_gaussPhiT 0 hz hz0 hz1).congr_deriv (by
      rw [gaussY, zero_mul, sub_zero]))

theorem gaussianCurve_x : gaussianCurve.x = gaussX := rfl

theorem variationAt_gaussX : variationAt (fun (_ : ℂ) => gaussX) = fun _ => 0 := by
  funext q; simp [variationAt]

theorem variationAt_gaussY : variationAt gaussY = -gaussEta := by
  funext q
  simp only [variationAt, Pi.neg_apply]
  exact (((hasDerivAt_id' (0 : ℂ)).mul_const (gaussEta q)).const_sub (gaussY₀ q)).deriv.trans
    (by ring)

/-- The family `x_t = z + 1/z`, `y_t = y - t η`: the first-order temperature deformation
`T = 1 + t` of the Gaussian curve at fixed `x`. -/
def gaussFamily : SpectralCurveDeformation ℂ where
  x _ := gaussX
  y := gaussY
  meromorphicAt_x _ p := by
    rw [coe_chart_symm, Function.comp_id]; exact meromorphicAt_gaussX p
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]; exact meromorphicAt_gaussY t p
  analyticAt_x := by
    filter_upwards [(Set.toFinite ({0} : Set ℂ)).compl_mem_codiscrete] with p hp
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_snd.add (analyticAt_snd.inv hp)
  analyticAt_y := by
    filter_upwards [(Set.toFinite ({0, 1, -1} : Set ℂ)).compl_mem_codiscrete] with p hp
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
    obtain ⟨hp0, hp1, hp2⟩ := hp
    rw [coe_chart_symm, coe_chart]
    exact ((analyticAt_snd.sub (analyticAt_snd.inv hp0)).div analyticAt_const two_ne_zero).sub
      (analyticAt_fst.mul (analyticAt_snd.div ((analyticAt_snd.pow 2).sub analyticAt_const)
        (sq_sub_one_ne_zero hp1 hp2)))
  meromorphicAt_variationAt_x p := by
    rw [variationAt_gaussX]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_gaussY, coe_chart_symm, Function.comp_id]
    exact (meromorphicAt_gaussEta p).neg

/-- `Ω = -(δy|_z dx - δx|_z dy) = η dx` (`δx = 0`, `δy = -η`), against the chart. -/
theorem gaussFamily_variationForm (p : ℂ) :
    gaussFamily.variationForm p = gaussEta p * deriv gaussX p := by
  show -(variationAt gaussY p * deriv (gaussX ∘ (extChartAt 𝓘(ℂ) p).symm)
      (extChartAt 𝓘(ℂ) p p) - variationAt (fun (_ : ℂ) => gaussX) p *
      deriv (gaussY 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) = _
  rw [variationAt_gaussY, variationAt_gaussX, coe_chart_symm, coe_chart]
  simp only [Function.comp_id, id, Pi.neg_apply, neg_mul, zero_mul, sub_zero, neg_neg]

/-- On `x = z + 1/z`, fixing `x` fixes a point `P 0 ≠ ±1` moving continuously: the only other
preimage of `x(P 0)` is `1/P 0 ≠ P 0`. -/
theorem eventually_eq_of_gaussX {P : ℂ → ℂ} (hc : ContinuousAt P 0) (h1 : P 0 ≠ 1)
    (h2 : P 0 ≠ -1) (h : ∀ᶠ t in 𝓝 0, gaussX (P t) = gaussX (P 0)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), P t = P 0 := by
  by_cases h0 : P 0 = 0
  · filter_upwards [h, hc.eventually (Metric.ball_mem_nhds (P 0) one_pos)] with t ht hb
    rw [h0] at ht hb ⊢
    by_contra hne
    have hx : P t + (P t)⁻¹ = 0 := by simpa [gaussX] using ht
    have h' : P t * (P t + (P t)⁻¹) = 0 := by rw [hx, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hne] at h'
    have hsq : P t * P t = -1 := eq_neg_of_add_eq_zero_left h'
    have hn : ‖P t‖ * ‖P t‖ = 1 := by rw [← norm_mul, hsq, norm_neg, norm_one]
    have hb' : ‖P t‖ < 1 := by simpa [dist_zero_right] using hb
    nlinarith [norm_nonneg (P t)]
  · have hne : P 0 - (P 0)⁻¹ ≠ 0 := by
      intro h'
      have hsq : P 0 * P 0 = 1 := by
        have e : P 0 = (P 0)⁻¹ := sub_eq_zero.1 h'
        calc P 0 * P 0 = P 0 * (P 0)⁻¹ := by rw [← e]
          _ = 1 := mul_inv_cancel₀ h0
      rcases mul_self_eq_one_iff.1 hsq with h | h
      · exact h1 h
      · exact h2 h
    filter_upwards [h, hc.eventually (Metric.ball_mem_nhds (P 0) (norm_pos_iff.2 hne)),
      hc.eventually_ne h0] with t ht hb hne'
    have ht' : P t + (P t)⁻¹ = P 0 + (P 0)⁻¹ := ht
    have key : (P t - P 0) * (P t * P 0 - 1) = 0 := by
      linear_combination (P t * P 0) * ht' - P 0 * mul_inv_cancel₀ hne' +
        P t * mul_inv_cancel₀ h0
    rcases mul_eq_zero.1 key with h' | h'
    · exact sub_eq_zero.1 h'
    · have e : P t = (P 0)⁻¹ := eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h')
      have hb' : dist (P t) (P 0) < ‖P 0 - (P 0)⁻¹‖ := hb
      rw [dist_eq_norm, e, ← norm_neg, neg_sub] at hb'
      exact (lt_irrefl _ hb').elim

/-- `η = z/(z² - 1)` has a simple pole at the branch point `1`. -/
theorem not_analyticAt_gaussEta_one : ¬ AnalyticAt ℂ gaussEta 1 := by
  intro h
  have h0 := h.meromorphicOrderAt_nonneg
  have h1 : meromorphicOrderAt gaussEta 1 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (meromorphicAt_gaussEta 1)]
    refine ⟨fun z => z * (z + 1)⁻¹, by fun_prop (disch := norm_num), by norm_num,
      Eventually.of_forall fun z => ?_⟩
    simp only [gaussEta, zpow_neg_one, smul_eq_mul]
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, div_eq_mul_inv, mul_inv]
    ring
  rw [h1] at h0
  exact absurd h0 (by decide)

end GaussPrep

section GaussianFamily

open GaussPrep

/-- Failing case: `x = z + 1/z` and `y_t = y - t z/(z² - 1)` with `t ≠ 0` are the `x`, `y` of no
spectral curve on `ℂ`: `1` is a branch point and `y_t` has a pole there. -/
theorem gaussY_not_spectralCurve {ι : Type*} (S : SpectralCurve ℂ ι) {t : ℂ} (ht : t ≠ 0)
    (hx : S.x = gaussX) : S.y ≠ gaussY t := by
  intro hy
  have h1 : (1 : ℂ) ∈ Set.range S.branchPoint := by
    rw [S.mem_range_branchPoint, hx]
    exact (gaussX_mem_range_iff 1).1 ((mem_range_gaussBranchPoint_iff 1).2 (Or.inl rfl))
  obtain ⟨i, hi⟩ := h1
  have h := analyticAt_y_branchPoint_plane S i
  rw [hi, hy] at h
  have hE : AnalyticAt ℂ gaussEta 1 :=
    ((analyticAt_const (v := t⁻¹)).mul ((analyticAt_gaussY₀ one_ne_zero).sub h)).congr
      (Eventually.of_forall fun z => by
        show t⁻¹ * (gaussY₀ z - (gaussY₀ z - t * gaussEta z)) = gaussEta z
        rw [sub_sub_cancel, inv_mul_cancel_left₀ ht])
  exact not_analyticAt_gaussEta_one hE

/-- Failing case: the fixed-`x` temperature family of the Gaussian curve, `x_t = z + 1/z`,
`y_t = y - t z/(z² - 1)` (`Ω = dz/z`), is the family of no deformation, of any curve along any
form: its member at `t = 1` would be a spectral curve with a pole of `y` at the branch point `1`. -/
theorem not_deformation_gaussFamily {ι : Type*} [Fintype ι] (S : SpectralCurve ℂ ι) (η : ℂ → ℂ)
    (E : S.Deformation η) : E.family ≠ gaussFamily := by
  intro hE
  refine gaussY_not_spectralCurve (E.curve 1) (t := 1) one_ne_zero ?_ ?_
  · exact (E.x_curve 1).trans (congrArg (fun F : SpectralCurveDeformation ℂ => F.x 1) hE)
  · exact (E.y_curve 1).trans (congrArg (fun F : SpectralCurveDeformation ℂ => F.y 1) hE)

/-- The variation form of the Gaussian family is `Ω = dz/z` (against the identity
chart), the third-kind differential with simple poles at the two poles `0`, `∞` of `y dx`. It
does not vanish at the branch points `±1`: that is why the family leaves the class.
Catalogue: qt-def-covariant-variation-operator-d. -/
theorem gaussFamily_variationForm_eq_inv {p : ℂ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ -1) :
    gaussFamily.variationForm p = p⁻¹ := by
  rw [gaussFamily_variationForm, (hasDerivAt_gaussX hp0).deriv, gaussEta]
  have := sq_sub_one_ne_zero hp1 hp2
  field_simp

end GaussianFamily

/-- A kernel that is `bAiry` has the pole clauses on every `x` with `dx = 2z dz`. -/
theorem isPlaneKernel_bAiry_of_deriv {x : ℂ → ℂ} (hd : ∀ w, deriv x w = 2 * w) :
    IsPlaneKernel x bAiry :=
  isPlaneKernel_of_sphere bAiry_symm fun z w hne h1 h2 => by
    have e : ∀ w, deriv x w = deriv (fun z : ℂ => z ^ 2) w := fun w =>
      (hd w).trans (deriv_sq w).symm
    simp only [e] at h1 h2 ⊢
    exact bAiry_mul_deriv z w hne h1 h2

/-- The square-root chart at `0` of a function `x = x(0) + z²` on `ℂ`: the identity. -/
def sqChartOf (x : ℂ → ℂ) (h0 : ∀ q, x q = x 0 + q ^ 2) : SimpleBranchChart x 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := refl_mem_maximalAtlas
  mem_source := trivial
  map_base := rfl
  neg_mem_target _ _ := trivial
  eq_sq q _ := h0 q

/-- The branched test curve with `x = x(0) + z²` in place of `x = z²`: `y = z`, the branch point
`0`, the kernel of the sphere `bAiry`, `du = 2 dz`, `Φ = 2z³/3`. -/
def branchCurveOf (x : ℂ → ℂ) (ha : ∀ p, AnalyticAt ℂ x p) (hd : ∀ w, deriv x w = 2 * w)
    (h0 : ∀ q, x q = x 0 + q ^ 2) : SpectralCurve ℂ Unit where
  x := x
  y z := z
  meromorphicAt_x p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (ha _).meromorphicAt
  meromorphicAt_y p := by
    rw [coe_chart_symm, Function.comp_id]
    exact analyticAt_id.meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := by
    rw [coe_chart_symm, Function.comp_id, coe_chart, id, hd]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨ha _, mul_zero 2⟩
    · rintro ⟨-, h⟩
      exact ⟨(), ((mul_eq_zero.1 h).resolve_left two_ne_zero).symm⟩
  branchChart _ := sqChartOf x h0
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => z) 0
    exact analyticAt_id
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => z) 0 ≠ 0
    simp
  bergman := bAiry
  bergman_symm := bAiry_symm
  bergman_diag := (isPlaneKernel_bAiry_of_deriv hd).bergman_diag
  bergman_offDiag := (isPlaneKernel_bAiry_of_deriv hd).bergman_offDiag
  genus := 1
  holomorphicForm _ z := z⁻¹
  holomorphicForm_analytic _ p := ⟨fun _ => 2, analyticAt_const, Eventually.of_forall fun z hz => by
    rw [coe_chart_symm, Function.comp_id, hd] at hz
    have hz0 : z ≠ 0 := fun h => hz (by rw [h, mul_zero])
    show ((extChartAt 𝓘(ℂ) p).symm z)⁻¹ * deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) z = 2
    rw [coe_chart_symm, Function.comp_id, id, hd, mul_comm 2 z, ← mul_assoc,
      inv_mul_cancel₀ hz0, one_mul]⟩
  primitive z := 2 / 3 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt ((fun z : ℂ => 2 / 3 * z ^ 3) ∘ (OpenPartialHomeomorph.refl ℂ).symm) _ z
    rw [coe_refl_symm, Function.comp_id]
    refine ((hasDerivAt_pow 3 z).const_mul (2 / 3 : ℂ)).congr_deriv ?_
    show _ = (OpenPartialHomeomorph.refl ℂ).symm z * (2 * z)
    rw [coe_refl_symm, id]
    ring

/-- At `x = z²` the curve `branchCurveOf` is the branched test curve with the kernel of the
sphere. -/
theorem branchCurveOf_sq (x : ℂ → ℂ) (ha hd h0) (hx : x = fun z => z ^ 2) :
    branchCurveOf x ha hd h0 = branchCurve bAiry isPlaneKernel_bAiry := by
  subst hx
  rfl

/-- The curves `E_t` of the family: `x_t = z² + s t`, `y = z`, the kernel of the sphere and
`du = 2 dz` held fixed. -/
def branchValueCurve (s t : ℂ) : SpectralCurve ℂ Unit :=
  branchCurveOf (fun z => z ^ 2 + s * t) (fun _ => by fun_prop)
    (fun w => ((hasDerivAt_pow 2 w).add_const (s * t)).deriv.trans (by simp))
    (fun q => by
      show q ^ 2 + s * t = 0 ^ 2 + s * t + q ^ 2
      ring)

theorem branchValueCurve_zero (s : ℂ) :
    branchValueCurve s 0 = branchCurve bAiry isPlaneKernel_bAiry := by
  unfold branchValueCurve
  exact branchCurveOf_sq _ _ _ _ (by funext z; ring)

theorem variationAt_sq_add (s : ℂ) :
    variationAt (fun (t : ℂ) (z : ℂ) => z ^ 2 + s * t) = fun _ => s := by
  funext q
  simp only [variationAt]
  exact (((hasDerivAt_id' (0 : ℂ)).const_mul s).const_add (q ^ 2)).deriv.trans (mul_one s)

theorem variationAt_id : variationAt (fun (_ : ℂ) (z : ℂ) => z) = fun _ => 0 := by
  funext q
  simp only [variationAt]
  exact (hasDerivAt_const (0 : ℂ) q).deriv

/-- The family `x_t = z² + s t`, `y_t = z`. -/
def branchValueFamily (s : ℂ) : SpectralCurveDeformation ℂ where
  x t z := z ^ 2 + s * t
  y _ z := z
  meromorphicAt_x t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z ^ 2 + s * t) _).meromorphicAt
  meromorphicAt_y t p := by
    rw [coe_chart_symm, Function.comp_id]
    exact analyticAt_id.meromorphicAt
  analyticAt_x := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact (analyticAt_snd.pow 2).add (analyticAt_const.mul analyticAt_fst)
  analyticAt_y := Eventually.of_forall fun p => by
    rw [coe_chart_symm, coe_chart]
    exact analyticAt_snd
  meromorphicAt_variationAt_x p := by
    rw [variationAt_sq_add]; exact analyticAt_const.meromorphicAt
  meromorphicAt_variationAt_y p := by
    rw [variationAt_id]; exact analyticAt_const.meromorphicAt

/-- `Ω = -(δy|_z dx - δx|_z dy) = s dz` (`δx = s`, `δy = 0`, `dy = dz`), against the chart. -/
theorem branchValueFamily_variationForm (s p : ℂ) :
    (branchValueFamily s).variationForm p = s := by
  show -(variationAt (fun (_ : ℂ) (z : ℂ) => z) p *
      deriv ((fun z : ℂ => z ^ 2 + s * 0) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt (fun (t : ℂ) (z : ℂ) => z ^ 2 + s * t) p *
      deriv ((fun z : ℂ => z) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) = s
  rw [variationAt_id, variationAt_sq_add, coe_chart_symm, coe_chart]
  show -((0 : ℂ) * deriv (fun z : ℂ => z ^ 2 + s * 0) p - s * deriv (fun z : ℂ => z) p) = s
  rw [zero_mul, (hasDerivAt_id' p).deriv, mul_one, zero_sub, neg_neg]

/-- The moving point: if `x_t(P t) = P(t)² + s t` stays at `x(P 0) = P(0)²`, `P` is continuous
at `0` and `P 0 ≠ 0`, then `P'(0) = -s/(2 P 0)`: `P t - P 0 = -s t/(P t + P 0)`. -/
theorem hasDerivAt_of_sq_add_eq {P : ℂ → ℂ} {s : ℂ} (hc : ContinuousAt P 0) (h0 : P 0 ≠ 0)
    (h : ∀ᶠ t in 𝓝 0, P t ^ 2 + s * t = P 0 ^ 2) : HasDerivAt P (-s / (2 * P 0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum : ContinuousAt (fun t => P t + P 0) 0 := hc.add continuousAt_const
  have h2 : P 0 + P 0 ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero h0
  have hne : ∀ᶠ t in 𝓝 (0 : ℂ), P t + P 0 ≠ 0 := hsum.eventually_ne h2
  have hlim : Tendsto (fun t => -s / (P t + P 0)) (𝓝 0) (𝓝 (-s / (2 * P 0))) := by
    have h3 := (continuousAt_const : ContinuousAt (fun _ : ℂ => -s) 0).div hsum h2
    rw [two_mul]
    exact h3
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,
    eventually_nhdsWithin_of_eventually_nhds hne, self_mem_nhdsWithin] with t ht hnt (ht0 : t ≠ 0)
  have e : P t - P 0 = -s * t / (P t + P 0) := by
    rw [eq_div_iff hnt]
    linear_combination ht
  rw [zero_add, smul_eq_mul, e]
  calc -s / (P t + P 0) = t⁻¹ * t * (-s / (P t + P 0)) := by
        rw [inv_mul_cancel₀ ht0, one_mul]
    _ = t⁻¹ * (-s * t / (P t + P 0)) := by ring

/-- Rauch's law for the kernel of the sphere along `x_t = z² + s t`: at fixed `x`-values,
`d/dt B(P t, Q t)|_{t=0} = s/(8 p³ q³)` against `dx dx`, the residue
`rauchBergmanVariation_branchCurve` at `c = s/2`. -/
theorem hasDerivAt_bAiry_of_sq_add {P Q : ℂ → ℂ} {s : ℂ} (hcP : ContinuousAt P 0)
    (hcQ : ContinuousAt Q 0) (hp : P 0 ≠ 0) (hq : Q 0 ≠ 0) (hpq : P 0 ≠ Q 0)
    (hP : ∀ᶠ t in 𝓝 0, P t ^ 2 + s * t = P 0 ^ 2)
    (hQ : ∀ᶠ t in 𝓝 0, Q t ^ 2 + s * t = Q 0 ^ 2) :
    HasDerivAt (fun t => bAiry (P t) (Q t)) (s / 2 / (4 * P 0 ^ 3 * Q 0 ^ 3)) 0 := by
  have hP' := hasDerivAt_of_sq_add_eq hcP hp hP
  have hQ' := hasDerivAt_of_sq_add_eq hcQ hq hQ
  have hd : P 0 - Q 0 ≠ 0 := sub_ne_zero.2 hpq
  have hD := ((hP'.const_mul 4).mul hQ').mul ((hP'.sub hQ').mul (hP'.sub hQ'))
  have hD0 : 4 * P 0 * Q 0 * ((P 0 - Q 0) * (P 0 - Q 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hp) hq) (mul_ne_zero hd hd)
  have e : (fun t => bAiry (P t) (Q t)) =
      fun t => (4 * P t * Q t * ((P t - Q t) * (P t - Q t)))⁻¹ := by
    funext t
    unfold bAiry
    rw [one_div, sq]
  rw [e]
  refine (hD.inv hD0).congr_deriv ?_
  show -((4 * (-s / (2 * P 0)) * Q 0 + 4 * P 0 * (-s / (2 * Q 0))) *
          ((P 0 - Q 0) * (P 0 - Q 0)) +
        4 * P 0 * Q 0 * ((-s / (2 * P 0) - -s / (2 * Q 0)) * (P 0 - Q 0) +
          (P 0 - Q 0) * (-s / (2 * P 0) - -s / (2 * Q 0)))) /
      (4 * P 0 * Q 0 * ((P 0 - Q 0) * (P 0 - Q 0))) ^ 2 = s / 2 / (4 * P 0 ^ 3 * Q 0 ^ 3)
  field_simp
  ring

/-- Rauch's law for the form `du = z⁻¹ dx` along `x_t = z² + s t`: at a fixed `x`-value,
`d/dt (P t)⁻¹|_{t=0} = s/(2 p³)` against `dx`, the residue
`rauchHolomorphicFormVariation_branchCurve` at `c = s/2`. -/
theorem hasDerivAt_inv_of_sq_add {P : ℂ → ℂ} {s : ℂ} (hcP : ContinuousAt P 0) (hp : P 0 ≠ 0)
    (hP : ∀ᶠ t in 𝓝 0, P t ^ 2 + s * t = P 0 ^ 2) :
    HasDerivAt (fun t => (P t)⁻¹) (s / 2 / P 0 ^ 3) 0 := by
  refine ((hasDerivAt_of_sq_add_eq hcP hp hP).inv hp).congr_deriv ?_
  show -(-s / (2 * P 0)) / P 0 ^ 2 = s / 2 / P 0 ^ 3
  ring

/-- A deformation with a branch point, inside the class: on the branched curve with the kernel
of the sphere, the family `x_t = z² + s t`, `y_t = z` with the kernel and `du` held fixed is a
deformation along `η = s/(2z)` (`Ω = s dz`). Rauch's law holds along it with the two residues
`s/(8 p³ q³)` and `s/(2 p³)`, not `0`. -/
theorem exists_branchValueDeformation (s : ℂ) :
    ∃ E : (branchCurve bAiry isPlaneKernel_bAiry).Deformation (fun z => s / (2 * z)),
      (∀ t, E.family.x t = fun z => z ^ 2 + s * t) ∧ (∀ t, E.family.y t = fun z => z) ∧
        ∀ t, (E.curve t).bergman = bAiry := by
  have hη : (fun z : ℂ => s / (2 * z)) = fun z => s / 2 * z⁻¹ := by
    funext z
    ring
  exact ⟨{ curve := branchValueCurve s
           curve_zero := branchValueCurve_zero s
           genus_curve _ := rfl
           family := branchValueFamily s
           x_curve _ := rfl
           y_curve _ := rfl
           variationForm_eq := ⟨{0}ᶜ, isOpen_compl_singleton, dense_compl_singleton 0,
             fun p hp => by
               have hp0 : p ≠ 0 := hp
               rw [branchValueFamily_variationForm, coe_chart_symm, coe_chart]
               show s = s / (2 * p) * deriv (fun z : ℂ => z ^ 2) p
               rw [deriv_sq]
               calc s = s * ((2 * p)⁻¹ * (2 * p)) := by
                     rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hp0), mul_one]
                 _ = s / (2 * p) * (2 * p) := by ring⟩
           hasDerivAt_bergman P Q hcP hcQ hP hQ hP0 hQ0 hPQ := by
             have hp : P 0 ≠ 0 := fun h => hP0 ⟨(), h.symm⟩
             have hq : Q 0 ≠ 0 := fun h => hQ0 ⟨(), h.symm⟩
             rw [hη, rauchBergmanVariation_branchCurve (s / 2) hp hq]
             exact hasDerivAt_bAiry_of_sq_add (s := s) hcP hcQ hp hq hPQ hP hQ
           hasDerivAt_holomorphicForm j P hcP hP hP0 := by
             have hp : P 0 ≠ 0 := fun h => hP0 ⟨(), h.symm⟩
             rw [hη, rauchHolomorphicFormVariation_branchCurve (s / 2) j hp]
             exact hasDerivAt_inv_of_sq_add (s := s) hcP hp hP },
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The hypothesis of `fillingFractionVariation_linear` has a term for the kernel of the sphere:
the deformation `x_t = z² - 4πi t`, `y_t = z` of the branched curve is one along
`Ω = -2πi du = -2πi z⁻¹ dx` (`η = s/(2z)` at `s = -4πi`). -/
theorem exists_fillingFractionDeformation_branchCurve :
    ∃ E : (branchCurve bAiry isPlaneKernel_bAiry).Deformation
        ((branchCurve bAiry isPlaneKernel_bAiry).fillingFractionForm 0),
      ∀ t, E.family.x t = fun z => z ^ 2 + -(4 * π * I) * t := by
  have key : ∀ η : ℂ → ℂ, (fun z : ℂ => -(4 * π * I) / (2 * z)) = η →
      ∃ E : (branchCurve bAiry isPlaneKernel_bAiry).Deformation η,
        ∀ t, E.family.x t = fun z => z ^ 2 + -(4 * π * I) * t := by
    rintro _ rfl
    obtain ⟨E, hE, -, -⟩ := exists_branchValueDeformation (-(4 * π * I))
    exact ⟨E, hE⟩
  refine key _ ?_
  funext z
  show -(4 * π * I) / (2 * z) = -(2 * π * I) * z⁻¹
  ring

/-- Along the exhibited filling-fraction deformation of the branched curve with the kernel of
the sphere, Rauch's `δτ = 8πi · (-2πi) = 16π²` and `D_{-2πi du} (t + κ₀₀) = 1 + 4 δτ` at
`κ = (2)`. -/
theorem fillingFractionVariation_branchCurve :
    (branchCurve bAiry isPlaneKernel_bAiry).fillingFractionVariation kappaTwo 0
      exists_fillingFractionDeformation_branchCurve.choose
      (fun t κ => t + κ 0 0) = 1 + 4 * (8 * π * I * -(2 * π * I)) :=
  fillingFractionVariation_linear _ _ _

end TopologicalRecursion.CovariantSanity
