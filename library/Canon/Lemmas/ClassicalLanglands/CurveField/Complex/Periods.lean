/-
The periods of a compact Riemann surface from its functions without zero.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Dipole
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.CircleForms
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Hodge
import Mathlib.Geometry.Manifold.Complex
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Periods

A smooth function `u` without zero gives the functional `θ ↦ ∫ (∂̄u / u) θ` on holomorphic forms.
On a compact connected surface it vanishes exactly when `u` has a continuous logarithm, and every
class of maps to the circle is the phase of such a function.  So these functionals form a group
isomorphic to the classes of maps to the circle.

## Main definitions

* `smoothUnits X`, `dualPairing X`, `logDbar X`, `periods X`.

## Main results

* `dualPairing_eq_zero_iff`, `ker_periodMap_eq`, `periodsEquiv`.
-/

open Set Filter Bruschlinsky StableMappingClass.Moduli RiemannSurface
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace CurveField.Complex

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The smooth functions without zero. -/
def smoothUnits : Subgroup (X → ℂ)ˣ where
  carrier := {u | IsSmoothFunction (u : X → ℂ)}
  one_mem' := isSmoothFunction_const 1
  mul_mem' := fun ha hb => ha.mul hb
  inv_mem' := fun {u} hu e => by
    refine ((hu e).inv fun z _ => ?_).congr fun z _ => ?_
    · exact (u.isUnit.map (Pi.evalMonoidHom (fun _ => ℂ) (e.1.symm z))).ne_zero
    · exact eq_inv_of_mul_eq_one_left (congrFun u.inv_mul (e.1.symm z))

variable {X}

/-- A function of the group has no zero. -/
theorem smoothUnits.ne_zero (u : smoothUnits X) (x : X) : ((u : (X → ℂ)ˣ) : X → ℂ) x ≠ 0 :=
  (u.1.isUnit.map (Pi.evalMonoidHom (fun _ => ℂ) x)).ne_zero

/-- A smooth function without zero as an element of the group. -/
def smoothUnits.ofFun (u : X → ℂ) (hu : IsSmoothFunction u) (h0 : ∀ x, u x ≠ 0) : smoothUnits X :=
  ⟨⟨u, fun x => (u x)⁻¹, funext fun x => mul_inv_cancel₀ (h0 x),
    funext fun x => inv_mul_cancel₀ (h0 x)⟩, hu⟩

/-- The inverse is the pointwise inverse. -/
theorem smoothUnits.coe_inv_apply (u : smoothUnits X) (x : X) :
    ((u⁻¹ : smoothUnits X) : (X → ℂ)ˣ).1 x = (u.1.1 x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrFun u.1.inv_mul x)

variable [RiemannSurface X]

/-- The logarithmic `∂̄` of a function without zero. -/
def smoothUnits.form (u : smoothUnits X) : zeroOneForms X :=
  ⟨fun e z => ((u⁻¹ : smoothUnits X) : (X → ℂ)ˣ).1 (e.1.symm z) * dbar u.1.1 e z,
    mul_mem_zeroOneForms (u⁻¹).2 (dbar_mem u.2)⟩

/-- The logarithmic `∂̄` in a chart. -/
theorem smoothUnits.form_apply (u : smoothUnits X) (e : atlas ℂ X) (z : ℂ) :
    (smoothUnits.form u).1 e z = dbar u.1.1 e z / u.1.1 (e.1.symm z) := by
  simp [smoothUnits.form, div_eq_inv_mul]

variable (X) in
/-- The logarithmic `∂̄` is additive. -/
def logDbar : Additive (smoothUnits X) →+ zeroOneForms X :=
  AddMonoidHom.mk' (fun u => (smoothUnits.form (Additive.toMul u))) fun u v => by
    refine Subtype.ext (funext fun e => funext fun z => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, smoothUnits.form_apply, toMul_add, Subgroup.coe_mul,
      Units.val_mul]
    by_cases hz : z ∈ e.1.target
    · rw [(dbar_mul (Additive.toMul u).2 (Additive.toMul v).2 e hz).2, Pi.mul_apply]
      field_simp [smoothUnits.ne_zero]
    · simp [dbar, indicator_of_notMem hz]

/-- A smooth function without zero is a weak solution of the zero divisor. -/
theorem smoothUnits.isWeakSolution (u : smoothUnits X) :
    IsWeakSolution (0 : X →₀ ℤ) u.1.1 (smoothUnits.form u).1 := by
  refine ⟨(smoothUnits.form u).2, fun p => ⟨u.1.1 ∘ (chartAt ℂ p).symm, smoothUnits.ne_zero u _, ?_, ?_, ?_⟩⟩
  · exact (u.2 (chartMem p)).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  · filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    rw [smoothUnits.form_apply, dbar, indicator_of_mem (show z ∈ (chartMem p).1.target from hz),
      Function.comp_apply, div_mul_cancel₀ _ (smoothUnits.ne_zero u _)]
  · exact Eventually.of_forall fun z => by simp

/-- The form of a weak solution of the zero divisor is a logarithmic `∂̄`. -/
theorem IsWeakSolution.exists_smoothUnits {f : X → ℂ} {σ : zeroOneForms X}
    (h : IsWeakSolution (0 : X →₀ ℤ) f σ.1) : ∃ u : smoothUnits X, (smoothUnits.form u) = σ := by
  obtain ⟨u, hu, h0, hud⟩ := h.exists_unit
  refine ⟨smoothUnits.ofFun u hu h0, Subtype.ext (funext fun e => funext fun z => ?_)⟩
  rw [smoothUnits.form_apply]
  by_cases hz : z ∈ e.1.target
  · simp [smoothUnits.ofFun, hud e z hz, h0]
  · simp [smoothUnits.ofFun, dbar, indicator_of_notMem hz, (σ.2 e e).2.1 hz]

/-- The phase of a function without zero. -/
def smoothUnits.phase (u : smoothUnits X) : C(X, Circle) :=
  ⟨fun x => ⟨u.1.1 x / ‖u.1.1 x‖, mem_sphere_zero_iff_norm.2 (by
      simp [smoothUnits.ne_zero u x])⟩,
    (u.2.continuous.div₀ (Complex.continuous_ofReal.comp u.2.continuous.norm)
      fun x => by simp [smoothUnits.ne_zero u x]).subtype_mk _⟩

variable (X) in
/-- The class of the phase is additive. -/
def phaseClass : Additive (smoothUnits X) →+ H1 X :=
  AddMonoidHom.mk' (fun u => cls (smoothUnits.phase (Additive.toMul u))) fun u v => by
    rw [← cls_mul]
    refine congrArg cls (ContinuousMap.ext fun x => Subtype.ext ?_)
    simp only [smoothUnits.phase, ContinuousMap.mul_apply, toMul_add,
      Subgroup.coe_mul, Units.val_mul, Pi.mul_apply, Circle.coe_mul, norm_mul, Complex.ofReal_mul]
    exact (div_mul_div_comm _ _ _ _).symm

omit [RiemannSurface X] in
/-- A null phase gives a smooth logarithm. -/
theorem smoothUnits.exists_log (u : smoothUnits X) (h : IsNull (smoothUnits.phase u)) :
    ∃ l : X → ℂ, IsSmoothFunction l ∧ ∀ x, u.1.1 x = Complex.exp (l x) := by
  obtain ⟨G, hG⟩ := h
  have h0 := smoothUnits.ne_zero u
  set l : X → ℂ := fun x => (Real.log ‖u.1.1 x‖ : ℂ) + G x * Complex.I
  have hl : Continuous l := ((Complex.continuous_ofReal.comp
    (u.2.continuous.norm.log fun x => norm_ne_zero_iff.2 (h0 x))).add
      ((Complex.continuous_ofReal.comp G.continuous).mul continuous_const))
  have hexp : ∀ x, u.1.1 x = Complex.exp (l x) := fun x => by
    have hn : 0 < ‖u.1.1 x‖ := norm_pos_iff.2 (h0 x)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn, ← Circle.coe_exp, ← hG]
    simp only [smoothUnits.phase]
    show u.1.1 x = (‖u.1.1 x‖ : ℂ) * (u.1.1 x / (‖u.1.1 x‖ : ℂ))
    rw [mul_div_cancel₀ _ (by simpa using h0 x)]
  refine ⟨l, fun e z hz => ContDiffAt.contDiffWithinAt ?_, hexp⟩
  have hc : ContinuousAt (fun w => (l (e.1.symm w) - l (e.1.symm z)).im) z :=
    Complex.continuous_im.continuousAt.comp
      (((hl.continuousAt.comp (e.1.continuousAt_symm hz)).sub continuousAt_const))
  have hev : ∀ᶠ w in 𝓝 z, |(l (e.1.symm w) - l (e.1.symm z)).im| < π := by
    have := hc.abs.eventually_lt_const (show |(l (e.1.symm z) - l (e.1.symm z)).im| < π by
      simp [Real.pi_pos])
    exact this
  have hq : ContDiffAt ℝ ∞ (fun w => u.1.1 (e.1.symm w) / u.1.1 (e.1.symm z)) z :=
    ((u.2 e).contDiffAt (e.1.open_target.mem_nhds hz)).div_const _
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun w => Complex.log (u.1.1 (e.1.symm w) / u.1.1 (e.1.symm z)) + l (e.1.symm z)) ?_ ?_
  · refine ContDiffAt.add (((Complex.contDiffAt_log ?_).restrict_scalars ℝ).comp z hq)
      contDiffAt_const
    simp [h0]
  · filter_upwards [hev] with w hw
    rw [hexp, hexp, ← Complex.exp_sub, Complex.log_exp (abs_lt.1 hw).1 (abs_lt.1 hw).2.le,
      sub_add_cancel, Function.comp_apply]

/-- Every class of maps to the circle is the class of a phase. -/
theorem phaseClass_surjective [CompactSpace X] : Function.Surjective (phaseClass X) := fun α => by
  obtain ⟨v, b, hv, hb⟩ := exists_isPhaseForm_cls_eq α
  have hsm : IsSmoothFunction fun x => (v x : ℂ) := fun e z hz => by
    obtain ⟨W, F, hx, hF, hFv⟩ := hb.2 (e.1.symm z)
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
      (f := fun w => Complex.exp ((F (e.1.symm w) : ℂ) * Complex.I)) ?_ ?_)
    · exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (contDiffAt_chartReading hF.isOpen hF.contMDiffOn e.2 hz hx).1).mul
          contDiffAt_const).cexp (𝕜 := ℝ))
    · filter_upwards [(e.1.continuousAt_symm hz).eventually_mem (hF.isOpen.mem_nhds hx)] with w hw
      simp [Function.comp_apply, hFv _ hw, Circle.coe_exp]
  refine ⟨Additive.ofMul (smoothUnits.ofFun _ hsm fun x => Circle.coe_ne_zero _), ?_⟩
  show cls _ = α
  rw [← hv]
  refine congrArg cls (ContinuousMap.ext fun x => Subtype.ext ?_)
  show (v x : ℂ) / ((‖(v x : ℂ)‖ : ℝ) : ℂ) = v x
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

variable [CompactSpace X]

variable (X) in
/-- A form of type `(0, 1)` as a functional on the holomorphic forms. -/
def dualPairing : zeroOneForms X →ₗ[ℂ] Module.Dual ℂ (holomorphicOneForms X) :=
  LinearMap.mk₂ ℂ (fun σ θ => formPairing σ.1 θ.1)
    (fun σ σ' θ => by
      rw [formPairing, formPairing, formPairing, ← integralForm_add
        (isDensity_zeroOne_mul σ.2 θ.2) (isDensity_zeroOne_mul σ'.2 θ.2)]
      congr 1
      funext e z
      simp [add_mul])
    (fun c σ θ => by
      rw [formPairing, formPairing, smul_eq_mul, ← integralForm_smul]
      congr 1
      funext e z
      simp [mul_assoc])
    (fun σ θ θ' => by
      rw [formPairing, formPairing, formPairing, ← integralForm_add
        (isDensity_zeroOne_mul σ.2 θ.2) (isDensity_zeroOne_mul σ.2 θ'.2)]
      congr 1
      funext e z
      simp [mul_add])
    (fun c σ θ => by
      rw [formPairing, formPairing, smul_eq_mul, ← integralForm_smul]
      congr 1
      funext e z
      simp [mul_left_comm])

/-- The pairing of a form as a functional is the pairing. -/
theorem dualPairing_apply (σ : zeroOneForms X) (θ : holomorphicOneForms X) :
    dualPairing X σ θ = formPairing σ.1 θ.1 :=
  rfl

/-- A form pairs to zero exactly when it is `∂̄` of a function. -/
theorem dualPairing_eq_zero_iff {σ : zeroOneForms X} :
    dualPairing X σ = 0 ↔ ∃ u, IsSmoothFunction u ∧ dbar u = σ.1 := by
  rw [exists_dbar_eq_iff σ.2]
  exact ⟨fun h θ hθ => LinearMap.congr_fun h ⟨θ, hθ⟩, fun h => LinearMap.ext fun θ => h θ.1 θ.2⟩

variable (X) in
/-- The functional of a function without zero. -/
def periodMap : Additive (smoothUnits X) →+ Module.Dual ℂ (holomorphicOneForms X) :=
  (dualPairing X).toAddMonoidHom.comp (logDbar X)

variable (X) in
/-- The periods: the functionals of the functions without zero. -/
def periods : AddSubgroup (Module.Dual ℂ (holomorphicOneForms X)) :=
  (periodMap X).range

/-- The periods are the functionals of the weak solutions of the zero divisor. -/
theorem mem_periods_iff {v : Module.Dual ℂ (holomorphicOneForms X)} :
    v ∈ periods X ↔ ∃ (f : X → ℂ) (σ : zeroOneForms X),
      IsWeakSolution (0 : X →₀ ℤ) f σ.1 ∧ dualPairing X σ = v := by
  refine ⟨?_, fun ⟨f, σ, h, hv⟩ => ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, _, (smoothUnits.isWeakSolution (Additive.toMul u)), rfl⟩
  · obtain ⟨u, hu⟩ := h.exists_smoothUnits
    exact ⟨Additive.ofMul u, by simp [periodMap, logDbar, hu, hv]⟩

/-- A smooth function with `∂̄ = 0` on a compact connected surface is constant. -/
theorem exists_eq_const_of_dbar_eq_zero [ConnectedSpace X] {v : X → ℂ} (hv : IsSmoothFunction v)
    (h : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, wirtingerBar (v ∘ e.1.symm) z = 0) :
    ∃ c, v = fun _ => c := by
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v := fun x => by
    refine (mdifferentiableAt_iff v x).2 ⟨hv.continuous.continuousAt, ?_⟩
    have hx := mem_chart_target ℂ x
    simpa [Function.comp_def, chartAt_self_eq] using
      (differentiableAt_of_wirtingerBar_eq_zero (hv.differentiableAt (chartMem x) hx)
        (h (chartMem x) _ hx)).differentiableWithinAt
  exact hd.exists_eq_const_of_compactSpace

/-- **A period vanishes exactly when the phase has a logarithm.** -/
theorem ker_periodMap_eq [ConnectedSpace X] : (periodMap X).ker = (phaseClass X).ker := by
  ext a
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective a
  simp only [AddMonoidHom.mem_ker, phaseClass, periodMap, logDbar, AddMonoidHom.mk'_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, toMul_ofMul, cls_eq_zero_iff,
    LinearMap.toAddMonoidHom_coe]
  rw [dualPairing_eq_zero_iff]
  constructor
  · rintro ⟨l, hl, hlu⟩
    set v : X → ℂ := fun x => u.1.1 x * Complex.exp (-l x)
    have hexp : IsSmoothFunction fun x => Complex.exp (-l x) := fun e => (hl e).neg.cexp (𝕜 := ℝ)
    have hv : IsSmoothFunction v := u.2.mul hexp
    obtain ⟨c, hc⟩ := exists_eq_const_of_dbar_eq_zero hv fun e z hz => by
      have hdu := u.2.differentiableAt e hz
      have hdl := hl.differentiableAt e hz
      have hde : wirtingerBar ((fun x => Complex.exp (-l x)) ∘ e.1.symm) z =
          -wirtingerBar (l ∘ e.1.symm) z * Complex.exp (-l (e.1.symm z)) := by
        have h1 := (wirtinger_comp (f := fun w => Complex.exp (-w)) (g := l ∘ e.1.symm) (z := z)
          (((Complex.differentiableAt_exp (𝕜 := ℂ)).comp _ differentiableAt_fun_id.neg
            ).restrictScalars ℝ) hdl).2
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-l (e.1.symm z)))
            ((l ∘ e.1.symm) z) := by
          simpa using ((hasDerivAt_id ((l ∘ e.1.symm) z)).neg.cexp)
        rw [(wirtinger_of_differentiableAt h2.differentiableAt).2,
          (wirtinger_of_differentiableAt h2.differentiableAt).1, h2.deriv] at h1
        simp only [Function.comp_def] at h1 ⊢
        rw [h1]
        ring
      rw [show v ∘ e.1.symm = fun w => (u.1.1 ∘ e.1.symm) w *
          ((fun x => Complex.exp (-l x)) ∘ e.1.symm) w from rfl,
        (wirtinger_mul hdu (hexp.differentiableAt e hz)).2, hde]
      have h3 := congrFun (congrFun hlu e) z
      simp only [smoothUnits.form_apply, dbar, indicator_of_mem hz] at h3
      rw [eq_div_iff (smoothUnits.ne_zero u _)] at h3
      simp only [Function.comp_apply]
      linear_combination -(Complex.exp (-l (e.1.symm z))) * h3
    have hu : ∀ x, u.1.1 x = c * Complex.exp (l x) := fun x => by
      have h1 : u.1.1 x * Complex.exp (-l x) = c := congrFun hc x
      rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    obtain ⟨d, rfl⟩ : ∃ d, Complex.exp d = c := ⟨Complex.log c, Complex.exp_log fun hc0 => by
      obtain ⟨x⟩ : Nonempty X := inferInstance
      exact smoothUnits.ne_zero u x (by rw [hu, hc0, zero_mul])⟩
    refine ⟨⟨fun x => (d + l x).im, Complex.continuous_im.comp
      (continuous_const.add hl.continuous)⟩, fun x => Subtype.ext ?_⟩
    simp only [smoothUnits.phase, ContinuousMap.coe_mk, Circle.coe_exp, hu, ← Complex.exp_add,
      Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    show Complex.exp (d + l x - ((d + l x).re : ℂ)) = _
    congr 1
    rw [sub_eq_iff_eq_add']
    exact (Complex.re_add_im _).symm
  · intro h
    obtain ⟨l, hl, hlu⟩ := (smoothUnits.exists_log u) h
    refine ⟨l, hl, funext fun e => funext fun z => ?_⟩
    rw [smoothUnits.form_apply]
    by_cases hz : z ∈ e.1.target
    · have hfun : u.1.1 = fun x => Complex.exp (l x) := funext hlu
      have h1 := (wirtinger_comp (f := Complex.exp) (g := l ∘ e.1.symm) (z := z)
        ((Complex.differentiableAt_exp (𝕜 := ℂ)).restrictScalars ℝ) (hl.differentiableAt e hz)).2
      rw [(wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).2,
        (wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).1,
        Complex.deriv_exp] at h1
      simp only [dbar, indicator_of_mem hz, hfun]
      rw [show (fun x => Complex.exp (l x)) ∘ e.1.symm = Complex.exp ∘ l ∘ e.1.symm from rfl, h1,
        eq_div_iff (Complex.exp_ne_zero _)]
      simp [mul_comm]
    · simp [dbar, indicator_of_notMem hz]

variable (X) in
/-- **The periods are the classes of maps to the circle.** -/
def periodsEquiv [ConnectedSpace X] : periods X ≃+ H1 X :=
  (QuotientAddGroup.quotientKerEquivRange (periodMap X)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq ker_periodMap_eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (phaseClass X) phaseClass_surjective))

end CurveField.Complex
