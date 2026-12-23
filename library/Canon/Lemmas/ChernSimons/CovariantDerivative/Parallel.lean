/-
Parallel sections of a unitary covariant derivative.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.ChernSimons.CovariantDerivative.Basic
import Canon.Lemmas.ChernSimons.CovariantDerivative.UnitSection
import Canon.Lemmas.ChernSimons.VariationFamilies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parallel sections of a unitary covariant derivative

The parallel unit sections of a unitary covariant derivative over the connections of a surface
bundle.

## Main results

* `ChernSimons.SurfaceBundle.UnitaryDerivative.exists_form`: the derivative of a unit section is a
  smooth one-form times the section.
* `ChernSimons.SurfaceBundle.UnitaryDerivative.exists_section_deriv_eq_zero`: unit sections along
  families of paths, parallel on each path.
* `ChernSimons.SurfaceBundle.UnitaryDerivative.IsParallel.exists_smul_eq`: uniqueness.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {L : P.Connection → Type} [∀ A, AddCommGroup (L A)]
  [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}

namespace UnitaryDerivative

variable (D : UnitaryDerivative P L unit smooth)
  (hL : P.IsSmoothHermitianLineBundle L unit smooth) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

include hL

/-- The derivative of a smooth unit section is the product of the section and `i` times a smooth
real one-form. -/
theorem exists_form {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {σ : ∀ v, L (γ v)}
    (hσ : smooth V γ σ) (hu : ∀ v, σ v ∈ unit (γ v)) :
    ∃ c : V → V →ₗ[ℝ] ℝ, (∀ v u, D.deriv V γ σ v u = ((c v u : ℂ) * Complex.I) • σ v) ∧
      ∀ u, ContDiff ℝ ∞ fun v => c v u := by
  choose c hc using D.deriv_unit hγ hσ hu
  have inj : ∀ v {x y : ℝ}, ((x : ℂ) * Complex.I) • σ v = ((y : ℂ) * Complex.I) • σ v → x = y :=
    fun v x y h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero
      (smul_left_injective ℂ (hL.ne_zero_of_mem_unit (hu v)) h))
  refine ⟨fun v => { toFun := c v
                     map_add' := fun x y => inj v ?_
                     map_smul' := fun r x => inj v ?_ }, hc, fun u => ?_⟩
  · rw [← hc, map_add, hc, hc, ← add_smul, ← add_mul, ← Complex.ofReal_add]
  · rw [← hc, map_smul, hc, RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    exact smul_smul (r : ℂ) ((c v x : ℂ) * Complex.I) (σ v)
  · have h : smooth V γ fun v => ((c v u : ℂ) * Complex.I) • σ v := by
      simpa only [hc] using D.smooth_deriv hγ hσ u
    simpa [Function.comp_def] using
      Complex.imCLM.contDiff.comp ((hL.smooth_smul_iff hγ hσ hu).1 h)

/-- **Parallel unit sections of a family of paths.** -/
theorem exists_section_deriv_eq_zero {Γ : V × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) :
    ∃ p : ∀ z, L (Γ z), smooth (V × ℝ) Γ p ∧ (∀ z, p z ∈ unit (Γ z)) ∧
      ∀ z, D.deriv (V × ℝ) Γ p z (0, 1) = 0 := by
  obtain ⟨e, he, hu⟩ := hL.exists_section hΓ
  obtain ⟨c, hc, hcs⟩ := D.exists_form hL hΓ he hu
  let b : V × ℝ → ℝ := fun z => c z (0, 1)
  have hb : ContDiff ℝ ∞ b := hcs (0, 1)
  let B : V × ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..z.2, b (z.1, s)
  have hB : ContDiff ℝ ∞ B := by
    have h1 : ContDiff ℝ ∞ fun z : V × ℝ => ∫ s in (0 : ℝ)..1, b (z.1, s * z.2) :=
      contDiff_intervalIntegral_of_contDiff (hb.comp
        (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)))
    have h2 : B = fun z => z.2 * ∫ s in (0 : ℝ)..1, b (z.1, s * z.2) := funext fun z => by
      simpa using (intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
        (f := fun s => b (z.1, s)) z.2).symm
    rw [h2]
    exact contDiff_snd.mul h1
  have hBd : ∀ z : V × ℝ, HasDerivAt (fun t => B (z.1, t)) (b z) z.2 := fun z => by
    have hz : Continuous fun s => b (z.1, s) := hb.continuous.comp (Continuous.prodMk_right z.1)
    exact intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable _ _)
      hz.aestronglyMeasurable.stronglyMeasurableAtFilter hz.continuousAt
  let f : V × ℝ → ℂ := fun z => Complex.exp (-(B z * Complex.I))
  have hf : ContDiff ℝ ∞ f :=
    ((Complex.ofRealCLM.contDiff.comp hB).mul contDiff_const).neg.cexp
  refine ⟨fun z => f z • e z, (hL.smooth_smul_iff hΓ he hu).2 hf, fun z => ?_, fun z => ?_⟩
  · have h := hL.smul_mem_unit (hu z) (Circle.exp (-B z))
    rwa [Circle.coe_exp, Complex.ofReal_neg, neg_mul] at h
  · have h1 : HasDerivAt (f ∘ fun t => (z.1, t)) (fderiv ℝ f z (0, 1)) z.2 :=
      ((hf.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    rw [D.deriv_smul hΓ hf he, hc,
      h1.unique ((hBd z).ofReal_comp.mul_const Complex.I).neg.cexp, smul_smul, ← add_smul]
    exact smul_eq_zero_of_left (by simp [b, f]) _

/-- Along a smooth path there is a parallel unit section. -/
theorem exists_isParallel {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ p, D.IsParallel γ p ∧ ∀ t, p t ∈ unit (γ t) := by
  have hΓ : P.IsSmoothFamily fun z : ℝ × ℝ => γ z.2 := IsSmoothFamily.comp hγ contDiff_snd
  obtain ⟨p, hp, hu, hd⟩ := D.exists_section_deriv_eq_zero hL hΓ
  have hr : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
  refine ⟨fun t => p (0, t), ⟨hL.smooth_comp hΓ hp hr, fun t => ?_⟩, fun t => hu (0, t)⟩
  have h : fderiv ℝ (fun t : ℝ => ((0 : ℝ), t)) t 1 = (0, 1) :=
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).deriv
  exact (D.deriv_comp hΓ hp hr t 1).trans ((congrArg _ h).trans (hd _))

variable {D} in
/-- **Uniqueness of parallel sections**: each is a multiple of a parallel unit section. -/
theorem IsParallel.exists_smul_eq {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {p σ : ∀ t, L (γ t)} (hp : D.IsParallel γ p) (hu : ∀ t, p t ∈ unit (γ t))
    (hσ : D.IsParallel γ σ) : ∃ z : ℂ, ∀ t, σ t = z • p t := by
  choose f hf using fun t => hL.exists_smul_eq (hu t) (σ t)
  obtain rfl : (fun t => f t • p t) = σ := funext hf
  have hfs : ContDiff ℝ ∞ f := (hL.smooth_smul_iff hγ hp.1 hu).1 hσ.1
  have h0 : ∀ t, _root_.deriv f t = 0 := fun t => by
    have h := (D.deriv_smul hγ hfs hp.1 t 1).symm.trans (hσ.2 t)
    rw [hp.2, smul_zero, add_zero, fderiv_apply_one_eq_deriv] at h
    exact (smul_eq_zero_iff_left (hL.ne_zero_of_mem_unit (hu t))).1 h
  exact ⟨f 0, fun t => congrArg (· • p t)
    (is_const_of_deriv_eq_zero (hfs.differentiable (by simp)) h0 t 0)⟩

end UnitaryDerivative

end ChernSimons.SurfaceBundle

end
