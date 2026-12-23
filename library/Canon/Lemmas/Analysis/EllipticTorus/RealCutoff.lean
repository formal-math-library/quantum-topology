/-
Real cut-off functions supported in the cube as kernels.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CutoffKernel

/-!
# Kernels of cut-off functions in the cube

A real smooth function supported in the open cube gives, through its periodisation, a kernel
whose convolution is the multiplication by the function.

## Main definitions

* `EllipticTorus.cutKer`: the kernel of a real function on the cube.

## Main results

* `EllipticTorus.coeff_cut_smul`: multiplication is convolution with the kernel.
* `EllipticTorus.localises_cutKer`: locality of nested cut-offs.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- The coefficients of the periodisation of a real function. -/
def cutKer (θ : (ι → ℝ) → ℝ) : (ι → ℤ) → ℂ := coeff (periodize fun x => (θ x : ℂ))

omit [Fintype ι] in
/-- The complexification of a real function has the same support. -/
theorem tsupport_ofReal_comp_subset {θ : (ι → ℝ) → ℝ} (hθ : tsupport θ ⊆ openCube ι) :
    tsupport (fun x => (θ x : ℂ)) ⊆ openCube ι :=
  (tsupport_comp_subset Complex.ofReal_zero θ).trans hθ

/-- The periodised complexification is smooth. -/
theorem contDiff_periodize_ofReal {θ : (ι → ℝ) → ℝ} (hθ : tsupport θ ⊆ openCube ι)
    (hd : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (periodize fun x => (θ x : ℂ)) :=
  contDiff_periodize (tsupport_ofReal_comp_subset hθ) (Complex.ofRealCLM.contDiff.comp hd)

/-- The kernel of a cut-off has finite weighted sums. -/
theorem kerNorm_cutKer_ne_top [DecidableEq ι] {θ : (ι → ℝ) → ℝ} (hθ : tsupport θ ⊆ openCube ι)
    (hd : ContDiff ℝ ∞ θ) (r : ℕ) : kerNorm r (cutKer θ) ≠ ⊤ :=
  kerNorm_coeff_ne_top r (isPeriodic_periodize _) (contDiff_periodize_ofReal hθ hd)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The coefficients over the cube of a product with a cut-off. -/
theorem coeff_cut_smul {θ : (ι → ℝ) → ℝ} (hθ : tsupport θ ⊆ openCube ι) (hd : ContDiff ℝ ∞ θ)
    {f : (ι → ℝ) → V} (hf : IntegrableOn f (unitCube ι)) :
    coeff (fun x => (θ x : ℂ) • f x) = conv (scalarKer V (cutKer θ)) (coeff f) := by
  rw [cutKer, ← coeff_smul_eq_conv (isPeriodic_periodize _) (contDiff_periodize_ofReal hθ hd) hf]
  refine coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun x hx => ?_)
  show (θ x : ℂ) • f x = periodize (fun x => (θ x : ℂ)) x • f x
  rw [periodize_of_mem_Icc (tsupport_ofReal_comp_subset hθ) (unitCube_subset_Icc hx)]

variable [DecidableEq ι]

/-- If `θ = 1` near the support of `χ`, then `χ` does not see what `θ` removes. -/
theorem localises_cutKer {χ θ : (ι → ℝ) → ℝ} (hχ : tsupport χ ⊆ openCube ι)
    (hχd : ContDiff ℝ ∞ χ) (hθ : tsupport θ ⊆ openCube ι) (hθd : ContDiff ℝ ∞ θ)
    (h : ∀ x ∈ tsupport χ, θ =ᶠ[𝓝 x] fun _ => 1) : Localises V (cutKer χ) (cutKer θ) := by
  refine localises_coeff (isPeriodic_periodize _) (contDiff_periodize_ofReal hχ hχd)
    (isPeriodic_periodize _) (contDiff_periodize_ofReal hθ hθd) fun x hx => ?_
  have hint : ∀ i, Int.fract (x i) ≠ 0 := fun i hi =>
    notMem_tsupport_iff_eventuallyEq.2
      (periodize_eventuallyEq_zero (tsupport_ofReal_comp_subset hχ) hi) hx
  set a : ι → ℝ := fun i => (⌊x i⌋ : ℝ)
  have ht : Tendsto (fun y : ι → ℝ => y - a) (𝓝 x) (𝓝 (x - a)) :=
    (continuous_sub_right a).continuousAt
  have hmem : x - a ∈ tsupport χ := by
    by_contra hn
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [periodize_eventuallyEq_translate _ hint,
      ht.eventually (notMem_tsupport_iff_eventuallyEq.1 hn)] with y hy hy'
    rw [hy, hy', Pi.zero_apply, Complex.ofReal_zero, Pi.zero_apply]
  filter_upwards [periodize_eventuallyEq_translate (fun x => (θ x : ℂ)) hint,
    ht.eventually (h _ hmem)] with y hy hy'
  rw [hy, hy', Complex.ofReal_one]

end EllipticTorus
