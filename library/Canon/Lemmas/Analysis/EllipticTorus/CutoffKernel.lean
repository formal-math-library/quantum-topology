/-
Cut-off functions on the torus as scalar kernels.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Embedding
import Canon.Lemmas.Analysis.EllipticTorus.Linear
import Canon.Lemmas.Analysis.EllipticTorus.Periodization

/-!
# Cut-off functions and their kernels

Multiplication by a smooth periodic scalar function is convolution with the scalar kernel of its
coefficients.  If `θ = 1` near the support of `χ`, then the cut-off `χ` does not see what `θ`
removes, also after differentiation.  Periodisation commutes with iterated partial derivatives,
so a function supported in the open cube enters this dictionary with all its derivatives.

## Main results

* `EllipticTorus.coeff_smul_eq_conv`: the coefficients of `χ • f`.
* `EllipticTorus.localises_coeff`: locality for nested cut-offs.
* `EllipticTorus.coeff_multiPartial_of_tsupport`: derivatives of compactly supported functions.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V]

/-- The coefficients of a scalar multiple are the convolution with the scalar kernel. -/
theorem coeff_smul_eq_conv {χ : (ι → ℝ) → ℂ} (hχ : IsPeriodic χ) (hχd : ContDiff ℝ ∞ χ)
    {f : (ι → ℝ) → V} (hf : IntegrableOn f (unitCube ι)) :
    coeff (fun x => χ x • f x) = conv (scalarKer V (coeff χ)) (coeff f) := by
  have hb : IsPeriodic fun x => χ x • ContinuousLinearMap.id ℂ V := hχ.comp fun c => c • _
  have hker : coeff (fun x => χ x • ContinuousLinearMap.id ℂ V) = scalarKer V (coeff χ) :=
    funext fun n => coeff_clm_comp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ V))
      (integrableOn_unitCube hχd.continuous) n
  rw [← hker, ← coeff_clm_apply hb (hχd.smul contDiff_const) hf]
  rfl

variable [DecidableEq ι]

omit [CompleteSpace V] in
/-- Iterated partial derivatives of a periodic function are periodic. -/
theorem IsPeriodic.partialList {f : (ι → ℝ) → V} (hf : IsPeriodic f) :
    ∀ l : List ι, IsPeriodic (partialList l f)
  | [] => hf
  | _ :: l => (hf.partialList l).fderiv_apply _

/-- If `θ = 1` near the support of `χ`, then `χ` does not see what `θ` removes. -/
theorem localises_coeff {χ θ : (ι → ℝ) → ℂ} (hχ : IsPeriodic χ) (hχd : ContDiff ℝ ∞ χ)
    (hθ : IsPeriodic θ) (hθd : ContDiff ℝ ∞ θ)
    (h : ∀ x ∈ tsupport χ, θ =ᶠ[𝓝 x] fun _ => 1) :
    Localises V (coeff χ) (coeff θ) := by
  intro α p v
  set f : (ι → ℝ) → V := fun x => character p x • v with hf
  have hfp : IsPeriodic f := (isPeriodic_character p).comp fun c => c • v
  have hfd : ContDiff ℝ ∞ f := (contDiff_character p).smul contDiff_const
  have hgd : ContDiff ℝ ∞ fun x => θ x • f x := hθd.smul hfd
  have hcf : coeff f = Pi.single p v := funext fun n => by
    rw [hf, coeff_character, Pi.single_apply]
  have hmp : ∀ g : (ι → ℝ) → V, ContDiff ℝ ∞ g →
      IntegrableOn (multiPartial α g) (unitCube ι) := fun g hg => integrableOn_unitCube
    (continuousOn_univ.1 (contDiffOn_multiPartial isOpen_univ hg.contDiffOn α).continuousOn)
  rw [← hcf, ← coeff_smul_eq_conv hθ hθd (integrableOn_unitCube hfd.continuous),
    ← coeff_multiPartial (hθ.comp₂ hfp fun c w => c • w) hgd,
    ← coeff_smul_eq_conv hχ hχd (hmp _ hgd), ← coeff_multiPartial hfp hfd,
    ← coeff_smul_eq_conv hχ hχd (hmp _ hfd)]
  refine congrArg coeff (funext fun x => ?_)
  by_cases hx : x ∈ tsupport χ
  · have he : (fun y => θ y • f y) =ᶠ[𝓝 x] f := (h x hx).mono fun y hy => by
      show θ y • f y = f y
      rw [hy, one_smul]
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 he
    exact congrArg (χ x • ·) (partialList_congr hUo hU _ hxU)
  · show χ x • _ = χ x • _
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]

omit [CompleteSpace V] in
/-- Iterated partial derivatives commute with periodisation and keep the support in the cube. -/
theorem partialList_periodize {f : (ι → ℝ) → V} (hf : tsupport f ⊆ openCube ι) :
    ∀ l : List ι, partialList l (periodize f) = periodize (partialList l f) ∧
      tsupport (partialList l f) ⊆ openCube ι
  | [] => ⟨rfl, hf⟩
  | i :: l => by
    obtain ⟨h1, h2⟩ := partialList_periodize hf l
    refine ⟨?_, tsupport_fderiv_apply_subset_openCube h2 _⟩
    show partialAlong i (partialList l (periodize f)) = periodize (partialAlong i (partialList l f))
    rw [h1]
    exact fderiv_periodize h2 _

omit [CompleteSpace V] in
/-- The derivative with a multi-index commutes with periodisation. -/
theorem multiPartial_periodize (α : ι → ℕ) {f : (ι → ℝ) → V} (hf : tsupport f ⊆ openCube ι) :
    multiPartial α (periodize f) = periodize (multiPartial α f) :=
  (partialList_periodize hf _).1

/-- The coefficients over the cube of a derivative of a smooth function supported in the open
cube. -/
theorem coeff_multiPartial_of_tsupport (α : ι → ℕ) {f : (ι → ℝ) → V}
    (hf : tsupport f ⊆ openCube ι) (hd : ContDiff ℝ ∞ f) :
    coeff (multiPartial α f) = deriv α (coeff f) := by
  rw [← coeff_periodize hf, ← coeff_periodize (f := multiPartial α f)
    (partialList_periodize hf _).2, ← multiPartial_periodize α hf,
    coeff_multiPartial (isPeriodic_periodize f) (contDiff_periodize hf hd)]

end EllipticTorus
