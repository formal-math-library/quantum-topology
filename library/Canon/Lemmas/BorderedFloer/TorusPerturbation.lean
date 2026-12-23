/-
Perturbing the almost complex structures of a bordered diagram on the torus outside a closed set.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.HeegaardFloer.TorusCoefficients
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Perturbed structures on the torus

On the diagram of the solid torus, conjugation by shears with a smooth factor that vanishes on a
set keeps the structures split over this set.  As the parameter of the shears tends to zero the
conjugates tend to the structure in the `C^∞` topology, and at a point where the factor is one they
move the complex structure.  So near any structure split over a set there are others that differ
from the complex structure at a given point outside the closure of the set.

## Main results

* `BorderedFloer.TorusPerturbation.mem_closure_ne`: density of the structures that differ from
  the complex structure at a point.
-/

noncomputable section

open Set Filter HeegaardFloer HeegaardFloer.AngleTorus
open scoped Manifold ContDiff Topology

namespace BorderedFloer.TorusPerturbation

open AnalyticDiagramTest

/-- The nilpotent map `x + i y ↦ y`. -/
def nilMap : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight (1 : ℂ)

/-- The first order term of the conjugate. -/
def firstOrder (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ := nilMap.comp L - L.comp nilMap

/-- The second order term of the conjugate. -/
def secondOrder (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ := -(nilMap.comp (L.comp nilMap))

/-- The conjugate of `L` by the shear with parameter `a`. -/
def conj (a : ℝ) (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ := L + a • firstOrder L + a ^ 2 • secondOrder L

/-- The conjugate sends `u + a (Im u)` to `L u + a (Im (L u))`. -/
theorem conj_apply (a : ℝ) (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    conj a L (u + a • nilMap u) = L u + a • nilMap (L u) := by
  have hN : ∀ w, nilMap (nilMap w) = 0 := fun w => by simp [nilMap]
  simp only [conj, firstOrder, secondOrder, add_apply, smul_apply, sub_apply, neg_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, map_add, map_smul, hN, map_zero]
  module

/-- The shears are onto. -/
theorem exists_shear (a : ℝ) (v : ℂ) : ∃ u : ℂ, u + a • nilMap u = v :=
  ⟨v - a • nilMap v, by simp [nilMap]⟩

/-- The conjugate of a complex structure is one. -/
theorem conj_sq (a : ℝ) {L : ℂ →L[ℝ] ℂ} (h : ∀ u, L (L u) = -u) (v : ℂ) :
    conj a L (conj a L v) = -v := by
  obtain ⟨u, rfl⟩ := exists_shear a v
  rw [conj_apply, conj_apply, h, map_neg, smul_neg, neg_add]

/-- The shear with parameter zero is the identity. -/
theorem conj_zero (L : ℂ →L[ℝ] ℂ) : conj 0 L = L := by
  ext v
  simp only [conj, add_apply, smul_apply, zero_smul, zero_pow two_ne_zero, add_zero]

/-- The shears keep the orientation. -/
theorem conj_pos (a : ℝ) {L : ℂ →L[ℝ] ℂ} (h : ∀ u ≠ 0, 0 < ((starRingEnd ℂ) u * L u).im) {v : ℂ}
    (hv : v ≠ 0) : 0 < ((starRingEnd ℂ) v * conj a L v).im := by
  obtain ⟨u, rfl⟩ := exists_shear a v
  rw [conj_apply]
  have hu : u ≠ 0 := fun h0 => hv (by simp [h0])
  refine (h u hu).trans_eq ?_
  simp [nilMap, Complex.mul_im]
  ring

/-- The conjugates of a smooth structure by the shears with parameter `t φ`. -/
def perturb (φ : AngleTorus → ℝ) (t : ℝ) (J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) :
    EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus :=
  fun s q => (conj (t * φ q) (J s q) : ℂ →L[ℝ] ℂ)

variable {φ : AngleTorus → ℝ}

/-- A smooth factor is smooth in the charts. -/
theorem contDiffOn_factor (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (x₀ : AngleTorus) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => φ ((extChartAt 𝓘(ℝ, ℂ) x₀).symm p.2))
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :=
  (contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).comp
    contDiff_snd.contDiffOn fun _ hp => hp.2

/-- The coefficients of the conjugates are smooth in the parameter, the time and the
coordinates. -/
theorem contDiffOn_coefficients_perturb (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) (x₀ : AngleTorus) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℂ) => PathCoefficients.coefficients (perturb φ a.1 J) x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) := by
  have hc : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℂ) => PathCoefficients.coefficients J x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) :=
    ((FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 x₀).comp
      contDiff_snd.contDiffOn fun a ha => ha.2
  have hf : ContDiffOn ℝ ∞
      (fun a : ℝ × (ℝ × ℂ) => a.1 * φ ((extChartAt 𝓘(ℝ, ℂ) x₀).symm a.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) :=
    contDiff_fst.contDiffOn.mul
      ((contDiffOn_factor hφ x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2)
  have h := (hc.add (hf.smul ((contDiffOn_const (c := nilMap)).clm_comp hc |>.sub
    (hc.clm_comp (contDiffOn_const (c := nilMap)))))).add
    ((hf.pow 2).smul ((contDiffOn_const (c := nilMap)).clm_comp
      (hc.clm_comp (contDiffOn_const (c := nilMap)))).neg)
  refine h.congr fun a ha => ?_
  exact (coefficients_eq (perturb φ a.1 J) x₀ ha.2.2).trans
    (congrArg (conj (a.1 * φ ((extChartAt 𝓘(ℝ, ℂ) x₀).symm a.2.2)))
      (coefficients_eq J x₀ ha.2.2).symm)

/-- The conjugate of a smooth structure is one. -/
theorem isAlmostComplexPath_perturb (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) (t : ℝ) :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (perturb φ t J) := by
  obtain ⟨hsq, -⟩ := FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ
  refine FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.2
    ⟨fun s hs x v => conj_sq _ (hsq s hs x) v, fun x₀ => ?_⟩
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ((t, p) : ℝ × (ℝ × ℂ)))
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  exact ((contDiffOn_coefficients_perturb hφ hJ x₀).comp h2 fun p hp => ⟨trivial, hp⟩ :)

/-- The conjugate of a structure split over `V` is one, when the factor vanishes on `V`. -/
theorem perturb_mem (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) {V : Set solidTorus.Surface}
    (hV : ∀ a ∈ V, φ a = 0) {J : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface}
    (hJ : J ∈ solidTorus.structuresSplitOver V) (t : ℝ) :
    (perturb φ t J : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface) ∈
      solidTorus.structuresSplitOver V := by
  refine ⟨isAlmostComplexPath_perturb hφ hJ.1 t, fun s hs =>
    ⟨fun a v hv => conj_pos _ (fun u hu => (hJ.2 s hs).1 a u hu) hv, fun a ha v => ?_⟩⟩
  show conj (t * φ a) (J s a) v = Complex.I * v
  rw [hV a ha, mul_zero]
  exact (ContinuousLinearMap.ext_iff.1 (conj_zero (J s a : ℂ →L[ℝ] ℂ)) v).trans
    ((hJ.2 s hs).2 a ha v)

/-- The conjugates with small parameters tend to the structure. -/
theorem tendsto_perturb (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus} (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) :
    Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus)
      (fun n : ℕ => perturb φ (1 / ((n : ℝ) + 1)) J) atTop (𝓝 J) := by
  have h0 : (perturb φ 0 J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) = J := by
    funext s q
    exact (congrArg (conj · (J s q : ℂ →L[ℝ] ℂ)) (zero_mul (φ q))).trans (conj_zero _)
  have h : Continuous fun a : ℝ => (perturb φ a J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) :=
    continuousOn_univ.1 (FloerAnalysis.continuousOn_smoothFamily
      (J := fun a : ℝ => (perturb φ a J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus)) isOpen_univ
      (contDiffOn_coefficients_perturb hφ hJ))
  have ht := (h.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [h0] at ht

/-- Some smooth factor vanishes on `V` and is one at a given point outside its closure. -/
theorem exists_factor {V : Set AngleTorus} {a : AngleTorus} (ha : a ∉ closure V) :
    ∃ φ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ b ∈ V, φ b = 0) ∧ φ a = 1 := by
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    (isClosed_closure (s := V)) (isClosed_singleton (x := a)) (disjoint_singleton_right.2 ha)
  exact ⟨φ, φ.contMDiff, fun b hb => h0 (subset_closure hb), h1 rfl⟩

/-- The structures split over `V` that differ from the complex structure at a point outside the
closure of `V` are dense among those split over `V`. -/
theorem mem_closure_ne {V : Set solidTorus.Surface} {a : solidTorus.Surface} (ha : a ∉ closure V)
    (J : solidTorus.structuresSplitOver V) :
    J ∈ closure {K : solidTorus.structuresSplitOver V |
      ((K : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface) 0 a (1 : ℂ) : ℂ) ≠ Complex.I} := by
  by_cases hJ : ((J : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface) 0 a (1 : ℂ) : ℂ) = Complex.I
  swap
  · exact subset_closure hJ
  obtain ⟨φ, hφ, h0, h1⟩ := exists_factor ha
  have ht : Tendsto (fun n : ℕ => (⟨perturb φ (1 / ((n : ℝ) + 1)) J.1,
      perturb_mem hφ h0 J.2 _⟩ :
      solidTorus.structuresSplitOver V)) atTop (𝓝 J) :=
    tendsto_subtype_rng.2 (tendsto_perturb hφ J.2.1)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n h => ?_)
  change conj (1 / ((n : ℝ) + 1) * φ a) (J.1 0 a) (1 : ℂ) = Complex.I at h
  rw [h1, mul_one] at h
  have e := conj_apply (1 / ((n : ℝ) + 1)) (J.1 0 a : ℂ →L[ℝ] ℂ) 1
  simp only [nilMap, ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, Complex.one_im,
    zero_smul, smul_zero, add_zero] at e
  rw [h] at e
  erw [hJ] at e
  have hn : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [left_eq_add, Complex.I_im, one_smul, smul_eq_zero] at e
  exact e.elim hn one_ne_zero

end BorderedFloer.TorusPerturbation
