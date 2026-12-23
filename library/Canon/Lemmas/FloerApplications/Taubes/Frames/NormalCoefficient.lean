/-
The term of order zero of the normal operator near the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The normal operator near the cylinder over an orbit

In coordinates near a closed orbit let `W q c` be the multiple by the complex number `c` of a
section of the normal planes of the cylinder over the orbit.  For a holomorphic curve with the
differential `A` the linearised equation along the section `W c` is a vector tangent to the curve
plus a multiple of `W`.  This multiple is the term of order zero of the normal operator.  It depends
continuously on the curve, and for the cylinder it is the normal term of the orbit.

## Main definitions

* `FarFloer.Taubes.zeroOrderTerm K W q A`: the linearised equation along `W`.
* `FarFloer.Taubes.normalCoefficient K W q A`: its normal part.

## Main results

* `FarFloer.Taubes.tendsto_normalCoefficient`: **the limit** where the curve tends to the cylinder.
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

/-- Continuous functions near a compact set. -/
private theorem tendsto_sub_of_continuousAt {X Y ι : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {l : Filter ι} {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ContinuousAt f x) {x y : ι → X} (hx : ∀ᶠ i in l, x i ∈ s)
    (hxy : Tendsto (fun i => y i - x i) l (𝓝 0)) :
    Tendsto (fun i => f (y i) - f (x i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1
    (hs.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  filter_upwards [hx, Metric.tendsto_nhds.1 hxy δ hδ] with i h1 h2
  rw [dist_zero_right, ← dist_eq_norm, dist_comm] at h2 ⊢
  exact h h2 h1

/-- The map `S + i t ↦ (S, t, 0)`. -/
def cylinderMap : ℂ →L[ℝ] ℝ × ℝ × ℂ := reCLM.prod (imCLM.prod 0)

variable (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (W : ℝ × ℂ → ℂ →L[ℝ] ℝ × ℝ × ℂ)

/-- The linearised equation on `∂/∂S` along the section `W c` of a curve with the differential
`A`, as a linear map of `c`. -/
def zeroOrderTerm (q : ℝ × ℂ) (A : ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  fderiv ℝ W q (A 1).2 + (K q).comp (fderiv ℝ W q (A I).2) +
    ((fderiv ℝ K q).flip (A I)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (W q))

/-- The multiple of `W` in the linearised equation along `W`, up to vectors tangent to the curve. -/
def normalCoefficient (q : ℝ × ℂ) (A : ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((A.coprod (W q)).inverse.comp (zeroOrderTerm K W q A))

variable {K W}

theorem zeroOrderTerm_eq {q : ℝ × ℂ} {A : ℂ →L[ℝ] ℝ × ℝ × ℂ} (h : (A.coprod (W q)).IsInvertible)
    (c : ℂ) : ∃ r : ℂ, zeroOrderTerm K W q A c = A r + W q (normalCoefficient K W q A c) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(e.symm (zeroOrderTerm K W q A c)).1, ?_⟩
  have h1 : A.coprod (W q) (e.symm (zeroOrderTerm K W q A c)) = zeroOrderTerm K W q A c := by
    rw [← he]
    exact e.apply_symm_apply _
  rw [normalCoefficient, ← he, ContinuousLinearMap.inverse_equiv]
  exact h1.symm

/-- The sum of the tangent planes of the cylinder and the normal planes. -/
private def cylinderEquiv : (ℂ × ℂ) ≃L[ℝ] ℝ × ℝ × ℂ :=
  (equivRealProdCLM.prodCongr (.refl ℝ ℂ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℂ)

variable (hW0 : ∀ t c, W (t, 0) c = (0, 0, c))
include hW0

private theorem coprod_eq (t : ℝ) : cylinderMap.coprod (W (t, 0)) = cylinderEquiv := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.coprod_apply, hW0]
  simp [cylinderMap, cylinderEquiv]

variable (hK : ContDiff ℝ ∞ K) (hW : ∀ t : ℝ, ContDiffAt ℝ ∞ W (t, 0))
include hW

omit hW0 in
private theorem continuousAt_coprod (t : ℝ) :
    ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => x.2.coprod (W x.1))
      ((t, 0), cylinderMap) := by
  refine ((continuousAt_snd.clm_comp (continuousAt_const (y := .fst ℝ ℂ ℂ))).add
    ((hW t).continuousAt.fst'.clm_comp (continuousAt_const (y := .snd ℝ ℂ ℂ)))).congr
      (.of_forall fun x => ?_)
  exact (ContinuousLinearMap.ext fun y => by simp)

include hK

private theorem continuousAt_normalCoefficient (t : ℝ) :
    ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => normalCoefficient K W x.1 x.2)
      ((t, 0), cylinderMap) := by
  have h1 : ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => W x.1) ((t, 0), cylinderMap) :=
    (hW t).continuousAt.fst'
  have h2 : ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => fderiv ℝ W x.1)
      ((t, 0), cylinderMap) :=
    ((hW t).fderiv_right (m := ∞) (by simp)).continuousAt.fst'
  have h3 : Continuous (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => fderiv ℝ K x.1) :=
    (hK.continuous_fderiv (by simp)).comp continuous_fst
  have h5 (c : ℂ) : ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => x.2 c)
      ((t, 0), cylinderMap) := continuousAt_snd.clm_apply continuousAt_const
  have h6 : ContinuousAt (fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => zeroOrderTerm K W x.1 x.2)
      ((t, 0), cylinderMap) := by
    refine ((h2.clm_apply (h5 1).snd).add ((hK.continuous.continuousAt.fst').clm_comp
      (h2.clm_apply (h5 I).snd))).add (ContinuousAt.clm_comp ?_ (continuousAt_const.clm_comp h1))
    exact ((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × ℂ) (ℝ × ℝ × ℂ)
      (ℝ × ℝ × ℂ)).continuous.comp h3).continuousAt.clm_apply (h5 I)
  refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_ h6)
  have h7 : ContinuousAt ContinuousLinearMap.inverse (cylinderMap.coprod (W (t, 0))) := by
    rw [coprod_eq hW0]
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) cylinderEquiv).continuousAt
  exact ContinuousAt.comp (f := fun x : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ) => x.2.coprod (W x.1))
    (x := ((t, 0), cylinderMap)) h7 (continuousAt_coprod hW t)

omit hK in
private theorem normalCoefficient_cylinderMap (t : ℝ) :
    normalCoefficient K W (t, 0) cylinderMap = normalTerm K t := by
  have h1 : fderiv ℝ W (t, 0) (1, 0) = 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (r, (0 : ℂ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    have h2 := ((hW t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : W ∘ (fun r : ℝ => (r, (0 : ℂ))) = fun _ => W (t, 0) := funext fun r =>
      ContinuousLinearMap.ext fun c => (hW0 r c).trans (hW0 t c).symm
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const t _)
  refine ContinuousLinearMap.ext fun c => ?_
  have h2 : cylinderMap 1 = (1, 0) := by simp [cylinderMap]
  have h3 : cylinderMap I = (0, 1, 0) := by simp [cylinderMap]
  rw [normalCoefficient, coprod_eq hW0, ContinuousLinearMap.inverse_equiv, zeroOrderTerm, h2, h3]
  simp [h1, hW0, cylinderEquiv, normalTerm]
  rfl

/-- **The limit** of the term of order zero where the curve tends to the cylinder over the orbit. -/
theorem tendsto_normalCoefficient {ι : Type*} {l : Filter ι} {a b : ℝ} {t : ι → ℝ} {q : ι → ℝ × ℂ}
    {A : ι → ℂ →L[ℝ] ℝ × ℝ × ℂ} (ht : ∀ᶠ i in l, t i ∈ Icc a b)
    (hq : Tendsto (fun i => q i - (t i, 0)) l (𝓝 0)) (hA : Tendsto A l (𝓝 cylinderMap)) :
    Tendsto (fun i => normalCoefficient K W (q i) (A i) - normalTerm K (t i)) l (𝓝 0) ∧
      ∀ᶠ i in l, ((A i).coprod (W (q i))).IsInvertible := by
  have hs : IsCompact ((fun t : ℝ => (((t, 0), cylinderMap) :
      (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ))) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  have hx : ∀ᶠ i in l, (((t i, 0), cylinderMap) : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ)) ∈
      (fun t : ℝ => (((t, 0), cylinderMap) : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ))) '' Icc a b :=
    ht.mono fun i hi => mem_image_of_mem _ hi
  have hxy : Tendsto (fun i => ((q i, A i) : (ℝ × ℂ) × (ℂ →L[ℝ] ℝ × ℝ × ℂ)) -
      ((t i, 0), cylinderMap)) l (𝓝 0) := by
    have h1 := hA.sub_const cylinderMap
    rw [sub_self] at h1
    exact hq.prodMk_nhds h1
  constructor
  · refine (tendsto_sub_of_continuousAt hs (f := fun x => normalCoefficient K W x.1 x.2) ?_ hx
      hxy).congr fun i => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact continuousAt_normalCoefficient hW0 hK hW t
    · rw [normalCoefficient_cylinderMap hW0 hW]
  · have h1 := tendsto_sub_of_continuousAt hs (f := fun x => x.2.coprod (W x.1)) (by
      rintro _ ⟨t, -, rfl⟩
      exact continuousAt_coprod hW t) hx hxy
    simp only [coprod_eq hW0] at h1
    have h2 := h1.add_const (cylinderEquiv : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ)
    simp only [sub_add_cancel, zero_add] at h2
    exact h2.eventually (ContinuousLinearEquiv.nhds cylinderEquiv)

end FarFloer.Taubes
