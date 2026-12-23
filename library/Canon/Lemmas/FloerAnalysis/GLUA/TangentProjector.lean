/-
The tangent spaces along a map of the strip as ranges of idempotents.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The tangent projector of a family of charts

Finitely many smooth charts `c i` and weights `w i` adapted to a map `g` of the strip embed the
tangent space at `g p` into `ι → E`, by `v ↦ (w i p • d(c i) v)`.  The image is the range of an
idempotent that is smooth in `p`, and that preserves the vectors whose components lie in given
subspaces when the charts flatten a set through `g p` to these subspaces.

## Main results

* `FloerAnalysis.GLUA.contDiffOn_tangentProjector`, `tangentProjector_idem`,
  `tangentProjector_embed`, `mapsTo_tangentProjector`.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis.GLUA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {ι : Type*}

/-- Charts that are smooth with smooth inverses. -/
def AreSmoothCharts (c : ι → OpenPartialHomeomorph X E) : Prop :=
  ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c i) (c i).source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c i).symm (c i).target

variable {c : ι → OpenPartialHomeomorph X E}

/-- The derivative of the change of coordinates from the chart `j` to the chart `i`. -/
def coordChange (c : ι → OpenPartialHomeomorph X E) (i j : ι) (a : E) : E →L[ℝ] E :=
  fderiv ℝ (c i ∘ (c j).symm) a

/-- The derivative of an `E`-valued function on the manifold, as an endomorphism of the model
space. -/
def coordDeriv (f : X → E) (z : X) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z

theorem contDiffOn_change (hc : AreSmoothCharts c) (i j : ι) :
    ContDiffOn ℝ ∞ (c i ∘ (c j).symm) ((c j).target ∩ (c j).symm ⁻¹' (c i).source) :=
  (((hc i).1.comp ((hc j).2.mono inter_subset_left)) fun _ ha => ha.2).contDiffOn

theorem contDiffOn_coordChange (hc : AreSmoothCharts c) (i j : ι) :
    ContDiffOn ℝ ∞ (coordChange c i j) ((c j).target ∩ (c j).symm ⁻¹' (c i).source) :=
  (contDiffOn_change hc i j).fderiv_of_isOpen
    ((c j).isOpen_inter_preimage_symm (c i).open_source) (by simp)

theorem differentiableAt_change (hc : AreSmoothCharts c) {i j : ι} {z : X}
    (hi : z ∈ (c i).source) (hj : z ∈ (c j).source) :
    DifferentiableAt ℝ (c i ∘ (c j).symm) (c j z) :=
  ((contDiffOn_change hc i j).contDiffAt
    (((c j).isOpen_inter_preimage_symm (c i).open_source).mem_nhds
      ⟨(c j).map_source hj, by simpa [(c j).left_inv hj] using hi⟩)).differentiableAt (by simp)

theorem coordChange_mfderiv [IsManifold 𝓘(ℝ, E) ∞ X] (hc : AreSmoothCharts c) {i j : ι} {z : X}
    (hi : z ∈ (c i).source) (hj : z ∈ (c j).source) (v : E) :
    coordChange c i j (c j z) (coordDeriv (c j) z v) = coordDeriv (c i) z v := by
  rw [coordDeriv, coordDeriv]
  have he : ((c i ∘ (c j).symm) ∘ c j) =ᶠ[𝓝 z] c i := by
    filter_upwards [(c j).open_source.mem_nhds hj] with y hy
    simp [(c j).left_inv hy]
  have hdj : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) z :=
    ((hc j).1.contMDiffAt ((c j).open_source.mem_nhds hj)).mdifferentiableAt (by simp)
  have hd := differentiableAt_change hc hi hj
  rw [← he.mfderiv_eq, mfderiv_comp z hd.mdifferentiableAt hdj, mfderiv_eq_fderiv]
  rfl

theorem coordChange_comp (hc : AreSmoothCharts c) {i j l : ι} {z : X} (hi : z ∈ (c i).source)
    (hj : z ∈ (c j).source) (hl : z ∈ (c l).source) :
    (coordChange c i j (c j z)).comp (coordChange c j l (c l z)) = coordChange c i l (c l z) := by
  have he : (c i ∘ (c j).symm) ∘ (c j ∘ (c l).symm) =ᶠ[𝓝 (c l z)] (c i ∘ (c l).symm) := by
    filter_upwards [((c l).isOpen_inter_preimage_symm (c j).open_source).mem_nhds
      ⟨(c l).map_source hl, by simpa [(c l).left_inv hl] using hj⟩] with a ha
    exact congrArg (c i) ((c j).left_inv ha.2)
  have hv : (c j ∘ (c l).symm) (c l z) = c j z := by simp [(c l).left_inv hl]
  have hd : DifferentiableAt ℝ (c i ∘ (c j).symm) ((c j ∘ (c l).symm) (c l z)) := by
    rw [hv]; exact differentiableAt_change hc hi hj
  rw [coordChange, coordChange, coordChange, ← he.fderiv_eq,
    fderiv_comp _ hd (differentiableAt_change hc hj hl), hv]

/-- The derivative of a chart is injective at the points of its source. -/
theorem injective_mfderiv_chart [IsManifold 𝓘(ℝ, E) ∞ X] (hc : AreSmoothCharts c) {i : ι} {z : X}
    (hi : z ∈ (c i).source) : Function.Injective (coordDeriv (c i) z) := by
  have he : (c i).symm ∘ c i =ᶠ[𝓝 z] id := by
    filter_upwards [(c i).open_source.mem_nhds hi] with y hy
    exact (c i).left_inv hy
  have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) z :=
    ((hc i).1.contMDiffAt ((c i).open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c i).symm (c i z) :=
    ((hc i).2.contMDiffAt
      ((c i).open_target.mem_nhds ((c i).map_source hi))).mdifferentiableAt (by simp)
  have h := mfderiv_comp z h₂ h₁
  rw [he.mfderiv_eq, mfderiv_id] at h
  intro v w hvw
  have hid : ∀ x : TangentSpace 𝓘(ℝ, E) z,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i).symm (c i z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) z x) : E) = (x : E) :=
    fun x => (congrArg (fun L => (L x : E)) h).symm
  exact (hid v).symm.trans ((congrArg (fun x =>
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i).symm (c i z) x : E)) hvw).trans (hid w))

/-- Two charts that flatten a set `T` near one of its points to subspaces carry one subspace to
the other by the derivative of their change of coordinates. -/
theorem coordChange_mem [FiniteDimensional ℝ E] (hc : AreSmoothCharts c) {i j : ι} {z : X}
    {T : Set X} {Si Sj : Submodule ℝ E} (hi : z ∈ (c i).source) (hj : z ∈ (c j).source)
    (hz : z ∈ T) (hTi : ∀ y ∈ (c i).source, y ∈ T → c i y ∈ Si)
    (hTj : ∀ y ∈ (c j).source, c j y ∈ Sj → y ∈ T) (hzj : c j z ∈ Sj) {v : E} (hv : v ∈ Sj) :
    coordChange c i j (c j z) v ∈ Si := by
  set f : ℝ → E := fun r => (c i ∘ (c j).symm) (c j z + r • v) with hf
  have hline : HasDerivAt (fun r : ℝ => c j z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (c j z)
  have hd : HasDerivAt f (coordChange c i j (c j z) v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := c i ∘ (c j).symm) (0 : ℝ) ?_ hline
    simpa [coordChange] using (differentiableAt_change hc hi hj).hasFDerivAt
  refine ((Si.closed_of_finiteDimensional : IsClosed (Si : Set E))).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.1 hd) ?_
  have hev : ∀ᶠ r : ℝ in 𝓝 0, c j z + r • v ∈ (c j).target ∩ (c j).symm ⁻¹' (c i).source := by
    refine hline.continuousAt.preimage_mem_nhds
      (((c j).isOpen_inter_preimage_symm (c i).open_source).mem_nhds ?_)
    simpa [(c j).left_inv hj] using ⟨(c j).map_source hj, hi⟩
  have hmem : ∀ r : ℝ, c j z + r • v ∈ (c j).target ∩ (c j).symm ⁻¹' (c i).source →
      f r ∈ Si := fun r hr => hTi _ hr.2 <| hTj _ ((c j).map_target hr.1) <| by
    rw [(c j).right_inv hr.1]; exact Sj.add_mem hzj (Sj.smul_mem r hv)
  have h0 : f 0 ∈ Si := by
    simpa [hf, (c j).left_inv hj] using hTi z hi hz
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev] with r hr
  rw [slope_def_module]
  exact Si.smul_mem _ (Si.sub_mem (hmem r hr) h0)

variable [Fintype ι]

/-- The weights of the left inverse of the embedding. -/
def dualWeight (w : ι → ℝ × ℝ → ℝ) (j : ι) (p : ℝ × ℝ) : ℝ :=
  w j p / ∑ l, w l p ^ 2

/-- The idempotent of `ι → E` onto the image of the tangent space at `g p`. -/
def tangentProjector (c : ι → OpenPartialHomeomorph X E) (w : ι → ℝ × ℝ → ℝ) (g : ℝ × ℝ → X)
    (p : ℝ × ℝ) : (ι → E) →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi fun i => ∑ j, (w i p * dualWeight w j p) •
    (coordChange c i j (c j (g p))).comp (ContinuousLinearMap.proj j)

omit [ChartedSpace E X] in
theorem tangentProjector_apply (w : ι → ℝ × ℝ → ℝ) (g : ℝ × ℝ → X) (p : ℝ × ℝ) (ξ : ι → E)
    (i : ι) : tangentProjector c w g p ξ i =
      ∑ j, (w i p * dualWeight w j p) • coordChange c i j (c j (g p)) (ξ j) := by
  simp [tangentProjector]

variable {w : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → X}

/-- Where the weights sum to one the dual weights are dual to them. -/
theorem sum_weight_mul_dual {p : ℝ × ℝ} (h : ∑ i, w i p = 1) :
    0 < ∑ l, w l p ^ 2 ∧ ∑ j, w j p * dualWeight w j p = 1 := by
  have hpos : 0 < ∑ l, w l p ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => sq_nonneg _) fun h0 => ?_
    have : ∀ l, w l p = 0 := fun l => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h0.symm l
        (Finset.mem_univ l)
    simp [this] at h
  refine ⟨hpos, ?_⟩
  simp only [dualWeight, mul_div, ← sq, ← Finset.sum_div]
  exact div_self hpos.ne'

omit [NormedSpace ℝ E] [ChartedSpace E X] [Fintype ι] in
theorem mem_source_of_weight_ne_zero {C : ι → Set (ℝ × ℝ)} (hC : ∀ i, tsupport (w i) ⊆ C i)
    (hg : ∀ i, ∀ p ∈ C i ∩ strip, g p ∈ (c i).source) {i : ι} {p : ℝ × ℝ} (hp : p ∈ strip)
    (h : w i p ≠ 0) : g p ∈ (c i).source :=
  hg i p ⟨hC i (subset_tsupport _ h), hp⟩

section

variable [IsManifold 𝓘(ℝ, E) ∞ X] {C : ι → Set (ℝ × ℝ)} (hc : AreSmoothCharts c)
  (hC : ∀ i, tsupport (w i) ⊆ C i) (hg : ∀ i, ∀ p ∈ C i ∩ strip, g p ∈ (c i).source)
  (hsum : ∀ p ∈ strip, ∑ i, w i p = 1)

include hc hC hg hsum

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem tangentProjector_idem {p : ℝ × ℝ} (hp : p ∈ strip) (ξ : ι → E) :
    tangentProjector c w g p (tangentProjector c w g p ξ) = tangentProjector c w g p ξ := by
  have hm : ∀ {k}, w k p ≠ 0 → g p ∈ (c k).source := fun h =>
    mem_source_of_weight_ne_zero hC hg hp h
  have hd : ∀ {k}, dualWeight w k p ≠ 0 → g p ∈ (c k).source := fun h =>
    hm fun h0 => h (by simp [dualWeight, h0])
  funext i
  simp only [tangentProjector_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hil : w i p * dualWeight w l p = 0
  · rw [hil, zero_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show w i p * dualWeight w j p * (w j p * dualWeight w l p) =
      (w i p * dualWeight w l p) * (w j p * dualWeight w j p) by ring, hil, zero_mul, zero_smul]
  obtain ⟨hi, hl⟩ := mul_ne_zero_iff.1 hil
  have key : ∀ j, (w i p * dualWeight w j p * (w j p * dualWeight w l p)) •
      coordChange c i j (c j (g p)) (coordChange c j l (c l (g p)) (ξ l)) =
      (w j p * dualWeight w j p) •
        ((w i p * dualWeight w l p) • coordChange c i l (c l (g p)) (ξ l)) := fun j => by
    rw [smul_smul, show w i p * dualWeight w j p * (w j p * dualWeight w l p) =
      w j p * dualWeight w j p * (w i p * dualWeight w l p) by ring]
    rcases eq_or_ne (w j p) 0 with hj | hj
    · simp [hj]
    rw [← coordChange_comp hc (hm hi) (hm hj) (hd hl)]
    rfl
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.sum_smul,
    (sum_weight_mul_dual (hsum p hp)).2, one_smul]

/-- The weighted derivatives of the charts of a tangent vector are fixed, and determine it. -/
theorem tangentProjector_embed {p : ℝ × ℝ} (hp : p ∈ strip) (v : E) :
    (tangentProjector c w g p (fun i => w i p • coordDeriv (c i) (g p) v) =
      fun i => w i p • coordDeriv (c i) (g p) v) ∧
    ((fun i => w i p • coordDeriv (c i) (g p) v) = 0 → v = 0) := by
  have hm : ∀ {k}, w k p ≠ 0 → g p ∈ (c k).source := fun h =>
    mem_source_of_weight_ne_zero hC hg hp h
  refine ⟨funext fun i => ?_, fun h => ?_⟩
  · simp only [tangentProjector_apply, map_smul, smul_smul]
    rcases eq_or_ne (w i p) 0 with hi | hi
    · simp [hi]
    have key : ∀ j, (w i p * dualWeight w j p * w j p) •
        coordChange c i j (c j (g p)) (coordDeriv (c j) (g p) v) =
        (w j p * dualWeight w j p) •
          (w i p • coordDeriv (c i) (g p) v) := fun j => by
      rw [smul_smul, show w i p * dualWeight w j p * w j p = w j p * dualWeight w j p * w i p by
        ring]
      rcases eq_or_ne (w j p) 0 with hj | hj
      · simp [hj]
      rw [coordChange_mfderiv hc (hm hi) (hm hj)]
    rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.sum_smul,
      (sum_weight_mul_dual (hsum p hp)).2, one_smul]
  · obtain ⟨i, hi⟩ : ∃ i, w i p ≠ 0 := by
      by_contra! h0
      simpa [h0] using hsum p hp
    refine injective_mfderiv_chart hc (hm hi) ?_
    rw [map_zero]
    exact (smul_eq_zero.1 (congrFun h i)).resolve_left hi

omit [IsManifold 𝓘(ℝ, E) ∞ X] hsum in
/-- Vectors with components in the subspaces to which the charts flatten `T` are preserved. -/
theorem mapsTo_tangentProjector [FiniteDimensional ℝ E] {p : ℝ × ℝ} (hp : p ∈ strip) {T : Set X}
    {S : ι → Submodule ℝ E} (hgT : g p ∈ T)
    (hflat : ∀ i, w i p ≠ 0 → ∀ y ∈ (c i).source, y ∈ T ↔ c i y ∈ S i) :
    MapsTo (tangentProjector c w g p) {ξ | ∀ i, w i p ≠ 0 → ξ i ∈ S i}
      {ξ | ∀ i, w i p ≠ 0 → ξ i ∈ S i} := by
  intro ξ hξ i hi
  rw [tangentProjector_apply]
  refine (S i).sum_mem fun j _ => ?_
  rcases eq_or_ne (w j p) 0 with hj | hj
  · simp [dualWeight, hj]
  have hmi := mem_source_of_weight_ne_zero hC hg hp hi
  have hmj := mem_source_of_weight_ne_zero hC hg hp hj
  exact (S i).smul_mem _ (coordChange_mem hc hmi hmj hgT (fun y hy => (hflat i hi y hy).1)
    (fun y hy => (hflat j hj y hy).2) ((hflat j hj _ hmj).1 hgT) (hξ j hj))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The idempotent is smooth on a part of the strip on which the map is. -/
theorem contDiffOn_tangentProjector_of_subset [FiniteDimensional ℝ E] (hCc : ∀ i, IsClosed (C i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) {S : Set (ℝ × ℝ)} (hS : S ⊆ strip)
    (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ g S) :
    ContDiffOn ℝ ∞ (tangentProjector c w g) S := by
  refine contDiffOn_clm_apply.2 fun ξ => contDiffOn_pi.2 fun i => ?_
  simp only [tangentProjector_apply]
  refine ContDiffOn.sum fun j _ => ?_
  have hdual : ContDiffOn ℝ ∞ (dualWeight w j) S :=
    (hw j).contDiffOn.div (ContDiff.sum fun l _ => (hw l).pow 2).contDiffOn
      fun p hp => (sum_weight_mul_dual (hsum p (hS hp))).1.ne'
  intro p hp
  by_cases hij : p ∈ C i ∧ p ∈ C j
  · have hgi := hg i p ⟨hij.1, hS hp⟩
    have hgj := hg j p ⟨hij.2, hS hp⟩
    have hcg : ContDiffWithinAt ℝ ∞ (fun q => c j (g q)) S p :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        (((hc j).1.contMDiffAt ((c j).open_source.mem_nhds hgj)).comp_contMDiffWithinAt p
          (hgs p hp))
    have htr : ContDiffWithinAt ℝ ∞ (fun q => coordChange c i j (c j (g q))) S p := by
      refine ((contDiffOn_coordChange hc i j).contDiffAt
        (((c j).isOpen_inter_preimage_symm (c i).open_source).mem_nhds ?_)).comp_contDiffWithinAt
        p hcg
      exact ⟨(c j).map_source hgj, by simpa [(c j).left_inv hgj] using hgi⟩
    exact ((hw i).contDiffWithinAt.mul (hdual p hp)).smul
      (htr.clm_apply contDiffWithinAt_const)
  · have hz : (fun q => (w i q * dualWeight w j q) • coordChange c i j (c j (g q)) (ξ j))
        =ᶠ[𝓝[S] p] fun _ => 0 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      rcases not_and_or.1 hij with h | h
      · filter_upwards [(hCc i).isOpen_compl.mem_nhds h] with q hq
        simp [image_eq_zero_of_notMem_tsupport fun hm => hq (hC i hm)]
      · filter_upwards [(hCc j).isOpen_compl.mem_nhds h] with q hq
        simp [dualWeight, image_eq_zero_of_notMem_tsupport fun hm => hq (hC j hm)]
    exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hz hp

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The idempotent is smooth on the strip. -/
theorem contDiffOn_tangentProjector [FiniteDimensional ℝ E] (hCc : ∀ i, IsClosed (C i))
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ g strip) :
    ContDiffOn ℝ ∞ (tangentProjector c w g) strip :=
  contDiffOn_tangentProjector_of_subset hc hC hg hsum hCc hw Subset.rfl hgs

end

end FloerAnalysis.GLUA
