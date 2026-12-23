import Canon.CobordismLow.Framed.Surface
import Canon.Lemmas.CobordismLow.TangentSpan
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Calculus in charts of submanifolds

Being a submanifold and being a tangent frame are local. In a chart, the tangent span at a point
is the image of the differential of the parametrisation, a tangent frame spans it, and the
differential of a map within the submanifold is computed by the differential of the parametrised
map; so it depends smoothly on the point and the vector together.

## Main results

* `CobordismLow.IsSubmanifold.of_local`: being a submanifold is local.
* `CobordismLow.IsTangentFrame.span_eq`: a tangent frame spans the tangent span.
* `CobordismLow.IsSubmanifold.contDiffOn_fderivWithin_apply`: the differential of a map on a
  submanifold is smooth on tangent vectors.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {d : ℕ} {S T : Set V} {p : V} {f : V → W}

/-- The tangent cone of a set depends only on the set near the point. -/
theorem tangentConeAt_eq_of_eventually (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) :
    tangentConeAt ℝ S p = tangentConeAt ℝ T p :=
  tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 h))

/-- Being a tangent frame depends only on the set near the point. -/
theorem isTangentFrame_congr {v : Fin d → V} (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) :
    IsTangentFrame S p v ↔ IsTangentFrame T p v := by
  rw [IsTangentFrame, IsTangentFrame, tangentConeAt_eq_of_eventually h, h.self_of_nhds]

/-- The pairs of a point of `S` and a vector in its tangent span. -/
def tangentPairs (S : Set V) : Set (V × V) :=
  {x | x.1 ∈ S ∧ x.2 ∈ Submodule.span ℝ (tangentConeAt ℝ S x.1)}

/-- The vectors of a tangent frame are tangent vectors at its point. -/
theorem IsTangentFrame.mem_tangentPairs {v : Fin d → V} (h : IsTangentFrame S p v) (i : Fin d) :
    (p, v i) ∈ tangentPairs S :=
  ⟨h.1, h.2.2 i⟩

namespace SubmanifoldChart

variable (c : SubmanifoldChart d S)

/-- The parametrisation of a chart is differentiable. -/
theorem differentiableAt_param {x : Fin d → ℝ} (hx : x ∈ c.domain) :
    DifferentiableAt ℝ c.param x :=
  ((c.contDiffOn_param.differentiableOn (by simp)) x hx).differentiableAt
    (c.isOpen_domain.mem_nhds hx)

/-- The retraction of a chart is differentiable. -/
theorem differentiableAt_coord (hp : p ∈ c.source) : DifferentiableAt ℝ c.coord p :=
  ((c.contDiffOn_coord.differentiableOn (by simp)) p hp).differentiableAt
    (c.isOpen_source.mem_nhds hp)

/-- The differential of the retraction inverts that of the parametrisation. -/
theorem fderiv_coord_param {x : Fin d → ℝ} (hx : x ∈ c.domain) (a : Fin d → ℝ) :
    fderiv ℝ c.coord (c.param x) (fderiv ℝ c.param x a) = a := by
  have h : HasFDerivAt (c.coord ∘ c.param)
      ((fderiv ℝ c.coord (c.param x)).comp (fderiv ℝ c.param x)) x :=
    (c.differentiableAt_coord (c.param_mem x hx).2).hasFDerivAt.comp x
      (c.differentiableAt_param hx).hasFDerivAt
  have h' : HasFDerivAt (c.coord ∘ c.param) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventuallyEq_of_mem (c.isOpen_domain.mem_nhds hx) c.coord_param)
  exact DFunLike.congr_fun (h.unique h') a

/-- The differential of the parametrisation inverts that of the retraction on tangent vectors. -/
theorem fderiv_param_coord (hp : p ∈ S ∩ c.source) {w : V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    fderiv ℝ c.param (c.coord p) (fderiv ℝ c.coord p w) = w := by
  have h : HasFDerivWithinAt (c.param ∘ c.coord)
      ((fderiv ℝ c.param (c.coord p)).comp (fderiv ℝ c.coord p)) S p :=
    ((c.differentiableAt_param (c.coord_mem p hp.2)).hasFDerivAt.comp p
      (c.differentiableAt_coord hp.2).hasFDerivAt).hasFDerivWithinAt
  have h' : HasFDerivWithinAt (c.param ∘ c.coord) (ContinuousLinearMap.id ℝ V) S p := by
    refine (hasFDerivWithinAt_id p S).congr_of_eventuallyEq ?_ (c.param_coord p hp)
    filter_upwards [nhdsWithin_le_nhds (c.isOpen_source.mem_nhds hp.2), self_mem_nhdsWithin]
      with q hq hqS using c.param_coord q ⟨hqS, hq⟩
  exact eqOn_span_tangentConeAt h h' hw

/-- The differential of the parametrisation takes values in the tangent span. -/
theorem fderiv_param_mem_span (hp : p ∈ S ∩ c.source) (a : Fin d → ℝ) :
    fderiv ℝ c.param (c.coord p) a ∈ Submodule.span ℝ (tangentConeAt ℝ S p) := by
  have hx := c.coord_mem p hp.2
  have h := mapsTo_span_tangentConeAt (v := a) (t := S)
    ((c.differentiableAt_param hx).hasFDerivAt.hasFDerivWithinAt (s := c.domain))
    (fun y hy ↦ (c.param_mem y hy).1)
    (Submodule.subset_span (by
      rw [tangentConeAt_of_mem_nhds (c.isOpen_domain.mem_nhds hx)]; trivial))
  rwa [c.param_coord p hp] at h

/-- The chart sees a tangent frame as a linearly independent family. -/
theorem linearIndependent_fderiv_coord (hp : p ∈ c.source) {v : Fin d → V}
    (hv : IsTangentFrame S p v) : LinearIndependent ℝ (fderiv ℝ c.coord p ∘ v) := by
  refine LinearIndependent.of_comp (fderiv ℝ c.param (c.coord p)).toLinearMap ?_
  have h : ⇑(fderiv ℝ c.param (c.coord p)).toLinearMap ∘ (fderiv ℝ c.coord p ∘ v) = v :=
    funext fun i ↦ c.fderiv_param_coord ⟨hv.1, hp⟩ (hv.2.2 i)
  rw [h]
  exact hv.2.1

/-- A family of tangent vectors is a frame when the chart sees it as linearly independent. -/
theorem isTangentFrame_of_linearIndependent (hp : p ∈ S ∩ c.source) {v : Fin d → V}
    (hv : ∀ i, v i ∈ Submodule.span ℝ (tangentConeAt ℝ S p))
    (h : LinearIndependent ℝ (fderiv ℝ c.coord p ∘ v)) : IsTangentFrame S p v :=
  ⟨hp.1, LinearIndependent.of_comp (fderiv ℝ c.coord p).toLinearMap h, hv⟩

/-- The images of independent parameter vectors form a tangent frame. -/
theorem isTangentFrame_fderiv_param (hp : p ∈ S ∩ c.source) {a : Fin d → Fin d → ℝ}
    (ha : LinearIndependent ℝ a) :
    IsTangentFrame S p fun i ↦ fderiv ℝ c.param (c.coord p) (a i) := by
  refine c.isTangentFrame_of_linearIndependent hp (fun i ↦ c.fderiv_param_mem_span hp _) ?_
  convert ha using 1
  funext i
  have h := c.fderiv_coord_param (c.coord_mem p hp.2) (a i)
  rwa [c.param_coord p hp] at h

/-- A map smooth on the submanifold is smooth in the parameters. -/
theorem contDiffOn_comp_param (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (f ∘ c.param) c.domain :=
  hf.comp c.contDiffOn_param fun x hx ↦ (c.param_mem x hx).1

/-- The differential within the submanifold, computed in the chart. -/
theorem fderivWithin_apply (hp : p ∈ S ∩ c.source) (hf : DifferentiableWithinAt ℝ f S p) {w : V}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    fderivWithin ℝ f S p w =
      fderiv ℝ (f ∘ c.param) (c.coord p) (fderiv ℝ c.coord p w) := by
  have hx := c.coord_mem p hp.2
  have hu : UniqueDiffWithinAt ℝ c.domain (c.coord p) :=
    c.isOpen_domain.uniqueDiffOn _ hx
  rw [← c.param_coord p hp] at hf
  have hcomp : HasFDerivWithinAt (f ∘ c.param)
      ((fderivWithin ℝ f S (c.param (c.coord p))).comp (fderiv ℝ c.param (c.coord p)))
      c.domain (c.coord p) :=
    hf.hasFDerivWithinAt.comp _ (c.differentiableAt_param hx).hasFDerivAt.hasFDerivWithinAt
      fun y hy ↦ (c.param_mem y hy).1
  rw [← fderivWithin_of_isOpen c.isOpen_domain hx, hcomp.fderivWithin hu]
  simp [c.param_coord p hp, c.fderiv_param_coord hp hw]

/-- A chart restricted to an open set in which two sets agree, as a chart of the other set. -/
def congr {U : Set V} (hU : IsOpen U) (h : ∀ q ∈ U, q ∈ S ↔ q ∈ T) : SubmanifoldChart d T where
  domain := c.domain ∩ c.param ⁻¹' U
  source := c.source ∩ U ∩ c.coord ⁻¹' (c.domain ∩ c.param ⁻¹' U)
  param := c.param
  coord := c.coord
  isOpen_domain := c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hU
  isOpen_source := (c.contDiffOn_coord.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (c.isOpen_source.inter hU)
    (c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hU)
  contDiffOn_param := c.contDiffOn_param.mono inter_subset_left
  contDiffOn_coord := c.contDiffOn_coord.mono (inter_subset_left.trans inter_subset_left)
  param_mem x hx := ⟨(h _ hx.2).1 (c.param_mem x hx.1).1,
    ⟨(c.param_mem x hx.1).2, hx.2⟩, by simpa [c.coord_param x hx.1] using hx⟩
  coord_mem p hp := hp.2
  coord_param x hx := c.coord_param x hx.1
  param_coord p hp := c.param_coord p ⟨(h _ hp.2.1.2).2 hp.1, hp.2.1.1⟩

/-- The restricted chart still contains the points of the open set. -/
theorem mem_congr_source {U : Set V} (hU : IsOpen U) (h : ∀ q ∈ U, q ∈ S ↔ q ∈ T)
    (hp : p ∈ S ∩ c.source) (hpU : p ∈ U) : p ∈ (c.congr hU h).source :=
  ⟨⟨hp.2, hpU⟩, c.coord_mem p hp.2, by simpa [c.param_coord p hp] using hpU⟩

end SubmanifoldChart

/-- A set that is near each of its points equal to some submanifold is a submanifold. -/
theorem IsSubmanifold.of_local
    (h : ∀ p ∈ S, ∃ T, IsSubmanifold d T ∧ ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T) : IsSubmanifold d S := by
  intro p hp
  obtain ⟨T, hT, hST⟩ := h p hp
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hST
  obtain ⟨c, hc⟩ := hT p (hST.self_of_nhds.1 hp)
  exact ⟨c.congr hUo fun q hq ↦ (hU hq).symm,
    c.mem_congr_source hUo _ ⟨hST.self_of_nhds.1 hp, hc⟩ hpU⟩

/-- A tangent frame of a submanifold spans the tangent span. -/
theorem IsTangentFrame.span_eq {v : Fin d → V} (hv : IsTangentFrame S p v)
    (hS : IsSubmanifold d S) :
    Submodule.span ℝ (range v) = Submodule.span ℝ (tangentConeAt ℝ S p) := by
  obtain ⟨c, hc⟩ := hS p hv.1
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 hv.2.2)) fun w hw ↦ ?_
  have hli := c.linearIndependent_fderiv_coord hc hv
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : fderiv ℝ c.coord p w ∈ Submodule.span ℝ (range (fderiv ℝ c.coord p ∘ v)) := by
    simp [htop]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  rw [← c.fderiv_param_coord ⟨hv.1, hc⟩ hw, ← ha]
  simp only [Function.comp_apply, map_sum, map_smul]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [c.fderiv_param_coord ⟨hv.1, hc⟩ (hv.2.2 i)]
  exact Submodule.subset_span (mem_range_self i)

/-- Every tangent vector of a submanifold is a combination of the vectors of a tangent frame. -/
theorem IsTangentFrame.exists_sum_smul_eq {v : Fin d → V} (hv : IsTangentFrame S p v)
    (hS : IsSubmanifold d S) {w : V} (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S p)) :
    ∃ a : Fin d → ℝ, ∑ i, a i • v i = w :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rwa [hv.span_eq hS])

/-- The image of a tangent frame under a differential with a left inverse is a tangent frame. -/
theorem IsTangentFrame.map {S' : Set W} {v : Fin d → V} (hv : IsTangentFrame S p v)
    {f' : V →L[ℝ] W} (hf : HasFDerivWithinAt f f' S p) (hfS : MapsTo f S S')
    (hinj : InjOn f' (Submodule.span ℝ (tangentConeAt ℝ S p) : Set V)) :
    IsTangentFrame S' (f p) fun i ↦ f' (v i) := by
  refine ⟨hfS hv.1, ?_, fun i ↦ mapsTo_span_tangentConeAt hf hfS (hv.2.2 i)⟩
  refine hv.2.1.map (f := (f' : V →ₗ[ℝ] W)) ?_
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx, hx0⟩
  have hxS : x ∈ Submodule.span ℝ (tangentConeAt ℝ S p) :=
    Submodule.span_le.2 (range_subset_iff.2 hv.2.2) hx
  exact hinj hxS (Submodule.zero_mem _) (by simpa using hx0)

/-- A map of submanifolds with a left inverse carries tangent frames to tangent frames. -/
theorem IsTangentFrame.map_of_leftInvOn {S' : Set W} {g : W → V} {v : Fin d → V}
    (hv : IsTangentFrame S p v) (hf : DifferentiableWithinAt ℝ f S p)
    (hg : DifferentiableWithinAt ℝ g S' (f p)) (hfS : MapsTo f S S') (hgf : LeftInvOn g f S) :
    IsTangentFrame S' (f p) fun i ↦ fderivWithin ℝ f S p (v i) := by
  refine hv.map hf.hasFDerivWithinAt hfS fun x hx y hy hxy ↦ ?_
  have key : ∀ z ∈ Submodule.span ℝ (tangentConeAt ℝ S p),
      fderivWithin ℝ g S' (f p) (fderivWithin ℝ f S p z) = z := fun z hz ↦ by
    rw [← fderivWithin_comp_apply hg hf hfS hz]
    exact fderivWithin_apply_of_eventuallyEq_id
      (eventually_nhdsWithin_of_forall fun q hq ↦ hgf hq) (hgf hv.1) hz
  rw [← key x hx, hxy, key y hy]

/-- Near a point of a submanifold, the differential of a smooth map on it is given on tangent
vectors by a map smooth in the point and the vector together. -/
theorem SubmanifoldChart.contDiffOn_fderiv_comp_param (c : SubmanifoldChart d S)
    (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun x : V × V ↦
      fderiv ℝ (f ∘ c.param) (c.coord x.1) (fderiv ℝ c.coord x.1 x.2)) (c.source ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ c.param)) c.domain :=
    (c.contDiffOn_comp_param hf).fderiv_of_isOpen c.isOpen_domain (by simp)
  have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ c.coord) c.source :=
    c.contDiffOn_coord.fderiv_of_isOpen c.isOpen_source (by simp)
  exact ((h₁.comp c.contDiffOn_coord c.coord_mem).comp contDiffOn_fst fun _ hx ↦ hx.1).clm_apply
    ((h₂.comp contDiffOn_fst fun _ hx ↦ hx.1).clm_apply contDiffOn_snd)

/-- The differential of a smooth map on a submanifold depends smoothly on the point and the
tangent vector together. -/
theorem IsSubmanifold.contDiffOn_fderivWithin_apply (hS : IsSubmanifold d S)
    (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun x : V × V ↦ fderivWithin ℝ f S x.1 x.2) (tangentPairs S) := by
  rintro ⟨p, w⟩ hpw
  obtain ⟨c, hc⟩ := hS p hpw.1
  have hs : c.source ×ˢ (univ : Set V) ∈ 𝓝 (p, w) :=
    (c.isOpen_source.prod isOpen_univ).mem_nhds ⟨hc, trivial⟩
  have heq : ∀ x ∈ tangentPairs S ∩ c.source ×ˢ univ, fderivWithin ℝ f S x.1 x.2 =
      fderiv ℝ (f ∘ c.param) (c.coord x.1) (fderiv ℝ c.coord x.1 x.2) := fun x hx ↦
    c.fderivWithin_apply ⟨hx.1.1, hx.2.1⟩ ((hf x.1 hx.1.1).differentiableWithinAt (by simp))
      hx.1.2
  exact (((c.contDiffOn_fderiv_comp_param hf).mono inter_subset_right (p, w)
    ⟨hpw, hc, trivial⟩).congr heq (heq _ ⟨hpw, hc, trivial⟩)).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ hs)

end CobordismLow
