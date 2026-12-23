import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Lemmas.EulerStructure.SmoothSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.PullbackBilinearSection

/-!
# Metrics and frames of a disjoint union

Riemannian metrics on two manifolds make up a metric on their disjoint union, which is smooth if
they are, and the orthonormal frames of a summand are an open part of those of the disjoint union.

## Main definitions and results

* `ComplementaryLemmas.HnUnion.contMDiffAt_of_pullback`: a field of bilinear forms is smooth where it is
  the pull-back of a smooth field.
* `ComplementaryLemmas.HnUnion.metric`: the metric of a disjoint union.
* `ComplementaryLemmas.HnUnion.isOpenEmbedding_frame`: the frames of a summand.
-/

open Set Function Topology Manifold Bundle
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.HnUnion

section Form

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I' ∞ N]

set_option backward.isDefEq.respectTransparency false in
/-- A field of bilinear forms is smooth where it is the pull-back of a smooth field under a smooth
map. -/
theorem contMDiffAt_of_pullback {f : M → N} {x₀ : M} (hf : ContMDiffAt I I' ∞ f x₀)
    {α : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {β : ∀ y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ}
    (hβ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞ (fun y : N ↦
      TotalSpace.mk' (E' →L[ℝ] E' →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) y (β y)) (f x₀))
    (h : ∀ᶠ x in 𝓝 x₀, ∀ v w, α x v w = β (f x) (mfderiv I I' f x v) (mfderiv I I' f x w)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (α x)) x₀ := by
  rw [contMDiffAt_section] at hβ ⊢
  let A : M → (E →L[ℝ] E') := inTangentCoordinates I I' id f (mfderiv I I' f) x₀
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ A x₀ := hf.mfderiv_const le_rfl
  refine (contDiff_bilinearComp_self.contMDiff.contMDiffAt.comp x₀
    ((hβ.comp x₀ hf).prodMk_space hA)).congr_of_eventuallyEq ?_
  filter_upwards [h, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
    hf.continuousAt.preimage_mem_nhds
      ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))] with x h hx hx'
  have hb : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet := by
    simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hx, mem_univ _⟩
  have hb' : f x ∈ (trivializationAt (E' →L[ℝ] ℝ)
      (fun x : N ↦ TangentSpace I' x →L[ℝ] ℝ) (f x₀)).baseSet := by
    simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hx', mem_univ _⟩
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, A, inTangentCoordinates,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.bilinearComp_apply]
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb,
    Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb']
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, h]
  have hc : f x ∈ (trivializationAt E' (TangentSpace I' : N → Type _) (f x₀)).baseSet := hx'
  rw [Trivialization.symmL_continuousLinearMapAt _ hc,
    Trivialization.symmL_continuousLinearMapAt _ hc]
  simp

end Form

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']

/-- The metric of a disjoint union. -/
def metric (g : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (g' : RiemannianMetric (fun x : M' ↦ TangentSpace I x)) :
    RiemannianMetric (fun x : M ⊕ M' ↦ TangentSpace I x) where
  inner
    | .inl x => g.inner x
    | .inr x => g'.inner x
  symm
    | .inl x => g.symm x
    | .inr x => g'.symm x
  pos
    | .inl x => g.pos x
    | .inr x => g'.pos x
  continuousAt
    | .inl x => g.continuousAt x
    | .inr x => g'.continuousAt x
  isVonNBounded
    | .inl x => g.isVonNBounded x
    | .inr x => g'.isVonNBounded x

variable [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- A field of bilinear forms on a disjoint union is smooth if it is smooth on the summands. -/
theorem contMDiff_sum {g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g' : ∀ x : M', TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g x)))
    (hg' : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M' ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M' ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g' x)))
    {α : ∀ x : M ⊕ M', TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ x, (α (.inl x) : E →L[ℝ] E →L[ℝ] ℝ) = g x)
    (h' : ∀ x, (α (.inr x) : E →L[ℝ] E →L[ℝ] ℝ) = g' x) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M ⊕ M' ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ⊕ M' ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (α x)) := by
  rintro (x | x)
  · refine contMDiffAt_of_pullback (f := Sum.elim id fun _ ↦ x)
      (contMDiff_id.sumElim contMDiff_const).contMDiffAt (hg _) ?_
    filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self x)]
    rintro _ ⟨y, rfl⟩ v w
    rw [← mfderiv_comp_inl, Sum.elim_comp_inl, mfderiv_id]
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) (h y)
  · refine contMDiffAt_of_pullback (f := Sum.elim (fun _ ↦ x) id)
      (contMDiff_const.sumElim contMDiff_id).contMDiffAt (hg' _) ?_
    filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self x)]
    rintro _ ⟨y, rfl⟩ v w
    rw [← mfderiv_comp_inr, Sum.elim_comp_inr, mfderiv_id]
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) (h' y)

end Metric

section Frames

open SmoothEulerStructure

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 X] [IsManifold I 1 Y] {j : X → Y}

/-- The tangent bundle of a summand is embedded in that of the disjoint union. -/
theorem isEmbedding_tangent (hj : IsSummand I j) :
    IsEmbedding fun v : TangentBundle I X ↦ (⟨j v.1, v.2⟩ : TangentBundle I Y) := by
  have hc := hj.continuousOn_tangent_iff (s := univ)
    (p := TotalSpace.proj (F := EuclideanSpace ℝ (Fin n))) (σ := fun v : TangentBundle I X ↦ v.2)
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have : IsEmpty (TangentBundle I X) := ⟨fun v ↦ h.elim v.1⟩
    exact .of_subsingleton _
  obtain ⟨r, hr, hrj⟩ := hj.exists_retraction x
  refine LeftInverse.isEmbedding (f := tangentMap I I r) (fun v ↦ ?_)
    (hr.continuous_tangentMap le_rfl) (continuousOn_univ.1 (hc.2 continuousOn_id))
  refine TotalSpace.ext (congrFun hrj v.1) (heq_of_eq ?_)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v.2)
    (hj.mfderiv_retraction hr hrj v.1)

variable [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : Y ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : Y ↦ TangentSpace I x)]

/-- The frames of a summand are an open part of those of the disjoint union. -/
theorem isOpenEmbedding_frame (hj : IsSummand I j)
    {F : OrthonormalFrameBundle I X → OrthonormalFrameBundle I Y}
    (hF : ∀ b, (F b).proj = j b.proj)
    (hF' : ∀ b i, (⟨(F b).proj, (F b).frame i⟩ : TangentBundle I Y) = ⟨j b.proj, b.frame i⟩)
    (hi : Injective F) (hr : ∀ b : OrthonormalFrameBundle I Y, b.proj ∈ range j → b ∈ range F) :
    IsOpenEmbedding F := by
  have hX : IsInducing fun b : OrthonormalFrameBundle I X ↦
      (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I X)) := ⟨rfl⟩
  have hY : IsInducing fun b : OrthonormalFrameBundle I Y ↦
      (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I Y)) := ⟨rfl⟩
  have h := (hj.isOpenEmbedding.isInducing.prodMap
    (IsInducing.piMap fun _ : Fin n ↦ (isEmbedding_tangent hj).isInducing)).comp hX
  refine ⟨⟨hY.of_comp_iff.1 ?_, hi⟩, ?_⟩
  · convert h using 1
    exact funext fun b ↦ Prod.ext (hF b) (funext (hF' b))
  · have hp : Continuous fun b : OrthonormalFrameBundle I Y ↦ b.proj :=
      continuous_fst.comp hY.continuous
    convert hj.isOpenEmbedding.isOpen_range.preimage hp
    ext b
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.proj, by rw [← hF, hc]⟩, hr b⟩

end Frames

end ComplementaryLemmas.HnUnion
