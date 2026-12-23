/-
Frames of a threefold along the boundary of nearby curves.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.BareCurves.Linear.Transport
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Frames along the boundary of nearby curves

Transport to nearby curves carries frames of the threefold along the boundary to homotopic frames.

## Main results

* `BareCurves.continuousAt_field_apply`: smooth families of linear maps carry continuous fields to
  continuous fields.
* `BareCurves.IsTransport.eventually_exists_frames`: the frames.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Linear maps that carry smooth fields along one map to smooth fields along another one carry
continuous fields over other spaces to continuous fields. -/
theorem continuousAt_field_apply {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f g : N → X} {T : N → E →L[ℝ] E} {r : N} (hf : ContMDiffAt K 𝓘(ℝ, E) ∞ f r)
    (hT : ∀ w : N → E, ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r → ContMDiffAt K 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨g q, T q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r) {Z : Type*} [TopologicalSpace Z]
    {h : Z → N} {w : Z → E} {z : Z} (hh : ContinuousAt h z) (hz : h z = r)
    (hw : ContinuousAt (fun q => (⟨f (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) z) :
    ContinuousAt (fun q => (⟨g (h q), T (h q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) z := by
  subst hz
  have hg := (contMDiffAt_field_iff.1 (hT (fun _ => 0) (contMDiffAt_field_iff.2
    ⟨hf, contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun _ => map_zero _)⟩))).1
  refine (FiberBundle.continuousAt_totalSpace E _).2 ⟨hg.continuousAt.comp hh, ?_⟩
  refine (((contMDiffAt_inChart_of_forall hf hT).continuousAt.comp hh).clm_apply
    ((FiberBundle.continuousAt_totalSpace E _).1 hw).2).congr ?_
  filter_upwards [(hf.continuousAt.comp hh).preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f (h z)))] with q hq
  have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (f (h q))
  refine congrArg (fun e => tangentCoordChange 𝓘(ℝ, E) (g (h q)) (g (h z)) (g (h q))
    (T (h q) e)) ?_
  exact (tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩).trans (tangentCoordChange_self hq')

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X}
  {e₀ : P} {y : P → S → X} {Θ Θ' : P → S → E →L[ℝ] E}

/-- **Frames along the boundary of nearby curves.** Transport carries frames of the threefold along
the boundary of a curve to homotopic frames along the boundary of the nearby curves. -/
theorem IsTransport.eventually_exists_frames (hΘ : IsTransport J' i e₀ y univ Θ Θ')
    (hu : IsBorderedCurve (J' e₀) i (y e₀)) {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hf : ∀ p, i (f p).1.1 = y e₀ p) :
    ∀ᶠ e in 𝓝 e₀, ∃ f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o), f.Homotopic f' ∧ ∀ p,
      i (f' p).1.1 = y e p ∧
        ∀ k, frameVector (E := E) i (f' p) k = Θ e p (frameVector i (f p) k) := by
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  -- the vectors of the frames
  let O : Set P := {e | ∀ p : S, (p ∈ (𝓡∂ 2).boundary S → ∀ m v, i m = y e₀ p → ∃ m' v',
      i m' = y e p ∧ Θ e p (threefoldDeriv i m v) = threefoldDeriv i m' v') ∧
    ∀ w : P × S → E, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) (e, p) →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, Θ q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) (e, p)}
  have hO : O ∈ 𝓝 e₀ := by
    have h1 {Q : P × S → Prop} (h : ∀ p, ∀ᶠ q in 𝓝 (e₀, p), Q q) : ∀ᶠ e in 𝓝 e₀, ∀ p, Q (e, p) :=
      (isCompact_univ.eventually_forall_of_forall_eventually fun p _ => h p).mono
        fun e he p => he p trivial
    exact h1 fun p => (hΘ.map_threefoldDeriv p trivial).and (hΘ.contMDiffAt p trivial)
  have h0 (q : O × (𝓡∂ 2).boundary S) : ∃ m, i m = y q.1 q.2 ∧ ∀ k : Fin 3,
      ∃ v, threefoldDeriv (E := E) i m v = Θ q.1 q.2 (frameVector i (f q.2) k) := by
    obtain ⟨m, -, hm, -⟩ := (q.1.2 q.2).1 q.2.2 (f q.2).1.1 0 (hf q.2)
    refine ⟨m, hm, fun k => ?_⟩
    obtain ⟨m', v, hm', hv⟩ := (q.1.2 q.2).1 q.2.2 (f q.2).1.1
      ((f q.2).vec (finCongr finrank_euclideanSpace_fin.symm k)) (hf q.2)
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
    exact ⟨v, hv.symm⟩
  choose m hm v hv using h0
  have hc (k) : Continuous fun q => (⟨m q, v q k⟩ : TangentBundle (𝓡 3) M) := by
    refine continuous_threefoldVector hu.isSmoothEmbedding
      (continuous_iff_continuousAt.2 fun q => ?_)
    have h1 := continuousAt_field_apply (f := fun r : P × S => y e₀ r.2)
      (T := fun r => Θ r.1 r.2) (g := fun r => y r.1 r.2) (r := (q.1.1, q.2.1))
      (h := fun q : O × (𝓡∂ 2).boundary S => (q.1.1, q.2.1)) (z := q)
      (w := fun q => frameVector (E := E) i (f q.2) k)
      (hu.contMDiff.contMDiffAt.comp _ contMDiffAt_snd) (q.1.2 q.2).2 (by fun_prop) rfl ?_
    · refine h1.congr (.of_forall fun q => ?_)
      exact (congrArg₂ (fun x e => (⟨x, e⟩ : TangentBundle 𝓘(ℝ, E) X)) (hm q) (hv q k)).symm
    · have h2 : Continuous fun p => (f p).1.2 (finCongr finrank_euclideanSpace_fin.symm k) :=
        (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp f.continuous))
      refine (((hu.isSmoothEmbedding.contMDiff.continuous_tangentMap (by simp)).comp
        h2).comp continuous_snd).continuousAt.congr (.of_forall fun q => ?_)
      refine (congrArg (tangentMap (𝓡 3) 𝓘(ℝ, E) i) (OrientedFrameBundle.totalSpaceMk_vec (f q.2)
        (finCongr finrank_euclideanSpace_fin.symm k)).symm).trans ?_
      exact congrArg (fun x => (⟨x, frameVector (E := E) i (f q.2) k⟩ : TangentBundle 𝓘(ℝ, E) X))
        (hf q.2)
  -- they are positive
  let F (q : O × (𝓡∂ 2).boundary S) : M × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) →
    TangentBundle (𝓡 3) M) := (m q, fun k => ⟨m q, v q (finCongr finrank_euclideanSpace_fin k)⟩)
  have h0 : e₀ ∈ O := mem_of_mem_nhds hO
  have hF0 (p) : (f p).1 = F (⟨e₀, h0⟩, p) := by
    refine hu.frame_eq (f p) ((hf p).trans (hm (⟨e₀, h0⟩, p)).symm) fun k => ?_
    rw [hv, (hΘ.apply_self p trivial).self_of_nhds]
    rfl
  have h1 : ∀ᶠ e in 𝓝 (⟨e₀, h0⟩ : O), ∀ p, IsOrientedFrame o (F (e, p)) :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      eventually_isOrientedFrame (m := m)
        (F := fun q k => v q (finCongr finrank_euclideanSpace_fin k))
        ((FiberBundle.continuous_proj _ _).comp (hc 0)).continuousAt (fun k => (hc _).continuousAt)
        (show IsOrientedFrame o (F (⟨e₀, h0⟩, p)) from hF0 p ▸ (f p).2)).mono
          fun e he p => he p trivial
  have h2 : {e | ∃ h : e ∈ O, ∀ p, IsOrientedFrame o (F (⟨e, h⟩, p))} ∈ 𝓝 e₀ := by
    rw [← map_nhds_subtype_coe_eq_nhds h0 hO]
    exact mem_map.2 (h1.mono fun e he => ⟨e.2, he⟩)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  filter_upwards [Metric.ball_mem_nhds e₀ hδ] with e he
  have h4 (t : unitInterval) := h3 ((convex_ball e₀ δ).lineMap_mem (Metric.mem_ball_self hδ) he t.2)
  choose hO' h5 using h4
  have hF : Continuous F :=
    ((FiberBundle.continuous_proj _ _).comp (hc 0)).prodMk (continuous_pi fun _ => hc _)
  let H : C(unitInterval × (𝓡∂ 2).boundary S, OrientedFrameBundle o) :=
    ⟨fun z => ⟨F (⟨AffineMap.lineMap e₀ e (z.1 : ℝ), hO' z.1⟩, z.2), h5 z.1 z.2⟩,
      (hF.comp (((AffineMap.lineMap_continuous.comp (continuous_subtype_val.comp
        continuous_fst)).subtype_mk _).prodMk continuous_snd)).subtype_mk _⟩
  have h6 (t : unitInterval) (e') (ht : AffineMap.lineMap e₀ e (t : ℝ) = e') (p) :
      i (H (t, p)).1.1 = y e' p ∧
        ∀ k, frameVector (E := E) i (H (t, p)) k = Θ e' p (frameVector i (f p) k) := by
    subst ht
    exact ⟨hm _, fun k => hv _ _⟩
  refine ⟨⟨fun p => H (1, p), by fun_prop⟩, ⟨⟨H, fun p => Subtype.ext ?_, fun p => rfl⟩⟩,
    h6 1 e (by simp)⟩
  rw [hF0]
  have h7 : (⟨AffineMap.lineMap e₀ e ((0 : unitInterval) : ℝ), hO' 0⟩ : O) = ⟨e₀, h0⟩ :=
    Subtype.ext (by simp)
  exact congrArg (fun q => F (q, p)) h7

end BareCurves

end
