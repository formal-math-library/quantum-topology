/-
Frames along the boundary of a curve, carried to nearby curves.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryDirections
import Canon.Lemmas.BareCurves.Linear.FrameSegments
import Canon.Lemmas.BareCurves.Linear.NearFrames
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.TransportExists
import Canon.Lemmas.BareCurves.Neck.CommonPart

/-!
# Frames carried to nearby curves

Frames of the threefold along a part of the boundary of a curve are carried to nearby curves by
transport of the last two vectors.

## Main results

* `BareCurves.IsTransport.exists_frames`: the frames.
* `BareCurves.IsTransport.eventually_frames`: they are homotopic to all frames with these vectors.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {J' : ℝ → EndoField E X} {y : ℝ → S → X} {K : Set S}
  {Θ Θ' : ℝ → S → E →L[ℝ] E}

/-- **Frames are carried to nearby curves.** -/
theorem IsTransport.exists_frames (h : IsTransport J' i 0 y K Θ Θ') (hK : IsCompact K)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y 0))
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hf : ∀ p, i (f p).1.1 = y 0 p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) (y 0) p (EuclideanSpace.single 1 r)) :
    ∃ ε > 0, ∃ F : C(ball (0 : ℝ) ε × {p : (𝓡∂ 2).boundary S // p.1 ∈ K}, OrientedFrameBundle o),
      ∀ q, i (F q).1.1 = y q.1 q.2.1 ∧ (∃ r > 0, frameVector i (F q) 0 =
        curveDeriv (E := E) (y q.1) q.2.1 (EuclideanSpace.single 1 r)) ∧
          ∀ k ≠ 0, frameVector i (F q) k = Θ q.1 q.2.1 (frameVector i (f q.2.1) k) := by
  obtain ⟨v, hv, hvb⟩ := exists_boundaryField (S := S)
  have hy' := fun p hp => h.eventually_contMDiffAt hy (p := p) hp
  have hev {Q : ℝ × S → Prop} (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 ((0 : ℝ), p), Q q) :
      ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p ∈ K, Q (e, p) := hK.eventually_forall_of_forall_eventually h
  obtain ⟨ε₀, hε₀, H⟩ := Metric.eventually_nhds_iff_ball.1 ((hev hy').and
    ((hev h.contMDiffAt).and (hev fun p hp => (h.map_threefoldDeriv p hp).eventually_nhds)))
  have : CompactSpace {p : (𝓡∂ 2).boundary S // p.1 ∈ K} := isCompact_iff_compactSpace.1
    (((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)).isClosedEmbedding_subtypeVal
      |>.isCompact_preimage hK)
  let w (k : Fin 3) (q : ball (0 : ℝ) ε₀ × {p : (𝓡∂ 2).boundary S // p.1 ∈ K}) : E :=
    (![curveDeriv (E := E) (y q.1) q.2.1 (v q.2.1), Θ q.1 q.2.1 (frameVector i (f q.2.1) 1),
      Θ q.1 q.2.1 (frameVector i (f q.2.1) 2)] : Fin 3 → E) k
  let c (q : ball (0 : ℝ) ε₀ × {p : (𝓡∂ 2).boundary S // p.1 ∈ K}) : ℝ × S := (q.1, q.2.1)
  have hc : Continuous c := by fun_prop
  have hf' (k) : Continuous fun p : (𝓡∂ 2).boundary S =>
      (⟨y 0 p, frameVector (E := E) i (f p) k⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    ((continuous_frameVector hi.contMDiff k).comp f.continuous).congr fun p =>
      congrArg (fun x => (⟨x, frameVector (E := E) i (f p) k⟩ : TangentBundle 𝓘(ℝ, E) X)) (hf p).1
  have hΘ (k) : Continuous fun q : ball (0 : ℝ) ε₀ × {p : (𝓡∂ 2).boundary S // p.1 ∈ K} =>
      (⟨y q.1 q.2.1, Θ q.1 q.2.1 (frameVector (E := E) i (f q.2.1) k)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    continuous_iff_continuousAt.2 fun q => continuousAt_field_apply (f := fun q : ℝ × S => y 0 q.2)
      (T := fun q => Θ q.1 q.2) (h := c) ((hy.comp contMDiff_snd) _) ((H q.1 q.1.2).2.1 _ q.2.2)
      hc.continuousAt rfl ((hf' k).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hw (k) : Continuous fun q => (⟨y q.1 q.2.1, w k q⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    fin_cases k
    · exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (f := c)
        (contMDiffAt_curveDeriv_family ((H q.1 q.1.2).1 _ q.2.2) (hv _)).continuousAt
        hc.continuousAt
    exacts [hΘ 1, hΘ 2]
  have hT (q) : ∃ m, i m = y q.1 q.2.1 ∧ ∀ k, w k q ∈ range (threefoldDeriv (E := E) i m) := by
    have h1 := (H q.1 q.1.2).2.2 _ q.2.2
    have h2 (v) := h1.self_of_nhds q.2.1.2 _ v (hf q.2.1).1
    obtain ⟨m, -, hm, -⟩ := h2 0
    have h3 (k) : Θ q.1 q.2.1 (frameVector i (f q.2.1) k) ∈
        range (threefoldDeriv (E := E) i m) := by
      obtain ⟨m', v', hm', hv'⟩ := h2 ((f q.2.1).vec (finCongr finrank_euclideanSpace_fin.symm k))
      obtain rfl := hi.isEmbedding.injective (hm'.trans hm.symm)
      exact ⟨v', hv'.symm⟩
    refine ⟨m, hm, fun k => ?_⟩
    fin_cases k
    · obtain ⟨r, -, hr⟩ := hvb _ q.2.1.2
      have h4 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y q.1) q.2.1 :=
        ContMDiffAt.comp (g := fun q : ℝ × S => y q.1 q.2) (f := fun p => (q.1.1, p)) q.2.1.1
          ((H q.1 q.1.2).1 _ q.2.2) (contMDiffAt_const.prodMk contMDiffAt_id)
      have h5 : ∀ᶠ p in 𝓝 q.2.1.1, p ∈ (𝓡∂ 2).boundary S → y q.1 p ∈ range i := by
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually h1]
          with p hp hpS
        obtain ⟨m, -, hm, -⟩ := hp hpS _ 0 (hf ⟨p, hpS⟩).1
        exact ⟨m, hm⟩
      obtain ⟨a, ha⟩ := exists_threefoldDeriv_eq_of_eventually hi (h4.mdifferentiableAt (by simp))
        q.2.1.2 h5 hm (EuclideanSpace.single 0 r)
      refine ⟨a, ha.trans (congrArg _ (Eq.trans ?_ hr.symm))⟩
      ext j
      fin_cases j <;> simp [Manifold.BoundaryStatement.insertZero]
    exacts [h3 1, h3 2]
  have h1 := isOpen_setOf_frame (o := o) hi hw hT
  have h2 : ∀ᶠ e : ball (0 : ℝ) ε₀ in 𝓝 ⟨0, mem_ball_self hε₀⟩, ∀ p ∈ (univ : Set _),
      ∃ F : OrientedFrameBundle o, i F.1.1 = y e p.1 ∧ ∀ k, frameVector i F k = w k (e, p) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ =>
      h1.mem_nhds (by
        have h3 := (h.apply_self _ p.2).self_of_nhds
        obtain ⟨h4, r, hr, h0⟩ := hf p
        obtain ⟨r', hr', h0'⟩ := hvb p p.1.2
        obtain ⟨F, h5, h6, h7⟩ := exists_frame_smul (E := E) i (f p) (div_pos hr' hr)
        refine ⟨F, (congrArg i h5).trans h4, fun k => ?_⟩
        fin_cases k
        · refine h6.trans ?_
          rw [h0, ← map_smul]
          refine congrArg (curveDeriv (y 0) p) (Eq.trans ?_ h0'.symm)
          ext k
          fin_cases k <;> simp [hr.ne']
        · exact (h7 1 (by simp)).trans (DFunLike.congr_fun h3 _).symm
        · exact (h7 2 (by simp)).trans (DFunLike.congr_fun h3 _).symm)
  obtain ⟨ε₁, hε₁, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have h4 {e : ℝ} (he : e ∈ ball (0 : ℝ) (min ε₀ ε₁)) : e ∈ ball (0 : ℝ) ε₀ :=
    ball_subset_ball (min_le_left _ _) he
  let j (q : ball (0 : ℝ) (min ε₀ ε₁) × {p : (𝓡∂ 2).boundary S // p.1 ∈ K}) :
      ball (0 : ℝ) ε₀ × {p : (𝓡∂ 2).boundary S // p.1 ∈ K} := (⟨q.1, h4 q.1.2⟩, q.2)
  have hj : Continuous j := by fun_prop
  obtain ⟨F, hF⟩ := exists_frameMap hi (fun k => (hw k).comp hj) fun q =>
    h3 ⟨q.1, h4 q.1.2⟩ (ball_subset_ball (min_le_right _ _) q.1.2) q.2 (mem_univ _)
  refine ⟨_, lt_min hε₀ hε₁, F, fun q => ⟨(hF q).1, ?_, fun k hk => ?_⟩⟩
  · obtain ⟨r, hr, h0⟩ := hvb _ q.2.1.2
    exact ⟨r, hr, ((hF q).2 0).trans (congrArg _ h0)⟩
  · refine ((hF q).2 k).trans ?_
    fin_cases k
    exacts [absurd rfl hk, rfl, rfl]

/-- Homotopies of maps to a product with one constant component. -/
private theorem homotopicWith_prodMk {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a b : C(Y, Z)} {Q : C(Y, Z) → Prop} (h : a.HomotopicWith b Q) (c : ℝ)
    {Q' : C(Y, ℝ × Z) → Prop} (hQ : ∀ g, Q g → Q' ((ContinuousMap.const Y c).prodMk g)) :
    ((ContinuousMap.const Y c).prodMk a).HomotopicWith ((ContinuousMap.const Y c).prodMk b) Q' := by
  obtain ⟨G⟩ := h
  exact ⟨⟨⟨(ContinuousMap.const _ c).prodMk G.toContinuousMap,
    fun y => Prod.ext rfl (G.apply_zero y), fun y => Prod.ext rfl (G.apply_one y)⟩,
      fun t => hQ _ (G.prop t)⟩⟩

/-- **Frames are carried to nearby curves**, and are homotopic to all frames whose last vectors are
carried. -/
theorem IsTransport.eventually_frames (h : IsTransport J' i 0 y K Θ Θ') (hK : IsCompact K)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y 0))
    {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hf : ∀ p, i (f p).1.1 = y 0 p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) (y 0) p (EuclideanSpace.single 1 r)) :
    ∀ᶠ ε in 𝓝 0, (∀ p : (𝓡∂ 2).boundary S, p.1 ∈ K → ∃ F : OrientedFrameBundle o, i F.1.1 = y ε p ∧
        (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) (y ε) p (EuclideanSpace.single 1 r)) ∧
          ∀ k ≠ 0, frameVector i F k = Θ ε p (frameVector i (f p) k)) ∧
      ∀ g : C({p : (𝓡∂ 2).boundary S // p.1 ∈ K}, OrientedFrameBundle o),
        (∀ p, i (g p).1.1 = y ε p.1 ∧ ∀ k ≠ 0, frameVector i (g p) k =
          Θ ε p.1 (frameVector i (f p.1) k)) → ContinuousMap.HomotopicWith
        (.prodMk (.const _ 0) (f.comp ⟨Subtype.val, continuous_subtype_val⟩))
          (.prodMk (.const _ ε) g) fun G => ∀ p, |(G p).1| ≤ |ε| ∧ i (G p).2.1.1 = y (G p).1 p.1 ∧
            ∀ k ≠ 0, frameVector i (G p).2 k = Θ (G p).1 p.1 (frameVector i (f p.1) k) := by
  obtain ⟨ε₀, hε₀, F, hF⟩ := h.exists_frames hK hi hy hf
  filter_upwards [ball_mem_nhds 0 hε₀] with ε hε
  refine ⟨fun p hp => ⟨F (⟨ε, hε⟩, ⟨p, hp⟩), hF _⟩, fun g hg => ?_⟩
  let Y := {p : (𝓡∂ 2).boundary S // p.1 ∈ K}
  have hτ (τ : unitInterval) : |τ * ε| ≤ |ε| := by
    rw [abs_mul, abs_of_nonneg τ.2.1]
    exact mul_le_of_le_one_left (abs_nonneg ε) τ.2.2
  have hτ' (τ : unitInterval) : τ * ε ∈ ball (0 : ℝ) ε₀ := by
    simp only [mem_ball_zero_iff, Real.norm_eq_abs] at hε ⊢
    exact (hτ τ).trans_lt hε
  let F' (e : ball (0 : ℝ) ε₀) : C(Y, OrientedFrameBundle o) :=
    F.comp ⟨fun p => (e, p), by fun_prop⟩
  have h0 : (0 : ℝ) ∈ ball (0 : ℝ) ε₀ := mem_ball_self hε₀
  have h1 (p : Y) (k) (hk : k ≠ 0) : frameVector i (f p.1) k =
      frameVector (E := E) i (F' ⟨0, h0⟩ p) k :=
    ((hF (⟨0, h0⟩, p)).2.2 k hk).trans
      (DFunLike.congr_fun (h.apply_self _ p.2).self_of_nhds _) |>.symm
  have h2 : (f.comp ⟨Subtype.val, continuous_subtype_val⟩).HomotopicWith (F' ⟨0, h0⟩) _ :=
    homotopicWith_of_frameVector_eq hi fun p =>
      ⟨hi.isEmbedding.injective ((hf p).1.trans (hF (⟨0, h0⟩, p)).1.symm), h1 p⟩
  have h3 : (F' ⟨ε, hε⟩).HomotopicWith g _ :=
    homotopicWith_of_frameVector_eq hi fun p =>
      ⟨hi.isEmbedding.injective ((hF (⟨ε, hε⟩, p)).1.trans (hg p).1.symm), fun k hk =>
        ((hF (⟨ε, hε⟩, p)).2.2 k hk).trans ((hg p).2 k hk).symm⟩
  refine (homotopicWith_prodMk h2 0 fun g hg' p => ⟨by simp, ?_, fun k hk => ?_⟩).trans
    (.trans ⟨⟨⟨⟨fun q => (q.1 * ε, F (⟨q.1 * ε, hτ' q.1⟩, q.2)), by fun_prop⟩, fun p => ?_,
      fun p => ?_⟩, fun τ p => ⟨hτ τ, (hF _).1, (hF _).2.2⟩⟩⟩
        (homotopicWith_prodMk h3 ε fun g hg' p => ⟨le_rfl, ?_, fun k hk => ?_⟩))
  · exact (congrArg i (hg' p).1).trans (hf p).1
  · exact ((hg' p).2 k hk).trans (DFunLike.congr_fun (h.apply_self _ p.2).self_of_nhds _).symm
  · exact Prod.ext (zero_mul ε) (congrArg (fun e => F (e, p)) (Subtype.ext (zero_mul ε)))
  · exact Prod.ext (one_mul ε) (congrArg (fun e => F (e, p)) (Subtype.ext (one_mul ε)))
  · exact (congrArg i (hg' p).1).trans (hF (⟨ε, hε⟩, p)).1
  · exact ((hg' p).2 k hk).trans ((hF (⟨ε, hε⟩, p)).2.2 k hk)

end BareCurves
