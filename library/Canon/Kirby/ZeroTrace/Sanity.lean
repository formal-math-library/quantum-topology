/-
Tests for the 0-trace of a knot.
-/
import Canon.Kirby.ZeroTrace
import Canon.Lemmas.Kirby.ZeroTraceBoundary
import Canon.Lemmas.Kirby.ZeroTraceUnknotTwist
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Tests for `Kirby.IsZeroTrace`

* Example: `S² × D²` is the 0-trace of the great circle, with one of its orientations.
* A 0-trace is compact, connected, Hausdorff, not empty, of dimension 4, and it has boundary
  points; so the 4-sphere and `ℝ⁴` are 0-traces of no knot.
* The framing counts: a tube whose trace is `S² × D²` has parallels that do not link the core,
  and a manifold with boundary that is the trace of a tube of another framing is no 0-trace.
* The orientation is that of the ball: a positive smooth embedding of the open ball exists, and
  the standard data of `S² × D²` serve one of the two orientations only.
* The handle is glued smoothly: the standard data followed by a twist of `S² × D²` that fixes the
  ball and is not smooth in the handle are data for no orientation.
* The relation passes to oriented diffeomorphic manifolds, and it holds of the handlebody
  presented by the knot with framing `0` and no dot.
-/

noncomputable section

namespace Kirby

open scoped Manifold ContDiff
open Metric Set Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W}

/-- **Example.**  The product of the 2-sphere and the disc is the 0-trace of the great circle,
with one of its orientations. -/
theorem exists_isZeroTrace_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc),
      IsZeroTrace Knot.SphereTube.greatCircle
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc) o := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨o, ho⟩ := UnknotZeroTrace.exists_orientation
  exact ⟨o, inferInstance, Knot.SphereTube.tube 0,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube 0, UnknotZeroTrace.traceHomeomorph,
    UnknotZeroTrace.ballMap, UnknotZeroTrace.handleMap, UnknotZeroTrace.traceHomeomorph_ball,
    UnknotZeroTrace.traceHomeomorph_handle,
    fun p hp => UnknotZeroTrace.isLocalDiffeomorphWithinAt_ballMap
      (mem_closedBall_zero_iff.1 hp.1) fun hd => hp.2
        (UnknotZeroTrace.mem_boundaryTorus_of_disc_eq_zero (mem_closedBall_zero_iff.1 hp.1) hd),
    fun q hq => UnknotZeroTrace.isLocalDiffeomorphWithinAt_handleMap hq.1, ho⟩

/-- **The orientation counts**: the standard data of `S² × D²` exhibit it as a 0-trace with one
orientation and not with the reversed one. -/
theorem isZeroTraceData_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) UnknotZeroTrace.Space,
      IsZeroTraceData o (Knot.SphereTube.tube 0) UnknotZeroTrace.traceHomeomorph
          UnknotZeroTrace.ballMap UnknotZeroTrace.handleMap ∧
        ¬ IsZeroTraceData (-o) (Knot.SphereTube.tube 0) UnknotZeroTrace.traceHomeomorph
          UnknotZeroTrace.ballMap UnknotZeroTrace.handleMap := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨o, ho⟩ := UnknotZeroTrace.exists_orientation
  refine ⟨o, ⟨UnknotZeroTrace.traceHomeomorph_ball, UnknotZeroTrace.traceHomeomorph_handle,
    fun p hp => UnknotZeroTrace.isLocalDiffeomorphWithinAt_ballMap
      (mem_closedBall_zero_iff.1 hp.1) fun hd => hp.2
        (UnknotZeroTrace.mem_boundaryTorus_of_disc_eq_zero (mem_closedBall_zero_iff.1 hp.1) hd),
    fun q hq => UnknotZeroTrace.isLocalDiffeomorphWithinAt_handleMap hq.1, ho⟩, ?_⟩
  rintro ⟨-, -, -, -, hneg⟩
  obtain ⟨A, hA, hA'⟩ := ho 0 (mem_ball_self one_pos)
  obtain ⟨B, hB, hB'⟩ := hneg 0 (mem_ball_self one_pos)
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

/-- **The handle is glued smoothly**: the standard data followed by the twist, which fixes the
ball and is continuous but not differentiable inside the handle, are data for no orientation. -/
theorem not_isZeroTraceData_twist
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) UnknotZeroTrace.Space) :
    ¬ IsZeroTraceData o (Knot.SphereTube.tube 0)
      (UnknotZeroTrace.traceHomeomorph.trans UnknotZeroTrace.twist) UnknotZeroTrace.ballMap
      (UnknotZeroTrace.twist ∘ UnknotZeroTrace.handleMap) := by
  rintro ⟨-, -, -, hη, -⟩
  refine UnknotZeroTrace.not_contMDiffWithinAt_twist_handleMap (hη (0, 1 / 2) ⟨⟨?_, ?_⟩, ?_⟩).1
  · simp
  · simp only [mem_closedBall_zero_iff]; norm_num
  · rintro ⟨h, -⟩
    simp at h

/-- A 0-trace is a compact, connected, Hausdorff and non-empty smooth manifold. -/
theorem IsZeroTrace.compact_connected (h : IsZeroTrace K W o) :
    IsManifold I ∞ W ∧ CompactSpace W ∧ ConnectedSpace W ∧ T2Space W ∧ Nonempty W := by
  obtain ⟨hW, T, -, φ, -⟩ := h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact ⟨hW, φ.compactSpace, φ.surjective.connectedSpace φ.continuous, φ.t2Space,
    ⟨φ (Trace.ball _ ⟨0, mem_closedBall_self zero_le_one⟩)⟩⟩

/-- A 0-trace has dimension 4. -/
theorem IsZeroTrace.finrank_eq (h : IsZeroTrace K W o) : finrank ℝ E = 4 := by
  obtain ⟨-, T, -, φ, g, η, -, -, -, -, hor⟩ := h
  obtain ⟨A, -, -⟩ := hor 0 (mem_ball_self one_pos)
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := A.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- A 0-trace has boundary points. -/
theorem IsZeroTrace.boundary_nonempty (h : IsZeroTrace K W o) :
    (TopManifold.boundary 4 W).Nonempty := by
  obtain ⟨-, T, -, φ, -⟩ := h
  obtain ⟨⟨z, hz⟩⟩ := (Trace.connectedSpace_boundary_attachingMap T).toNonempty
  exact closure_nonempty_iff.1
    ⟨φ z, image_surgeredSphere_subset_closure_boundary T φ ⟨z, hz, rfl⟩⟩

/-- A 4-manifold without boundary is the 0-trace of no knot. -/
theorem not_isZeroTrace_of_boundaryless {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) 1 M]
    (oM : Manifold.Orientation (𝓡 4) M) : ¬ IsZeroTrace K M oM := fun h => by
  obtain ⟨x, hx⟩ := h.boundary_nonempty
  exact TopManifold.notMem_boundary_of_mem_source
    (chartAt (EuclideanSpace ℝ (Fin 4)) x) (mem_chart_source _ x) hx

/-- The 4-sphere is the 0-trace of no knot. -/
theorem not_isZeroTrace_sphere
    (oS : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    ¬ IsZeroTrace K (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) oS :=
  not_isZeroTrace_of_boundaryless oS

/-- `ℝ⁴` is the 0-trace of no knot. -/
theorem not_isZeroTrace_euclideanSpace :
    ¬ IsZeroTrace K (EuclideanSpace ℝ (Fin 4)) (Manifold.Orientation.euclidean 4) :=
  not_isZeroTrace_of_boundaryless _

/-- The framing counts: the trace of a tube whose parallels link the core is not `S² × D²`. -/
theorem not_homeomorph_of_sphereLinkingNumber_ne_zero (T : Knot.Tube K)
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 ≠ 0) :
    IsEmpty (Trace (attachingMap T) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc) :=
  ⟨fun φ => hT (UnknotZeroTrace.sphereLinkingNumber_eq_zero T φ)⟩

/-- **The framing counts**: a manifold with boundary that is the trace of a tube of a knot whose
parallels link it is the 0-trace of no knot. -/
theorem not_isZeroTrace_of_homeomorph_trace
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : (T.corePair 0).sphereLinkingNumber 0 1 ≠ 0) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (φ : Trace (attachingMap T) ≃ₜ W) (o : Manifold.Orientation (𝓡∂ 4) W) :
    ¬ IsZeroTrace K' W o := fun h => by
  obtain ⟨T', hlk, ⟨G⟩⟩ := h.exists_traceGluing
  have hψ : MapsTo (φ.trans G.toHomeomorph.symm) (Trace.surgeredSphere (attachingMap T))
      (Trace.surgeredSphere (attachingMap T')) := fun z hz => by
    have h1 : φ z ∈ (𝓡∂ 4).boundary W := by
      rw [← TopManifold.boundary_eq_modelBoundary]
      have hcl : IsClosed (TopManifold.boundary 4 W) := by
        rw [TopManifold.boundary_eq_modelBoundary]
        exact ((𝓡∂ 4)).isClosed_boundary (n := ∞) (by simp)
      rw [← hcl.closure_eq]
      exact image_surgeredSphere_subset_closure_boundary T φ ⟨z, hz, rfl⟩
    rw [G.boundary_eq] at h1
    obtain ⟨z', hz', e⟩ := h1
    rw [Homeomorph.trans_apply, ← e, Homeomorph.symm_apply_apply]
    exact hz'
  have h2 := natAbs_sphereLinkingNumber_eq _ hψ
  rw [hlk, Int.natAbs_zero, Int.natAbs_eq_zero] at h2
  exact hT h2

/-- A 0-trace contains an orientation-preserving smoothly embedded open ball. -/
theorem IsZeroTrace.exists_positive_ball (h : IsZeroTrace K W o) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → W,
      ContMDiffOn (𝓡 4) I ∞ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧
        ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  obtain ⟨-, T, -, φ, g, η, hg, -, hgs, -, hor⟩ := h
  refine ⟨g, fun p hp => ?_, fun p hp q hq hpq => ?_, hor⟩
  · refine (hgs p ⟨ball_subset_closedBall hp, ?_⟩).1.mono ball_subset_closedBall
    rintro ⟨x, -, rfl⟩
    exact (ne_of_lt (mem_ball_zero_iff.1 hp)) (mem_sphere_zero_iff_norm.1 x.2)
  · rw [hg ⟨p, ball_subset_closedBall hp⟩, hg ⟨q, ball_subset_closedBall hq⟩] at hpq
    exact Subtype.mk.inj (Trace.ball_injective _ (φ.injective hpq))

/-- The relation passes to oriented diffeomorphic manifolds. -/
theorem IsZeroTrace.of_diffeomorphic [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
    {o' : Manifold.Orientation I' W'} (h : IsZeroTrace K W o) (hd : o.Diffeomorphic o') :
    IsZeroTrace K W' o' := by
  obtain ⟨-, T, hT, φ, g, η, hg, hη, hgs, hηs, hor⟩ := h
  obtain ⟨F, hF⟩ := hd
  refine ⟨inferInstance, T, hT, φ.trans F.toHomeomorph, F ∘ g, F ∘ η,
    fun p => congrArg F (hg p), fun q => congrArg F (hη q),
    fun p hp => (hgs p hp).comp_diffeomorph F,
    fun q hq => (hηs q hq).comp_diffeomorph F, fun p hp => ?_⟩
  have hp' : p ∉ Subtype.val '' T.boundaryTorus 0 := by
    rintro ⟨x, -, rfl⟩
    exact (ne_of_lt (mem_ball_zero_iff.1 hp)) (mem_sphere_zero_iff_norm.1 x.2)
  exact (hF (g p)).comp (hor p hp) (F.contMDiff.mdifferentiableAt (by simp))
    (((hgs p ⟨ball_subset_closedBall hp, hp'⟩).1.contMDiffAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall)).mdifferentiableAt
        (by simp))

/-- A manifold with boundary presented by a knot with framing `0` and no dot is its 0-trace. -/
theorem isZeroTrace_of_isDottedPresentation (hne : (I.boundary W).Nonempty)
    (h : IsDottedPresentation
      (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      ∅ W o) : IsZeroTrace K W o := by
  obtain ⟨hW, T, c, ε, m, f, -, hf, -, hlk, φ, g, η, hφ, hg, -, hor, hη, -, -, hall⟩ := h
  rcases hall with ⟨hun, -, hgs, hηs⟩ | ⟨hbd, -⟩
  swap
  · rw [hbd] at hne
    exact absurd hne Set.not_nonempty_empty
  rw [compl_empty] at hf
  obtain rfl : m = 1 := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, range_eq_univ.1 hf⟩)
  have hff : (fun j => attachingMap T (f j)) = attachingMap T :=
    funext fun j => congrArg (attachingMap T) (Subsingleton.elim _ _)
  obtain rfl : f = Function.Embedding.refl (Fin 1) :=
    Function.Embedding.ext fun j => Subsingleton.elim _ _
  have hball : hollowBall (c '' (∅ : Set (Fin 1))) ε = closedBall 0 1 := by
    ext p
    simp [hollowBall]
  have hmem : ∀ x : Trace (attachingMap T),
      x ∈ Trace.hollow (attachingMap T) (c '' (∅ : Set (Fin 1))) ε := fun x p _ => by
    rw [hball]
    exact p.2
  let e : Trace (attachingMap T) ≃ₜ Trace.hollow (attachingMap T) (c '' (∅ : Set (Fin 1))) ε :=
    { toFun := fun x => ⟨x, hmem x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  let ψ := e.trans ((hφ.isEmbedding.toHomeomorph).trans
    ((Homeomorph.setCongr hun).trans (Homeomorph.Set.univ W)))
  refine ⟨hW, T, hlk 0 (notMem_empty _), ψ, g, η 0,
    fun p => hg p (e (Trace.ball (attachingMap T) p)) rfl,
    fun q => hη 0 q (e (Trace.handle (attachingMap T) 0 q)) rfl, fun p hp => ?_,
    fun q hq => hηs 0 q hq.1 ?_, fun p hp => ?_⟩
  · have h' := hgs p (hball ▸ hp.1) fun i hi => hp.2 (by
      rw [Fin.fin_one_eq_zero i] at hi
      exact hi)
    rwa [hball] at h'
  · by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hq.2 ⟨mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq.1.1) hcon.1),
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq.1.2) hcon.2)⟩
  · refine hor p (hball ▸ ball_subset_closedBall hp) (Or.inl ?_)
    rw [hball, interior_closedBall _ one_ne_zero]
    exact hp

end Kirby

end
