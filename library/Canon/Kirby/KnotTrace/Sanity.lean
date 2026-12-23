/-
Tests for knot traces with integer framing.
-/
import Canon.Kirby.KnotTrace
import Canon.Kirby.ZeroTrace.Sanity
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.LensFourSign
import Canon.Lemmas.Kirby.TraceBoundarySurgery
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Manifold.OrientedBoundary.Sanity

/-!
# Tests for `Kirby.IsKnotTrace`

* The case of framing zero is the 0-trace.
* Every knot has a trace for every integer.
* The framing counts: a manifold is the trace for at most one absolute value of the framing, so
  `S² × D²` is an `n`-trace only for `n = 0`.
* The oriented boundary of an `n`-trace is surgery with framing `n`, so the sign of the framing
  counts: the `4`-trace of the great circle is not its `(-4)`-trace.
* A trace is compact and connected, and it has boundary.
* A manifold diffeomorphic to a trace, orientations matching, is the trace.
* A manifold with boundary presented by the framed knot with no dot is the trace with that framing.
-/

noncomputable section

namespace Kirby

open scoped Manifold ContDiff
open Metric Set Topology Module

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {o : Manifold.Orientation (𝓡∂ 4) W}

/-- Framing zero gives the 0-trace. -/
theorem isKnotTrace_zero_iff : IsKnotTrace K 0 W o ↔ IsZeroTrace K W o := isKnotTrace_iff

/-- **Example.**  Every knot has an `n`-trace for every integer `n`. -/
theorem exists_isKnotTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (n : ℤ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsKnotTrace K n W o := by
  obtain ⟨T, -, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K fun _ => n
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  have := isManifold_roundedGluing T
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance,
    IsManifold.of_le (n := ∞) (by simp), o, isKnotTrace_iff.2 ⟨inferInstance, T, hlk 0,
    roundedTraceHomeomorph T, roundedBall T, roundedHandle T 0, fun p => rfl, fun q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1
      (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp.2), fun q hq => ?_, ho⟩⟩
  refine isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h => hq.2 ?_
  exact ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

/-- A trace is the gluing of the ball and a handle along a tube with that framing. -/
theorem IsKnotTrace.exists_traceGluing {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : IsKnotTrace K n W o) :
    ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = n ∧
      Nonempty (TraceGluing T W) := by
  obtain ⟨-, T, hlk, φ, g, η, hg, hη, hgd, hηd, -⟩ := isKnotTrace_iff.1 h
  exact ⟨T, hlk, ⟨⟨φ, g, η, hg, hη, hgd, hηd⟩⟩⟩

/-- **The framing counts**: the absolute value of the framing is determined by the manifold,
whatever the knot and the orientation. -/
theorem IsKnotTrace.natAbs_eq {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o o' : Manifold.Orientation (𝓡∂ 4) W}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℤ}
    (h : IsKnotTrace K n W o) (h' : IsKnotTrace K' m W o') : n.natAbs = m.natAbs := by
  have := h.1
  obtain ⟨T, hT, ⟨G⟩⟩ := h.exists_traceGluing
  obtain ⟨T', hT', ⟨G'⟩⟩ := h'.exists_traceGluing
  rw [← hT, ← hT']
  refine natAbs_sphereLinkingNumber_eq (G.toHomeomorph.trans G'.toHomeomorph.symm) fun z hz => ?_
  have h1 : G.toHomeomorph z ∈ (𝓡∂ 4).boundary W := by
    rw [G.boundary_eq]
    exact ⟨z, hz, rfl⟩
  rw [G'.boundary_eq] at h1
  obtain ⟨z', hz', e⟩ := h1
  rw [Homeomorph.trans_apply, ← e, Homeomorph.symm_apply_apply]
  exact hz'

/-- **Non-example.**  A 0-trace of some knot is the `(-1)`-trace of no knot. -/
theorem not_isKnotTrace_neg_one_of_isZeroTrace :
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) 1 W] (o o' : Manifold.Orientation (𝓡∂ 4) W)
      (K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsZeroTrace K W o → ¬ IsKnotTrace K' (-1) W o' := fun W _ _ _ o o' K K' h h' =>
  absurd ((isKnotTrace_zero_iff.2 h).natAbs_eq h') (by decide)

/-- A knot trace is compact, connected, Hausdorff and non-empty. -/
theorem IsKnotTrace.compact_connected (h : IsKnotTrace K n W o) :
    IsManifold (𝓡∂ 4) ∞ W ∧ CompactSpace W ∧ ConnectedSpace W ∧ T2Space W ∧ Nonempty W := by
  obtain ⟨hW, T, -, φ, -⟩ := isKnotTrace_iff.1 h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact ⟨hW, φ.compactSpace, φ.surjective.connectedSpace φ.continuous, φ.t2Space,
    ⟨φ (Trace.ball _ ⟨0, mem_closedBall_self zero_le_one⟩)⟩⟩

/-- **The relation is one up to oriented diffeomorphism**: a manifold diffeomorphic to a trace,
orientations matching, is the trace. -/
theorem IsKnotTrace.of_diffeomorphic (h : IsKnotTrace K n W o) {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    [IsManifold (𝓡∂ 4) 1 W'] {o' : Manifold.Orientation (𝓡∂ 4) W'} (F : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W')
    (hF : o.Preserves o' F) : IsKnotTrace K n W' o' := by
  obtain ⟨hW, T, hlk, φ, g, η, hg, hη, hgd, hηd, hor⟩ := isKnotTrace_iff.1 h
  refine isKnotTrace_iff.2 ⟨‹_›, T, hlk, φ.trans F.toHomeomorph, F ∘ g, F ∘ η,
    fun p => congrArg F (hg p), fun q => congrArg F (hη q),
    fun p hp => (hgd p hp).comp_diffeomorph F, fun q hq => (hηd q hq).comp_diffeomorph F,
    fun p hp => (hF (g p)).comp (hor p hp) (F.contMDiff.mdifferentiableAt (by simp)) ?_⟩
  refine ((hgd p ⟨ball_subset_closedBall hp, fun hq => ?_⟩).1.mdifferentiableWithinAt
    (by simp)).mdifferentiableAt (closedBall_mem_nhds_of_mem hp)
  obtain ⟨x, -, hx⟩ := hq
  exact absurd (hx ▸ mem_sphere_zero_iff_norm.1 x.2) (mem_ball_zero_iff.1 hp).ne

/-- A knot trace has boundary points. -/
theorem IsKnotTrace.boundary_nonempty (h : IsKnotTrace K n W o) :
    (TopManifold.boundary 4 W).Nonempty := by
  obtain ⟨-, T, -, φ, -⟩ := isKnotTrace_iff.1 h
  obtain ⟨⟨z, hz⟩⟩ := (Trace.connectedSpace_boundary_attachingMap T).toNonempty
  exact closure_nonempty_iff.1
    ⟨φ z, image_surgeredSphere_subset_closure_boundary T φ ⟨z, hz, rfl⟩⟩

/-- A manifold with boundary presented by a knot with framing `n` and no dot is its `n`-trace. -/
theorem isKnotTrace_of_isDottedPresentation (hne : ((𝓡∂ 4).boundary W).Nonempty)
    (h : IsDottedPresentation
      (⟨K, fun _ => n⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      ∅ W o) : IsKnotTrace K n W o := by
  obtain ⟨hW, T, c, ε, m, f, -, hf, -, hlk, φ, g, η, hφ, hg, -, hor, hη, -, -, hall⟩ := h
  rcases hall with ⟨hun, -, hgs, hηs⟩ | ⟨hbd, -⟩
  swap
  · rw [hbd] at hne
    exact absurd hne Set.not_nonempty_empty
  rw [compl_empty] at hf
  obtain rfl : m = 1 := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, range_eq_univ.1 hf⟩)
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
  refine isKnotTrace_iff.2 ⟨hW, T, hlk 0 (notMem_empty _), ψ, g, η 0,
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

/-- The boundary of an `n`-trace of `K`, outward normal first, is the result of surgery on `K`
with framing `n`. -/
theorem exists_boundary_isSurgery :
    ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℤ)
      (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W), IsKnotTrace K n W o →
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 4 W
    haveI : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.isManifold_boundary 4 W
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧ IsSurgery ⟨K, fun _ => n⟩ ((𝓡∂ 4).boundary W) oM := by
  intro K n W _ _ _ o h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  exact IsTwoHandlebody.exists_isBoundary_isSurgery
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W) h

/-- **The sign of the framing counts**: the `4`-trace of the great circle is not, with the same
orientation, its `(-4)`-trace. -/
theorem not_isKnotTrace_neg_four_of_four :
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) 1 W] (o : Manifold.Orientation (𝓡∂ 4) W),
      IsKnotTrace Knot.SphereTube.greatCircle 4 W o →
        ¬ IsKnotTrace Knot.SphereTube.greatCircle (-4) W o := by
  intro W _ _ _ o h h'
  have := h.1
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  obtain ⟨oM, hM, hs⟩ := exists_boundary_isSurgery _ _ W o h
  obtain ⟨oM', hM', hs'⟩ := exists_boundary_isSurgery _ _ W o h'
  obtain rfl : oM' = oM := Manifold.Orientation.IsBoundary.unique hM' hM
  have : IsManifold (𝓡 3) 1 ((𝓡∂ 4).boundary W) := IsManifold.of_le (n := ∞) (by simp)
  exact not_isSurgery_four_of_isSurgery_neg_four hs' hs

/-- **Example.**  The rounded gluing of the tube of the great circle that twists `k` times is a
`k`-trace of the great circle, for one of its orientations. -/
theorem exists_isKnotTrace_greatCircle_tube (k : ℤ) :
    letI T := Knot.SphereTube.tube k
    haveI : IsManifold (𝓡∂ 4) 1 (roundedGluing T).Space :=
      haveI := isManifold_roundedGluing T
      IsManifold.of_le (n := ∞) (by simp)
    ∃ o, IsKnotTrace Knot.SphereTube.greatCircle k (roundedGluing T).Space o := by
  have := isManifold_roundedGluing (Knot.SphereTube.tube k)
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall (Knot.SphereTube.tube k)
  exact ⟨o, isKnotTrace_iff.2 ⟨inferInstance, _,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube k,
    roundedTraceHomeomorph _, roundedBall _, roundedHandle _ 0, fun p => rfl, fun q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall _ hp.1
      (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp.2),
    fun q hq => isLocalDiffeomorphWithinAt_roundedHandle _ 0 hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ho⟩⟩

end Kirby

end
