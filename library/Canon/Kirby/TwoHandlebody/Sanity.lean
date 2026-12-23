/-
Tests for 2-handlebodies.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Kirby.KnotTrace.Sanity
import Canon.Kirby.ZeroTrace.Sanity
import Canon.Kirby.Dotted.Witnesses.ClosedBall
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.LensFourSign
import Canon.Lemmas.Kirby.RoundedTraceBoundary
import Canon.Lemmas.Kirby.TraceBoundarySurgery

/-!
# Tests for `Kirby.IsTwoHandlebody`

* For one component of framing `0` it is the relation `Kirby.IsZeroTrace`; so `S² × D²` is the
  2-handlebody of the great circle with framing `0`, and manifolds without boundary are
  2-handlebodies of no knot with this framing.
* For one component with framing `k` it is the relation `Kirby.IsKnotTrace`; so every knot with
  every framing has a 2-handlebody.
* The framing counts and the orientation counts.
* The sign of the framing is the usual one: with framing `4` the great circle gives a boundary
  which is, outward normal first, `L(4, 1)` with the orientation opposite to that of the sphere,
  and never with that of the sphere; with framing `1` it gives the complex projective plane without
  a ball, with the complex orientation, with framing `-1` the same with the opposite orientation.
* Every framed link, with any number of components, has a 2-handlebody; and the framing of each
  component counts: changing the second of the two framings `1`, `1` of the Hopf link changes the
  2-handlebody.
* The closed 4-ball is the 2-handlebody of the link without components, with its standard
  orientation, and `ℝ⁴` is the 2-handlebody of no link.
* A 2-handlebody is compact, connected, Hausdorff and of dimension 4, and a smoothly embedded
  open ball carries its orientation.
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

/-- With one component the data are those of the 0-trace. -/
theorem isTwoHandlebodyData_one (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) :
    IsTwoHandlebodyData o T φ g η ↔ IsZeroTraceData o T φ g (η 0) := by
  have hU : (⋃ i : Fin 1, (Subtype.val '' T.boundaryTorus i : Set (EuclideanSpace ℝ (Fin 4)))) =
      Subtype.val '' T.boundaryTorus 0 := by
    ext x
    simp [Fin.exists_fin_one]
  unfold IsTwoHandlebodyData IsZeroTraceData
  rw [hU]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2 0, h3, h4 0, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, Fin.forall_fin_one.2 h2, h3, Fin.forall_fin_one.2 h4, h5⟩

/-- For a knot with framing `0` the 2-handlebody is the 0-trace. -/
theorem isTwoHandlebody_zero_iff :
    IsTwoHandlebody
        (⟨K, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        W o ↔
      IsZeroTrace K W o := by
  constructor
  · rintro ⟨hW, T, hT, φ, g, η, h⟩
    exact ⟨hW, T, hT 0, φ, g, η 0, (isTwoHandlebodyData_one T φ g η).1 h⟩
  · rintro ⟨hW, T, hT, φ, g, η, h⟩
    exact ⟨hW, T, Fin.forall_fin_one.2 hT, φ, g, fun _ => η,
      (isTwoHandlebodyData_one T φ g fun _ => η).2 h⟩

/-- For a knot with framing `k` the 2-handlebody is the `k`-trace. -/
theorem isTwoHandlebody_one_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (k : ℤ) :
    IsTwoHandlebody
        (⟨K, fun _ => k⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        W o ↔
      IsKnotTrace K k W o :=
  Iff.rfl

/-- **Example.**  Every knot with every framing has a 2-handlebody. -/
theorem exists_isTwoHandlebody_one
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℤ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsTwoHandlebody
        (⟨K, fun _ => k⟩ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        W o := by
  obtain ⟨W, i₁, i₂, i₃, o, h⟩ := exists_isKnotTrace K k
  exact ⟨W, i₁, i₂, i₃, o, (isTwoHandlebody_one_iff k).2 h⟩

/-- **Example.**  `S² × D²` is the 2-handlebody of the great circle with framing `0`, with one of
its orientations. -/
theorem exists_isTwoHandlebody_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc),
      IsTwoHandlebody
        (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc) o := by
  obtain ⟨o, ho⟩ := exists_isZeroTrace_greatCircle
  exact ⟨o, isTwoHandlebody_zero_iff.2 ho⟩

/-- **The framing counts**: `S² × D²` is not the 2-handlebody of the great circle with a framing
other than `0`. -/
theorem not_isTwoHandlebody_greatCircle_of_ne_zero {k : ℤ} (hk : k ≠ 0)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc)) :
    ¬ IsTwoHandlebody
      (⟨Knot.SphereTube.greatCircle, fun _ => k⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × UnknotZeroTrace.Disc) o := by
  rintro ⟨-, T, hT, φ, -⟩
  have h0 := hT 0
  rw [UnknotZeroTrace.sphereLinkingNumber_eq_zero T φ] at h0
  exact hk h0.symm

/-- **The orientation counts**: the standard data serve one orientation and not the other. -/
theorem isTwoHandlebodyData_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) UnknotZeroTrace.Space,
      IsTwoHandlebodyData o (Knot.SphereTube.tube 0) UnknotZeroTrace.traceHomeomorph
          UnknotZeroTrace.ballMap (fun _ => UnknotZeroTrace.handleMap) ∧
        ¬ IsTwoHandlebodyData (-o) (Knot.SphereTube.tube 0) UnknotZeroTrace.traceHomeomorph
          UnknotZeroTrace.ballMap (fun _ => UnknotZeroTrace.handleMap) := by
  obtain ⟨o, h, h'⟩ := isZeroTraceData_greatCircle
  exact ⟨o, (isTwoHandlebodyData_one _ _ _ _).2 h,
    fun h'' => h' ((isTwoHandlebodyData_one _ _ _ _).1 h'')⟩

/-- **The handles are glued smoothly**: the standard data followed by a map that is not smooth
inside the handle are data for no orientation. -/
theorem not_isTwoHandlebodyData_twist
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) UnknotZeroTrace.Space) :
    ¬ IsTwoHandlebodyData o (Knot.SphereTube.tube 0)
      (UnknotZeroTrace.traceHomeomorph.trans UnknotZeroTrace.twist) UnknotZeroTrace.ballMap
      (fun _ => UnknotZeroTrace.twist ∘ UnknotZeroTrace.handleMap) :=
  fun h => not_isZeroTraceData_twist o ((isTwoHandlebodyData_one _ _ _ _).1 h)

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A 2-handlebody is a smooth compact Hausdorff manifold of dimension 4. -/
theorem IsTwoHandlebody.compact_finrank (h : IsTwoHandlebody L W o) :
    IsManifold I ∞ W ∧ CompactSpace W ∧ T2Space W ∧ finrank ℝ E = 4 := by
  obtain ⟨hW, T, -, φ, g, η, -, -, -, -, hor⟩ := h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  obtain ⟨A, -, -⟩ := hor 0 (mem_ball_self one_pos)
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := A.finrank_eq
  exact ⟨hW, φ.compactSpace, φ.t2Space, by rw [← h1, finrank_euclideanSpace_fin]⟩

/-- A 2-handlebody is connected and not empty. -/
theorem IsTwoHandlebody.connected (h : IsTwoHandlebody L W o) :
    ConnectedSpace W ∧ Nonempty W := by
  obtain ⟨-, T, -, φ, -⟩ := h
  exact ⟨φ.surjective.connectedSpace φ.continuous,
    ⟨φ (Trace.ball _ ⟨0, mem_closedBall_self zero_le_one⟩)⟩⟩

/-- The interior of the 0-handle is a smoothly embedded open ball on which the orientation is that
of `ℝ⁴`. -/
theorem IsTwoHandlebody.exists_positive_ball (h : IsTwoHandlebody L W o) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → W,
      ContMDiffOn (𝓡 4) I ∞ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧
        ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  obtain ⟨-, T, -, φ, g, η, hg, -, hgs, -, hor⟩ := h
  refine ⟨g, fun p hp => ?_, fun p hp q hq hpq => ?_, hor⟩
  · refine (hgs p ⟨ball_subset_closedBall hp, ?_⟩).1.mono ball_subset_closedBall
    rw [mem_iUnion]
    rintro ⟨i, x, -, rfl⟩
    exact (ne_of_lt (mem_ball_zero_iff.1 hp)) (mem_sphere_zero_iff_norm.1 x.2)
  · rw [hg ⟨p, ball_subset_closedBall hp⟩, hg ⟨q, ball_subset_closedBall hq⟩] at hpq
    exact Subtype.mk.inj (Trace.ball_injective _ (φ.injective hpq))

/-- `ℝ⁴` is the 2-handlebody of no link, with whatever number of components. -/
theorem not_isTwoHandlebody_euclideanSpace :
    ¬ IsTwoHandlebody L (EuclideanSpace ℝ (Fin 4)) (Manifold.Orientation.euclidean 4) := by
  intro h
  have := h.compact_finrank.2.1
  exact not_compactSpace_iff.2 inferInstance this

/-- **Example.**  No components gives the ball: the closed 4-ball with its standard orientation
is the 2-handlebody of the framed link without components. -/
theorem isTwoHandlebody_closedBall
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsTwoHandlebody L (Manifold.ClosedBall 4) (Manifold.ClosedBall.orientation 4) := by
  let T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨inferInstance, T, fun i => i.elim0, Trace.emptyHomeomorph (attachingMap T),
    Manifold.ClosedBall.ofEuclidean, fun i => i.elim0, fun p => ?_, fun i => i.elim0,
    fun p hp => Manifold.ClosedBall.isLocalDiffeomorphWithinAt_ofEuclidean
      (mem_closedBall_zero_iff.1 hp.1),
    fun i => i.elim0,
    fun p hp => Manifold.ClosedBall.preservesAt_ofEuclidean (mem_ball_zero_iff.1 hp)⟩
  exact (Manifold.ClosedBall.ext (y := p) (Manifold.ClosedBall.val_ofEuclidean
    (mem_closedBall_zero_iff.1 p.2))).trans
      (Trace.emptyHomeomorph_ball (attachingMap T) p).symm

/-- **Example.**  The handlebody exists for every framed link, whatever the number of its
components and whatever the framings. -/
theorem exists_isTwoHandlebody {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W),
      IsTwoHandlebody L W o := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨_, inferInstance, inferInstance, inferInstance, _, isTwoHandlebody_closedBall L⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨T, -, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance,
    IsManifold.of_le (n := ∞) (by simp), o, inferInstance, T, hlk, roundedTraceHomeomorph T,
    roundedBall T, roundedHandle T, fun p => rfl, fun i q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2, fun i q hq => ?_, ho⟩
  exact isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
    ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

/-- **The framing of every component counts**: a 2-handlebody of the Hopf link with framings
`1`, `1` is, with no orientation, a 2-handlebody of the Hopf link with framings `1`, `2`.  The linking matrix
is singular in the first case and not in the second, and the boundaries tell them apart. -/
theorem exists_isTwoHandlebody_hopf_not_reframe :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W),
      (∃ o : Manifold.Orientation (𝓡∂ 4) W, IsTwoHandlebody
        (⟨complexHopf, ![1, 1]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) W o) ∧
      ∀ o : Manifold.Orientation (𝓡∂ 4) W, ¬ IsTwoHandlebody
        (⟨complexHopf, ![1, 2]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) W o := by
  obtain ⟨T, -, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq complexHopf ![1, 1]
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance,
    IsManifold.of_le (n := ∞) (by simp),
    ⟨o, inferInstance, T, hlk, roundedTraceHomeomorph T,
      roundedBall T, roundedHandle T, fun p => rfl, fun i q => rfl,
      fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2,
      fun i q hq => isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ho⟩, ?_⟩
  rintro o' ⟨-, T', hT', φ, -⟩
  have hdet := det_linkingMatrix_eq_zero_iff_of_homeomorph_rounded T T' φ
  rw [funext hlk, funext hT'] at hdet
  simp [Matrix.det_fin_two, Knot.Link.linkingMatrix, sphereLinkingNumber_complexHopf,
    sphereLinkingNumber_complexHopf'] at hdet

/-! ### The sign of the framing -/

section Sign

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The oriented boundary of the 2-handlebody of a framed knot, outward normal first, is surgery
on the framed knot. -/
theorem exists_boundary_isSurgery_of_isTwoHandlebody :
    ∀ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W), IsTwoHandlebody L W o →
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 4 W
    haveI : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.isManifold_boundary 4 W
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧ IsSurgery L ((𝓡∂ 4).boundary W) oM := by
  intro L W _ _ _ o h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  exact IsTwoHandlebody.exists_isBoundary_isSurgery
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W) h

/-- **The sign of the framing**: the boundary of the 2-handlebody of the great circle with framing
`4` has no homeomorphism onto `L(4, 1)`, the quotient of the 3-sphere by the fourth roots of
unity, that is somewhere differentiable and carries the boundary orientation to the one of the
sphere. -/
theorem not_preservesAt_lens_of_isTwoHandlebody_four :
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W),
      IsTwoHandlebody (⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) W o →
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 4 W
    haveI : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.isManifold_boundary 4 W
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧
      ∀ (f : (𝓡∂ 4).boundary W ≃ₜ SphereQuotient Quaternion.quarterSubgroup)
        (x : (𝓡∂ 4).boundary W), MDifferentiableAt (𝓡 3) (𝓡 3) f x →
          ¬ oM.PreservesAt (SphereQuotient.orientation Quaternion.quarterSubgroup) f x := by
  intro W _ _ _ o h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  obtain ⟨oM, hM, hs⟩ := exists_boundary_isSurgery_of_isTwoHandlebody _ W o h
  exact ⟨oM, hM, not_preservesAt_quarter_of_isSurgery_four hs⟩

/-- The same boundary is `L(4, 1)` with the orientation opposite to that of the sphere. -/
theorem exists_preservesAt_lens_neg_of_isTwoHandlebody_four :
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W),
      IsTwoHandlebody (⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) W o →
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 4 W
    haveI : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
      Manifold.BoundaryChart.isManifold_boundary 4 W
    ∃ oM : Manifold.Orientation (𝓡 3) ((𝓡∂ 4).boundary W),
      oM.IsBoundary Subtype.val o ∧
      ∃ (f : (𝓡∂ 4).boundary W ≃ₜ SphereQuotient Quaternion.quarterSubgroup)
        (x : (𝓡∂ 4).boundary W), MDifferentiableAt (𝓡 3) (𝓡 3) f x ∧
          oM.PreservesAt (-SphereQuotient.orientation Quaternion.quarterSubgroup) f x := by
  intro W _ _ _ o h
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  obtain ⟨oM, hM, hs⟩ := exists_boundary_isSurgery_of_isTwoHandlebody _ W o h
  obtain ⟨f, U, hU, ⟨x, hx⟩, hsm, hor⟩ :=
    hs.exists_homeomorph_contMDiffOn_preservesAt isSurgery_four_quarter_neg
  exact ⟨oM, hM, f, x, (hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp), hor x hx⟩

open DottedProjectivePlane in
/-- **Example.**  The 2-handlebody of the great circle with framing `1` is the complex projective
plane without a ball, with its complex orientation; with framing `-1` it is the same with the
opposite orientation: the manifold is closedly embedded in the plane, the rest is a closed ball
meeting it in the boundary sphere of that ball, and the embedding keeps orientation on the
0-handle. -/
theorem exists_isTwoHandlebody_projectivePlane (s : Bool) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) 1 W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (F : W → ProjectivePlane)
      (ψ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → ProjectivePlane),
      IsTwoHandlebody (⟨Knot.SphereTube.greatCircle, fun _ => sgn s⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) W o ∧
      IsClosedEmbedding F ∧ IsClosedEmbedding ψ ∧ range F ∪ range ψ = univ ∧
      range F ∩ range ψ = ψ '' {p | ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1} ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt o g p ∧
        (Manifold.Orientation.euclidean 4).PreservesAt (sideOrientation s) (F ∘ g) p := by
  let T := Knot.SphereTube.tube (sgn s)
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  let e : Trace (att s) ≃ₜ (roundedGluing T).Space := roundedTraceHomeomorph T
  have : CompactSpace (Trace (att s)) := ⟨by
    rw [← (Trace.surjective_mk (att s)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  have := e.compactSpace
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance,
    IsManifold.of_le (n := ∞) (by simp), o, roundedBall T, traceMap s ∘ e.symm,
    fun p => ProjectivePlane.chartInv 2 (radial p),
    ⟨inferInstance, T, Fin.forall_fin_one.2
        (Knot.SphereTube.sphereLinkingNumber_corePair_tube (sgn s)), roundedTraceHomeomorph T,
      roundedBall T, roundedHandle T, fun p => rfl, fun i q => rfl,
      fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2,
      fun i q hq => isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ho⟩,
    ((continuous_traceMap s).comp e.symm.continuous).isClosedEmbedding
      ((traceMap_injective s).comp e.symm.injective),
    ((ProjectivePlane.continuous_chartInv 2).comp
      (continuous_radial.comp continuous_subtype_val)).isClosedEmbedding
      ((chartInv_injective 2).comp (radial_injective.comp Subtype.val_injective)),
    ?_, ?_, fun p hp => ⟨ho p hp, ?_⟩⟩
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk p
    by_cases h : ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ≤ ‖v.1 0‖ ^ 2 ∨
        (‖v.1 0‖ ^ 2 ≤ ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ∧ ‖v.1 2‖ ≤ ‖v.1 1‖)
    · obtain ⟨x, hx⟩ := exists_traceMap_eq s v h
      exact Or.inl ⟨e x, (congrArg (traceMap s) (e.symm_apply_apply x)).trans hx⟩
    · push Not at h
      obtain ⟨y, hy, hyp⟩ := exists_gauge_le_one v h.1.le (h.2 h.1.le).le
      obtain ⟨x, hx, rfl⟩ := exists_radial_eq y
      exact Or.inr ⟨⟨x, mem_closedBall_zero_iff.2 (hx.trans_le hy)⟩, hyp⟩
  · ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      refine ⟨y, ?_, hy⟩
      rw [mem_ofPred_eq, ← gauge_radial]
      exact (mem_boundary_of_traceMap_eq s
        ((gauge_radial _).trans_le (mem_closedBall_zero_iff.1 y.2)) hy.symm).2
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := exists_traceMap_eq_of_gauge s (y := radial y) ((gauge_radial _).trans hy)
      exact ⟨⟨e x, (congrArg (traceMap s) (e.symm_apply_apply x)).trans hx⟩, y, rfl⟩
  · refine (preservesAt_ballMap s p).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    show ballMap s q = traceMap s (e.symm (roundedBall T q))
    rw [show roundedBall T q = e (Trace.ball (att s) ⟨q, ball_subset_closedBall hq⟩) from rfl,
      e.symm_apply_apply]
    rfl

end Sign

end Kirby

end
