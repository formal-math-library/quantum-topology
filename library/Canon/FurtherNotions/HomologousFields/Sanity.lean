/-
Tests for the relation that compares vector fields off one point of each component.
-/
import Canon.EulerStructure.RelativeVectorField.Sanity
import Canon.Geometry.Manifold.Euclidean.Boundary.Sanity
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.SpinBoundary.Sanity
import Canon.FurtherNotions.HomologousFields
import Canon.Lemmas.SharedLemmasB.OutwardVectors
import Canon.Lemmas.ComparisonTheorems.HomologousFields.Annulus
import Canon.Lemmas.ComparisonTheorems.HomologousFields.AvoidedPoint
import Canon.Lemmas.ComparisonTheorems.HomologousFields.Cylinder
import Canon.Lemmas.EulerStructure.SmoothSum
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.FurtherTheory.SpinClass.SphereFields
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Tests for vector fields that are homotopic off one point of each component

* Vectors directed outside: they form a convex cone, do not depend on the chart and are not tangent
  to the boundary; on a half-space, the closed ball and a quadrant they are given by formulas.
* General facts: the homotopies are Mathlib's homotopies through maps of a class; being homotopic
  on a set and being homologous are equivalence relations on the relative vector fields; being
  homologous is decided component by component.
* Manifolds with boundary, modelled on a half-space: the relation is the one of the source, a
  vector at a boundary point being directed outwards when its first coordinate is negative.
* Compact manifolds with boundary: on the annulus `S¹ × [0, 1]` two relative vector fields that
  are not homologous, on `T² × [0, 1]` two that are.
* Closed manifolds: the circle, the two-torus, whose classes are `ℤ²`, and the 3-sphere, which has
  one class although not all of its fields are homotopic on the whole sphere.
* One point is taken out of each component: two spheres, two circles.
* The point is some point of the component, which may lie on the boundary: fields with one zero.
-/

namespace ComparisonTheorems.HomologousFields

open scoped Manifold Topology
open Set SmoothEulerStructure

section Outside

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- **Relative vector fields** as the source has them: continuous vector fields without zeros that
are directed outside the manifold at every point of its boundary. -/
theorem isRelativeVectorField_iff_isDirectedOutside [IsManifold I 1 M]
    {u : ∀ x : M, TangentSpace I x} :
    IsRelativeVectorField I u ↔ Continuous (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧
      (∀ x, u x ≠ 0) ∧ ∀ x ∈ I.boundary M, IsDirectedOutside I x (u x) :=
  and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ hx =>
    (and_iff_right hx).symm

/-- The vectors that are directed outside are those that point outward in the sense of
`Manifold.IsOutwardPointing`. -/
theorem isDirectedOutside_iff_isOutwardPointing (v : TangentSpace I x) :
    IsDirectedOutside I x v ↔ Manifold.IsOutwardPointing I x v := by
  refine and_congr_right fun _ => mem_nhdsGT_iff_exists_Ioo_subset.trans ?_
  exact exists_congr fun ε => and_congr_right fun _ =>
    ⟨fun h t ht ht' => h ⟨ht, ht'⟩, fun h t ht => h t ht.1 ht.2⟩

/-- Some vector is directed outside at every point of the boundary. -/
theorem exists_isDirectedOutside (hx : x ∈ I.boundary M) :
    ∃ v : TangentSpace I x, IsDirectedOutside I x v :=
  (Manifold.exists_isOutwardPointing hx).imp fun v => (isDirectedOutside_iff_isOutwardPointing v).2

/-- The vectors that are directed outside at a point form a convex cone, and with `v` the opposite
vector `-v` is not directed outside; in particular `0` is not. -/
theorem IsDirectedOutside.smul_add_smul {v w : TangentSpace I x} (hv : IsDirectedOutside I x v)
    (hw : IsDirectedOutside I x w) :
    (∀ a b : ℝ, 0 < a → 0 < b → IsDirectedOutside I x (a • v + b • w)) ∧
      ¬ IsDirectedOutside I x (-v) := by
  simp only [isDirectedOutside_iff_isOutwardPointing] at *
  exact ⟨fun a b ha hb => (hv.smul ha).add (hw.smul hb), hv.not_neg⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Independent of charts.**  A map with bijective differential at a boundary point, which it
carries to the boundary, carries the vectors that are directed outside to such vectors. -/
theorem IsDirectedOutside.map_mfderiv [FiniteDimensional ℝ E] {f : M → N}
    (hf : MDifferentiableAt I J f x) (hbij : Function.Bijective (mfderiv I J f x))
    (hb : f x ∈ J.boundary N) {v : TangentSpace I x} (hv : IsDirectedOutside I x v) :
    IsDirectedOutside J (f x) (mfderiv I J f x v) :=
  (isDirectedOutside_iff_isOutwardPointing _).2
    (((isDirectedOutside_iff_isOutwardPointing _).1 hv).map_mfderiv hf hbij hb)

/-- **Transverse to the boundary.**  A vector that is directed outside is not tangent to the
boundary: it is no velocity of a map into `M` from a manifold without boundary. -/
theorem IsDirectedOutside.notMem_range_mfderiv [BoundarylessManifold J N] {f : N → M} {y : N}
    (hf : MDifferentiableAt J I f y) {v : TangentSpace I (f y)} (hv : IsDirectedOutside I (f y) v) :
    v ∉ range (mfderiv J I f y) :=
  ((isDirectedOutside_iff_isOutwardPointing _).1 hv).notMem_range_mfderiv
    (BoundarylessManifold.isInteriorPoint' y) hf

end Outside

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Homotopic in a class of maps.**  Two vector fields, seen as maps `f` and `g` from the set `A`
to the tangent bundle, are homotopic on `A` exactly when they are so in Mathlib's sense, through
maps which are vector fields without zeros that point out of `M` along the boundary. -/
theorem areHomotopicOn_iff_homotopicWith {A : Set M} {u v : ∀ x : M, TangentSpace I x}
    (f g : C(A, TangentBundle I M)) (hf : ∀ y : A, f y = ⟨y, u y⟩) (hg : ∀ y : A, g y = ⟨y, v y⟩) :
    AreHomotopicOn I A u v ↔ ContinuousMap.HomotopicWith f g fun h => ∀ y : A, (h y).proj = y ∧
      (h y).snd ≠ 0 ∧ ((y : M) ∈ I.boundary M → IsDirectedOutside I (h y).proj (h y).snd) := by
  constructor
  · rintro ⟨F, hF, hF', hF''⟩
    exact ⟨{ toFun := fun p => ⟨p.2, F p.1 p.2⟩
             continuous_toFun := hF
             map_zero_left := fun y => by rw [hf, (hF'' y).1]
             map_one_left := fun y => by rw [hg, (hF'' y).2]
             prop' := fun t y => ⟨rfl, hF' t y⟩ }⟩
  · rintro ⟨G⟩
    have key : ∀ (p : TangentBundle I M) (y : M), p.proj = y →
        (⟨y, (p.snd : E)⟩ : TangentBundle I M) = p := by
      rintro ⟨x, e⟩ y rfl
      rfl
    refine ⟨fun t y => ((G (t, y)).snd : E), ?_, fun t y => ⟨(G.prop t y).2.1, fun hy => ?_⟩,
      fun y => ⟨?_, ?_⟩⟩
    · exact G.continuous.congr fun p => (key _ _ (G.prop p.1 p.2).1).symm
    · have h1 : (G (t, y)).proj = y := (G.prop t y).1
      have h2 : IsDirectedOutside I (G (t, y)).proj (G (t, y)).snd := (G.prop t y).2.2 hy
      rwa [h1] at h2
    · exact congrArg (fun p : TangentBundle I M => (p.snd : E)) ((G.apply_zero y).trans (hf y))
    · exact congrArg (fun p : TangentBundle I M => (p.snd : E)) ((G.apply_one y).trans (hg y))

/-- On every set of points, being homotopic is an equivalence relation on the relative vector
fields of `M`. -/
theorem areHomotopicOn_equivalence (A : Set M) :
    Equivalence fun u v : {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} =>
      AreHomotopicOn I A u.1 v.1 := by
  let f : {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} → C(A, TangentBundle I M) :=
    fun u => ⟨fun y => ⟨y, u.1 y⟩, u.2.1.comp continuous_subtype_val⟩
  have key := fun u v : {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} =>
    areHomotopicOn_iff_homotopicWith (u := u.1) (v := v.1) (f u) (f v) (fun _ => rfl) fun _ => rfl
  exact ⟨fun u => (key u u).2 (.refl _ fun y => ⟨rfl, u.2.2.1 y, fun hy => ⟨hy, u.2.2.2 y hy⟩⟩),
    fun h => (key _ _).2 ((key _ _).1 h).symm,
    fun h h' => (key _ _).2 (((key _ _).1 h).trans ((key _ _).1 h'))⟩

/-- **Homology classes.**  Being homologous is an equivalence relation on the relative vector
fields of `M`.  For transitivity the two homotopies may leave out different points; the point of
the first is moved to that of the second. -/
theorem areHomologous_equivalence [FiniteDimensional ℝ E] [T2Space M] :
    Equivalence fun u v : {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} =>
      AreHomologous I u.1 v.1 := by
  have key := fun A : Set M => areHomotopicOn_equivalence (I := I) A
  refine ⟨fun u z => ⟨z, mem_connectedComponent, (key _).refl u⟩, fun h z => ?_,
    fun {u v w} h h' z => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h z
    exact ⟨x, hx, (key _).symm hx'⟩
  · obtain ⟨a, ha, h1⟩ := h z
    obtain ⟨b, hb, h2⟩ := h' z
    refine ⟨b, hb, (key _).trans (y := v) ?_ h2⟩
    rw [connectedComponent_eq ha] at h1 hb ⊢
    exact h1.of_mem_connectedComponent u.2 v.2 hb

/-- Fields that are homotopic off every point, as `SmoothEulerStructure.Homologous` asks, are
homologous. -/
theorem areHomologous_of_homologous {u v : ∀ x : M, TangentSpace I x} (h : Homologous I u v) :
    AreHomologous I u v :=
  fun z => ⟨z, mem_connectedComponent, homologous_iff_areHomotopicOn.1 h z⟩

/-- A homotopy can be restricted to a smaller set of points. -/
theorem AreHomotopicOn.mono {A B : Set M} (hAB : A ⊆ B) {u v : ∀ x : M, TangentSpace I x}
    (h : AreHomotopicOn I B u v) : AreHomotopicOn I A u v := by
  obtain ⟨F, hF, hF', hF''⟩ := h
  exact ⟨fun t y => F t ⟨y, hAB y.2⟩,
    hF.comp (f := fun p : unitInterval × A => (p.1, (⟨p.2, hAB p.2.2⟩ : B))) (by fun_prop),
    fun t y => hF' t ⟨y, hAB y.2⟩, fun y => hF'' ⟨y, hAB y.2⟩⟩

/-- A homotopy joins the two vectors at each point by a path of nonzero vectors, which point
outwards at a boundary point. -/
theorem AreHomotopicOn.exists_path_at {A : Set M} {u v : ∀ x : M, TangentSpace I x}
    (h : AreHomotopicOn I A u v) {y : M} (hy : y ∈ A) :
    ∃ γ : C(unitInterval, E), (∀ t, γ t ≠ 0) ∧ γ 0 = u y ∧ γ 1 = v y ∧
      (y ∈ I.boundary M → ∀ t, IsDirectedOutside I y (γ t)) := by
  obtain ⟨F, hF, hF', hF''⟩ := h
  have h1 : Continuous (fun t : unitInterval => (⟨y, F t ⟨y, hy⟩⟩ : TangentBundle I M)) :=
    hF.comp (f := fun t : unitInterval => (t, (⟨y, hy⟩ : A))) (by fun_prop)
  rw [← continuousOn_univ, Manifold.continuousOn_tangent_const_base_iff, continuousOn_univ] at h1
  exact ⟨⟨fun t => F t ⟨y, hy⟩, h1⟩, fun t => (hF' t ⟨y, hy⟩).1, (hF'' ⟨y, hy⟩).1,
    (hF'' ⟨y, hy⟩).2, fun hb t => (hF' t ⟨y, hy⟩).2 hb⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- A homotopy restricts to an open and closed part of the manifold. -/
theorem AreHomotopicOn.comp {A : Set N} {u v : ∀ y : N, TangentSpace I y}
    (h : AreHomotopicOn I A u v) {j : M → N} (hj : IsSummand I j) {B : Set M}
    (hB : ∀ x ∈ B, j x ∈ A) : AreHomotopicOn I B (fun x => u (j x)) fun x => v (j x) := by
  obtain ⟨F, hF, hF0, hF1⟩ := areHomotopicOn_iff.1 h
  refine areHomotopicOn_iff.2 ⟨fun t x => F t (j x), hj.continuousOn_tangent_iff.1 (hF.comp (by
    have := hj.isOpenEmbedding.continuous
    fun_prop : Continuous fun p : ℝ × M => (p.1, j p.2)).continuousOn fun p hp =>
      ⟨hp.1, hB _ hp.2⟩), fun t ht x hx => ⟨(hF0 t ht _ (hB x hx)).1, fun hb =>
      hj.isOutward_iff.1 ((hF0 t ht _ (hB x hx)).2 (hj.mem_boundary_iff.2 hb))⟩,
    fun x hx => hF1 _ (hB x hx)⟩

/-- **The relation is decided component by component**: relative vector fields of a disjoint union
are homologous exactly when they are so on both parts. -/
theorem areHomologous_sum_iff [FiniteDimensional ℝ E] [T2Space M] [T2Space N]
    {u v : ∀ z : M ⊕ N, TangentSpace I z} (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) :
    AreHomologous I u v ↔ AreHomologous I (fun x : M => u (Sum.inl x)) (fun x => v (Sum.inl x)) ∧
      AreHomologous I (fun y : N => u (Sum.inr y)) fun y => v (Sum.inr y) := by
  have hu' := isRelativeVectorField_sum_iff.1 hu
  have hv' := isRelativeVectorField_sum_iff.1 hv
  exact ⟨fun h => (homologous_sum_iff.1 (h.homologous hu hv)).imp areHomologous_of_homologous
      areHomologous_of_homologous,
    fun h => areHomologous_of_homologous (homologous_sum_iff.2
      ⟨h.1.homologous hu'.1 hv'.1, h.2.homologous hu'.2 hv'.2⟩)⟩

end General

section Boundary

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- On a manifold with boundary a tangent vector is directed outside exactly when its base point
lies on the boundary and its coordinate of index `0` is negative, in the preferred chart, which
reads the manifold as the half-space `{x | 0 ≤ x 0}`. -/
theorem isDirectedOutside_iff {x : M} (v : EuclideanSpace ℝ (Fin n)) :
    IsDirectedOutside (𝓡∂ n) x v ↔ x ∈ (𝓡∂ n).boundary M ∧ v 0 < 0 :=
  (isDirectedOutside_iff_isOutwardPointing _).trans
    (Manifold.isOutwardPointing_iff_apply_zero_neg x v)

/-- On the half-space `{x | 0 ≤ x 0}` a vector `v` at `x` is directed outside exactly when `x 0 = 0`
and `v 0 < 0`. -/
theorem isDirectedOutside_halfSpace_iff (x : EuclideanHalfSpace n) (v : EuclideanSpace ℝ (Fin n)) :
    IsDirectedOutside (𝓡∂ n) x v ↔ x.1 0 = 0 ∧ v 0 < 0 := by
  rw [isDirectedOutside_iff, Manifold.euclideanHalfSpace_mem_boundary_iff]

/-- On a manifold with boundary the vectors that are directed outside are the vectors at boundary
points that leave the manifold, in the sense of `PointsOutward`. -/
theorem isDirectedOutside_iff_pointsOutward {x : M} (v : TangentSpace (𝓡∂ n) x) :
    IsDirectedOutside (𝓡∂ n) x v ↔ x ∈ (𝓡∂ n).boundary M ∧ PointsOutward (𝓡∂ n) x v :=
  and_congr_right fun hx =>
    (SharedLemmasB.OutwardVectors.isOutward_iff_neg
      (SharedLemmasB.OutwardVectors.range_halfSpace n) hx v).1.trans
    (SharedLemmasB.OutwardVectors.isOutward_iff_neg
      (SharedLemmasB.OutwardVectors.range_halfSpace n) hx v).2.symm

/-- On the half-space, seen as a subset of `ℝⁿ`, a vector is directed outside exactly when it points
outward in the sense of `CoordinateSpace.IsOutwardVector`: it is not tangent to the boundary, and a
smooth path in the half-space arrives at the point with this velocity. -/
theorem isDirectedOutside_iff_isOutwardVector {n : ℕ} (x : EuclideanHalfSpace (n + 1))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    IsDirectedOutside (𝓡∂ (n + 1)) x v ↔
      CoordinateSpace.IsOutwardVector (CoordinateSpace.halfSpace (n + 1)) (n + 1) x.1 v := by
  rw [isDirectedOutside_halfSpace_iff]
  refine ⟨fun h => (CoordinateSpace.isOutwardVector_halfSpace_succ_iff h.1).2 h.2, fun h => ?_⟩
  have hx : x.1 0 = 0 := by
    have h1 := h.1
    rwa [CoordinateSpace.manifoldBoundary_halfSpace_succ] at h1
  exact ⟨hx, (CoordinateSpace.isOutwardVector_halfSpace_succ_iff hx).1 h⟩

/-- **The closed ball.**  A tangent vector of the closed unit ball at `p` is directed outside
exactly when `p` lies on the unit sphere and the vector, seen in `ℝⁿ`, has a positive inner product
with `p`. -/
theorem isDirectedOutside_closedBall_iff (p : Manifold.ClosedBall n) (v : TangentSpace (𝓡∂ n) p) :
    IsDirectedOutside (𝓡∂ n) p v ↔ ‖p.val‖ = 1 ∧ 0 < inner ℝ (mvfderiv (𝓡∂ n)
      (Manifold.ClosedBall.val : Manifold.ClosedBall n → EuclideanSpace ℝ (Fin n)) p v) p.val := by
  rw [isDirectedOutside_iff_isOutwardPointing]
  refine ⟨fun h => ?_, fun h => (Manifold.ClosedBall.isOutwardPointing_iff_inner_pos h.1 v).2 h.2⟩
  have hp := (Manifold.ClosedBall.isBoundaryPoint_iff p).1 h.1
  exact ⟨hp, (Manifold.ClosedBall.isOutwardPointing_iff_inner_pos hp v).1 h⟩

/-- At the corner of the quadrant a vector is directed outside exactly when both of its coordinates
are negative: it has to be transverse to both sides. -/
theorem isDirectedOutside_quadrant_iff (v w : EuclideanSpace ℝ (Fin 1)) :
    IsDirectedOutside ((𝓡∂ 1).prod (𝓡∂ 1))
      ((0, 0) : ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (v, w) ↔
      v 0 < 0 ∧ w 0 < 0 := by
  have hx : (0 : EuclideanHalfSpace 1) ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) :=
    (Manifold.euclideanHalfSpace_mem_boundary_iff 0).2 rfl
  have h1 := fun u : EuclideanSpace ℝ (Fin 1) =>
    (isDirectedOutside_iff (x := (0 : EuclideanHalfSpace 1)) u).trans (and_iff_right hx)
  have h2 : ((0, 0) : ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) ∈
      ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _ := by
    rw [ModelWithCorners.boundary_prod]
    exact Or.inl ⟨mem_univ _, hx⟩
  rw [← h1 v, ← h1 w]
  simp only [IsDirectedOutside, hx, h2, true_and, IsOutward, ← Filter.eventually_and]
  refine Filter.eventually_congr (.of_forall fun t => ?_)
  rw [ModelWithCorners.range_prod, interior_prod_eq]
  exact Iff.rfl

/-- **The relation on a manifold with boundary**, as the source has it: every component `M₀` has a
point `x` and a continuous map `F` from `[0, 1] × (M₀ ∖ {x})` to the tangent bundle which starts at
`u` and ends at `v`, such that `F (t, y)` is a nonzero vector at `y` whose first coordinate is
negative when `y` lies on the boundary. -/
theorem areHomologous_halfSpace_iff [IsManifold (𝓡∂ n) 1 M]
    (u v : ∀ x : M, TangentSpace (𝓡∂ n) x) :
    AreHomologous (𝓡∂ n) u v ↔ ∀ z : M, ∃ x ∈ connectedComponent z,
      ∃ F : C(unitInterval × ↥(connectedComponent z \ {x}), TangentBundle (𝓡∂ n) M),
        ∀ y, F (0, y) = ⟨y, u y⟩ ∧ F (1, y) = ⟨y, v y⟩ ∧
          ∀ t, ∃ w : EuclideanSpace ℝ (Fin n), F (t, y) = ⟨y, w⟩ ∧ w ≠ 0 ∧
            ((y : M) ∈ (𝓡∂ n).boundary M → w 0 < 0) := by
  refine forall_congr' fun z => exists_congr fun x => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨F, hF, hF', hF''⟩
    refine ⟨⟨_, hF⟩, fun y => ⟨?_, ?_, fun t => ⟨F t y, rfl, (hF' t y).1, fun hy => ?_⟩⟩⟩
    · show (⟨y, F 0 y⟩ : TangentBundle (𝓡∂ n) M) = _
      rw [(hF'' y).1]
    · show (⟨y, F 1 y⟩ : TangentBundle (𝓡∂ n) M) = _
      rw [(hF'' y).2]
    · exact ((isDirectedOutside_iff _).1 ((hF' t y).2 hy)).2
  · rintro ⟨F, hF⟩
    choose w hw using fun y t => (hF y).2.2 t
    refine ⟨fun t y => w y t, F.continuous.congr fun p => (hw p.2 p.1).1,
      fun t y => ⟨(hw y t).2.1, fun hy => (isDirectedOutside_iff _).2 ⟨hy, (hw y t).2.2 hy⟩⟩,
      fun y => ⟨?_, ?_⟩⟩
    · exact congrArg (fun p : TangentBundle (𝓡∂ n) M => (p.snd : EuclideanSpace ℝ (Fin n)))
        ((hw y 0).1.symm.trans (hF y).1)
    · exact congrArg (fun p : TangentBundle (𝓡∂ n) M => (p.snd : EuclideanSpace ℝ (Fin n)))
        ((hw y 1).1.symm.trans (hF y).2.1)

/-- On the half-plane `{x | 0 ≤ x 0}` let `v` be a constant field that points outwards.  The
constant field `w` is homologous to `v` exactly when it points outwards too; that the two vectors
are joined by a path of nonzero vectors is not enough. -/
theorem areHomologous_halfPlane_const_iff {v w : EuclideanSpace ℝ (Fin 2)} (hv : v 0 < 0) :
    AreHomologous (𝓡∂ 2) (fun _ : EuclideanHalfSpace 2 => v) (fun _ => w) ↔ w 0 < 0 := by
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := h 0
    -- a boundary point other than `x`
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), y ≠ x := by
      let y : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩
      have hy : y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
        (Manifold.euclideanHalfSpace_mem_boundary_iff y).2 (by simp [y])
      by_cases h : y = x
      · refine ⟨0, (Manifold.euclideanHalfSpace_mem_boundary_iff 0).2 rfl, fun h' => ?_⟩
        have h1 : y.1 1 = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) (h.trans h'.symm)
        simp [y] at h1
      · exact ⟨y, hy, h⟩
    obtain ⟨γ, -, -, h1, hout⟩ := hx.exists_path_at (y := y)
      ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hyx⟩
    have := ((isDirectedOutside_iff _).1 (hout hy 1)).2
    rwa [h1] at this
  · intro hw z
    have hc : ∀ t : unitInterval, ((1 - (t : ℝ)) • v + (t : ℝ) • w) 0 < 0 := by
      intro t
      show (1 - (t : ℝ)) * v 0 + t * w 0 < 0
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [t.2.2]
    refine ⟨z, mem_connectedComponent, fun t _ => (1 - (t : ℝ)) • v + (t : ℝ) • w, ?_,
      fun t y => ⟨fun h0 => ?_, fun hy => (isDirectedOutside_iff _).2 ⟨hy, hc t⟩⟩,
      fun y => ⟨?_, ?_⟩⟩
    · rw [← continuousOn_univ]
      exact Manifold.continuousOn_tangent_modelSpace_iff.2
        ⟨(continuous_subtype_val.comp continuous_snd).continuousOn, by fun_prop⟩
    · have h1 : (1 - (t : ℝ)) • v + (t : ℝ) • w = 0 := h0
      have h2 := hc t
      rw [h1] at h2
      exact lt_irrefl _ h2
    · show (1 - ((0 : unitInterval) : ℝ)) • v + ((0 : unitInterval) : ℝ) • w = v
      simp
    · show (1 - ((1 : unitInterval) : ℝ)) • v + ((1 : unitInterval) : ℝ) • w = w
      simp

end Boundary

section Cylinders

open Manifold Manifold.FlatTorus

/-- **Two relative vector fields of the annulus that are not homologous.**  On the compact surface
`S¹ × [0, 1]` the field `w + (2 t - 1) ∂/∂t`, where `w` is the unit field of the circle, points out
at both ends, and so does `-w + (2 t - 1) ∂/∂t`.  Whatever point is taken out, a segment from one
end to the other is left, and no homotopy joins the two fields along it. -/
theorem not_areHomologous_annulus :
    ¬ AreHomologous ((𝓡 1).prod (𝓡∂ 1)) (cylinderField (torusFrame (0 : Fin 1)))
      (cylinderField fun p => -torusFrame (0 : Fin 1) p) := fun h => by
  obtain ⟨x, -, hx⟩ := h (0, 0)
  have hne : ∃ q : FlatTorus 1, q ≠ x.1 := by
    by_contra hall
    push Not at hall
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 ((hall (proj 0)).trans
      (hall (proj (EuclideanSpace.single 0 (1 / 2 : ℝ)))).symm) 0
    have h1 : (1 / 2 : ℝ) = n := by simpa using hn
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  obtain ⟨q, hq⟩ := hne
  have hc : PreconnectedSpace (FlatTorus 1) :=
    (proj_surjective.pathConnectedSpace continuous_proj).connectedSpace.toPreconnectedSpace
  refine not_areHomotopicOn_annulus (A := connectedComponent (0, 0) \ {x}) (q := q)
    (fun t => ⟨?_, fun e => hq (congrArg Prod.fst e)⟩) hx
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- **Two relative vector fields that are homologous, on a compact three-manifold with boundary.**
On `T² × [0, 1]` let `w` be the unit field along the first circle of the torus.  The relative
vector fields `w + (2 t - 1) ∂/∂t` and `-w + (2 t - 1) ∂/∂t` are homologous. -/
theorem areHomologous_thickTorus :
    AreHomologous ((𝓡 2).prod (𝓡∂ 1)) (cylinderField (torusFrame (0 : Fin 2)))
      (cylinderField fun q => -torusFrame (0 : Fin 2) q) :=
  fun z => ⟨z, mem_connectedComponent, areHomotopicOn_thickTorus.mono (subset_univ _)⟩

end Cylinders

section Circle

/-- On the circle a left-invariant vector field is not homotopic to its opposite on any set that
has a point: in a line no path of nonzero vectors joins a vector to its opposite. -/
theorem not_areHomotopicOn_circle_neg {A : Set Circle} (hA : A.Nonempty)
    (v : GroupLieAlgebra (𝓡 1) Circle) :
    ¬ AreHomotopicOn (𝓡 1) A (mulInvariantVectorField v) (mulInvariantVectorField (-v)) := by
  intro h
  obtain ⟨y, hy⟩ := hA
  obtain ⟨γ, hne, h0, h1, -⟩ := h.exists_path_at hy
  rw [Manifold.mulInvariantVectorField_neg, ← h0] at h1
  have hc : Continuous fun t => γ t 0 := by fun_prop
  have h2 : γ 1 0 = -γ 0 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h1
  obtain ⟨t, ht⟩ : ∃ t, γ t 0 = 0 := by
    rcases le_total (γ 0 0) 0 with h3 | h3
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h3⟩ ⟨1, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨1, by linarith⟩ ⟨0, h3⟩
  refine hne t (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact ht

/-- On the circle a left-invariant vector field is not homologous to its opposite. -/
theorem not_areHomologous_circle_neg (v : GroupLieAlgebra (𝓡 1) Circle) :
    ¬ AreHomologous (𝓡 1) (mulInvariantVectorField v) (mulInvariantVectorField (-v)) := fun h => by
  obtain ⟨x, -, hx⟩ := h 1
  refine not_areHomotopicOn_circle_neg (A := connectedComponent 1 \ {x}) ⟨-x, ?_, fun h => ?_⟩ v hx
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · have h1 : -(x : ℂ) = x := congrArg (fun z : Circle => (z : ℂ)) h
    exact x.coe_ne_zero (by linear_combination (-1 / 2 : ℂ) * h1)

/-- **Every component counts.**  On the disjoint union of two circles, a field that is changed to
its opposite on the second circle only is not homologous to the field before the change. -/
theorem not_areHomologous_twoCircles (v : GroupLieAlgebra (𝓡 1) Circle) :
    ¬ AreHomologous (𝓡 1) (sumField (mulInvariantVectorField v) (mulInvariantVectorField v))
      (sumField (mulInvariantVectorField v) (mulInvariantVectorField (-v))) := fun h => by
  obtain ⟨x, -, hx⟩ := h (Sum.inr 1)
  have hr : IsSummand (𝓡 1) (Sum.inr : Circle → Circle ⊕ Circle) := .inr
  have hy : ∃ y : Circle, Sum.inr y ≠ x := by
    by_contra hall
    push Not at hall
    have h1 := Sum.inr_injective ((hall 1).trans (hall (-1)).symm)
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    norm_num at h2
  obtain ⟨y, hy⟩ := hy
  refine not_areHomotopicOn_circle_neg (A := {y | Sum.inr y ≠ x}) ⟨y, hy⟩ v
    (hx.comp (B := {y | Sum.inr y ≠ x}) hr fun y hy => ⟨?_, hy⟩)
  rw [← hr.isOpenEmbedding.image_connectedComponent hr.isClosed_range,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_image_of_mem _ trivial

end Circle

section Torus

/-- **The distinguished class of the torus `S¹ × S¹`.**  The unit field along the circles `x × S¹`
is homologous to its opposite, and to the unit field along the circles `S¹ × x`. -/
theorem areHomologous_torus :
    AreHomologous ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusSecond)
        (mulInvariantVectorField (-torusSecond)) ∧
      AreHomologous ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusSecond)
        (mulInvariantVectorField torusFirst) :=
  ⟨areHomologous_of_homologous homologous_torusSecond_neg,
    areHomologous_of_homologous homologous_torusSecond_torusFirst⟩

end Torus

section FlatTorus

open Manifold

/-- Two winding fields of the two-torus are homologous exactly when they have the same winding
numbers. -/
theorem areHomologous_windingField_iff (n m : Fin 2 → ℤ) :
    AreHomologous (𝓡 2) (windingField n) (windingField m) ↔ n = m :=
  ⟨fun h => eq_of_homologous_windingField (h.homologous (isRelativeVectorField_windingField n)
    (isRelativeVectorField_windingField m)), fun h => h ▸ areHomologous_of_homologous
      (.of_isRelativeVectorField (isRelativeVectorField_windingField n))⟩

/-- **The classes of the two-torus are `H₁(T²) = ℤ²`.**  Every relative vector field of the torus
is homologous to the winding field of exactly one pair of integers. -/
theorem existsUnique_areHomologous_windingField {u : (q : FlatTorus 2) → TangentSpace (𝓡 2) q}
    (hu : IsRelativeVectorField (𝓡 2) u) :
    ∃! n : Fin 2 → ℤ, AreHomologous (𝓡 2) u (windingField n) := by
  obtain ⟨n, hn⟩ := exists_homologous_windingField hu
  exact ⟨n, areHomologous_of_homologous hn, fun m hm => eq_of_homologous_windingField
    ((hm.homologous hu (isRelativeVectorField_windingField m)).symm.trans hn)⟩

end FlatTorus

section SphereThree

open Metric

/-- **The 3-sphere has one class**, as `H₁(S³) = 0` asks: any two relative vector fields of it are
homologous. -/
theorem areHomologous_sphereThree
    {u v : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v) :
    AreHomologous (𝓡 3) u v :=
  areHomologous_of_homologous (Manifold.homologous_sphere_three hu hv)

/-- **A point has to be taken out.**  On the 3-sphere of unit quaternions the fields `x ↦ x i` and
`x ↦ i x` are homologous but not homotopic on the whole sphere: a homotopy would make the Hopf map
homotopic to a constant. -/
theorem not_areHomotopicOn_univ_hopfField :
    ¬ AreHomotopicOn (𝓡 3) univ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold.quatFrame x (EuclideanSpace.single 0 1)) hopfField := fun h => by
  obtain ⟨F, hF, hF0, h01⟩ := areHomotopicOn_iff.1 h
  exact not_homotopic_coeffMap_hopfField (homotopic_coeffMap hF
    (fun t ht x => (hF0 t ht x (mem_univ x)).1) (fun x => (h01 x (mem_univ x)).1)
    fun x => (h01 x (mem_univ x)).2)

/-- **A point is taken out of each component.**  On the disjoint union of two 3-spheres take the
field `x ↦ x i` on both and the field `x ↦ i x` on both.  They are homologous, but they are not
homotopic on the complement of any one point of the whole manifold. -/
theorem areHomologous_twoSpheres :
    AreHomologous (𝓡 3)
        (sumField (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Manifold.quatFrame x (EuclideanSpace.single 0 1))
          fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Manifold.quatFrame x (EuclideanSpace.single 0 1)) (sumField hopfField hopfField) ∧
      ∀ x, ¬ AreHomotopicOn (𝓡 3) {x}ᶜ
        (sumField (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Manifold.quatFrame x (EuclideanSpace.single 0 1))
          fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Manifold.quatFrame x (EuclideanSpace.single 0 1)) (sumField hopfField hopfField) := by
  have h1 := Manifold.homologous_sphere_three Manifold3.isRelativeVectorField_quatFrame_single
    isRelativeVectorField_hopfField
  refine ⟨areHomologous_of_homologous (homologous_sum_iff.2 ⟨h1, h1⟩), ?_⟩
  rintro (x | x) h
  · exact not_areHomotopicOn_univ_hopfField (h.comp .inr fun y _ => by simp)
  · exact not_areHomotopicOn_univ_hopfField (h.comp .inl fun y _ => by simp)

end SphereThree

section OneZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space the radial field `x ↦ x` is homotopic to itself exactly on the sets that do
not contain its zero. -/
theorem areHomotopicOn_radial_iff {A : Set E} :
    AreHomotopicOn 𝓘(ℝ, E) A (fun x : E => x) (fun x : E => x) ↔ (0 : E) ∉ A := by
  refine ⟨fun h h0 => ?_, fun h => ⟨fun _ y => (y : E), ?_,
    fun t y => ⟨fun h0 => h ?_, fun hy => ?_⟩, fun y => ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨γ, hne, h1, -⟩ := h.exists_path_at h0
    exact hne 0 h1
  · rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_modelSpace_iff.2
        ⟨(continuous_subtype_val.comp continuous_snd).continuousOn,
          (continuous_subtype_val.comp continuous_snd).continuousOn⟩
  · exact (show (y : E) = 0 from h0) ▸ y.2
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty _)

/-- **Some point of the component, not every one.**  The radial field, which is no relative vector
field since it has a zero, stands in the relation to itself: take out its zero.  Off every other
point it is not homotopic to itself, so `SmoothEulerStructure.Homologous` does not hold. -/
theorem areHomologous_radial [Nontrivial E] :
    AreHomologous 𝓘(ℝ, E) (fun x : E => x) (fun x : E => x) ∧
      ¬ Homologous 𝓘(ℝ, E) (fun x : E => x) (fun x : E => x) := by
  have hu : ∀ z : E, connectedComponent z = univ := fun z =>
    PreconnectedSpace.connectedComponent_eq_univ z
  refine ⟨fun z => ⟨0, by rw [hu]; trivial, areHomotopicOn_radial_iff.2 fun h => h.2 rfl⟩,
    fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact areHomotopicOn_radial_iff.1 (homologous_iff_areHomotopicOn.1 h x)
    ⟨by rw [hu]; trivial, hx.symm⟩

/-- **The point may lie on the boundary.**  On the half-line `[0, ∞)` the field `x ↦ x` has its
only zero at the end point, and off this point it is homotopic to itself. -/
theorem areHomologous_halfLine :
    AreHomologous (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 => x.1) fun x => x.1 := by
  intro z
  refine ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, fun _ y => y.1.1, ?_,
    fun t y => ?_, fun y => ⟨rfl, rfl⟩⟩
  · rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨(continuous_subtype_val.comp continuous_snd).continuousOn,
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).continuousOn⟩
  · have h0 : y.1.1 0 ≠ 0 := fun h => y.2.2 (Subtype.ext (PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact h))
    exact ⟨fun h => h0 (congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h),
      fun hy => absurd ((Manifold.euclideanHalfSpace_mem_boundary_iff y.1).1 hy) h0⟩

end OneZero

end ComparisonTheorems.HomologousFields
