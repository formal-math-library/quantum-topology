import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Invariance of dimension and of the boundary

Consequences of invariance of domain (`Brouwer.isOpen_image_of_injOn`) for finite-dimensional real
normed spaces and for topological manifolds with corners modelled on them.

## Vector spaces

* `Brouwer.isOpenEmbedding_of_injective_of_finrank_eq`: a continuous injective map between spaces
  of the same finite dimension is an open embedding.
* `Brouwer.finrank_le_of_continuousOn_injOn`: a nonempty open subset of `E` admits a continuous
  injective map to `F` only if `dim E ≤ dim F`.
* `Brouwer.finrank_eq_of_homeomorph`, `Brouwer.eq_of_homeomorph_euclideanSpace`: invariance of
  dimension.

## Manifolds with corners

No smoothness is assumed, and the coordinate systems are arbitrary open partial homeomorphisms to
the model space.

* `Brouwer.finrank_eq_of_mem_source`: the dimension of a manifold is well defined.
* `Brouwer.isInteriorPoint_iff_of_mem_source`, `Brouwer.isBoundaryPoint_iff_of_mem_source`:
  whether a point is an interior or a boundary point can be read in any coordinate system.
* `Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph`: the interior points are exactly the
  points with a neighbourhood homeomorphic to an open subset of the model vector space.
* `Brouwer.isOpen_manifoldInterior`, `Brouwer.isClosed_manifoldBoundary`.
* `Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding`, `Brouwer.image_boundary_of_homeomorph`: open
  embeddings and homeomorphisms respect the boundary.
* `Brouwer.halfSpace_coord_eq_zero_iff`, `Brouwer.halfSpace_coord_ne_zero_of_mem_source`,
  `Brouwer.isBoundaryPoint_halfSpace_iff`, `Brouwer.isBoundaryPoint_halfSpace_iff_not_exists`,
  `Brouwer.not_exists_openPartialHomeomorph_halfSpace`: the half-space model; the boundary points
  of a manifold with boundary are the points sent to the bounding hyperplane by some, or any,
  coordinate system, and they are the points without a Euclidean neighbourhood.
-/

open Set Metric Filter Topology Module
open scoped Manifold

namespace Brouwer

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous injective map between real normed spaces of the same finite dimension is an open
embedding. -/
theorem isOpenEmbedding_of_injective_of_finrank_eq (h : finrank ℝ E = finrank ℝ F) {f : E → F}
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj fun _ hU =>
    isOpen_image_of_injOn_of_finrank_eq h hU hf.continuousOn hinj.injOn

/-- A continuous injective map between real normed spaces of the same finite dimension sends
interior points to interior points. -/
theorem mem_interior_image_of_injOn (h : finrank ℝ E = finrank ℝ F) {s : Set E} {f : E → F}
    (hf : ContinuousOn f s) (hinj : InjOn f s) {p : E} (hp : p ∈ interior s) :
    f p ∈ interior (f '' s) :=
  interior_maximal (image_mono interior_subset)
    (isOpen_image_of_injOn_of_finrank_eq h isOpen_interior (hf.mono interior_subset)
      (hinj.mono interior_subset)) (mem_image_of_mem f hp)

/-- **Invariance of dimension**: if a nonempty open subset of `E` admits a continuous injective
map to `F`, then the dimension of `E` is at most the dimension of `F`. -/
theorem finrank_le_of_continuousOn_injOn {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    {f : E → F} (hf : ContinuousOn f U) (hinj : InjOn f U) : finrank ℝ E ≤ finrank ℝ F := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ι, hι⟩ : ∃ ι : F →ₗ[ℝ] E, Function.Injective ι := by
    apply Module.Free.exists_linearMap_injective_of_lift_rank_lt
    rw [← finrank_eq_rank ℝ F, ← finrank_eq_rank ℝ E, Cardinal.lift_natCast,
      Cardinal.lift_natCast, Nat.cast_lt]
    exact hlt
  have hιc : Continuous ι := ι.continuous_of_finiteDimensional
  have hopen : IsOpen ((fun x => ι (f x)) '' U) :=
    isOpen_image_of_injOn_of_finrank_eq rfl hU (hιc.comp_continuousOn hf) fun x hx x' hx' hxx' =>
      hinj hx hx' (hι hxx')
  have hsub : (fun x => ι (f x)) '' U ⊆ (LinearMap.range ι : Set E) := by
    rintro _ ⟨x, -, rfl⟩
    exact LinearMap.mem_range_self ι (f x)
  have htop : LinearMap.range ι = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    obtain ⟨x, hx⟩ := hne
    exact ⟨ι (f x), interior_maximal hsub hopen (mem_image_of_mem _ hx)⟩
  have h1 : finrank ℝ (LinearMap.range ι) = finrank ℝ F := LinearMap.finrank_range_of_inj hι
  rw [htop, finrank_top] at h1
  exact hlt.not_ge h1.le

/-- **Invariance of dimension**: homeomorphic nonempty open subsets of finite-dimensional real
normed spaces live in spaces of the same dimension. -/
theorem finrank_eq_of_homeomorph {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hne : U.Nonempty) (φ : U ≃ₜ V) : finrank ℝ E = finrank ℝ F := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hVne : V.Nonempty := ⟨φ ⟨x₀, hx₀⟩, (φ ⟨x₀, hx₀⟩).2⟩
  refine le_antisymm ?_ ?_
  · refine finrank_le_of_continuousOn_injOn (f := fun x => if hx : x ∈ U then (φ ⟨x, hx⟩ : F)
      else 0) hU ⟨x₀, hx₀⟩ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict (fun x => if hx : x ∈ U then (φ ⟨x, hx⟩ : F) else 0) =
          fun x : U => (φ x : F) := by
        ext x
        simp [Set.domRestrict, x.2]
      rw [this]
      exact continuous_subtype_val.comp φ.continuous
    · intro x hx x' hx' hxx'
      simp only [hx, hx', dif_pos] at hxx'
      simpa using φ.injective (Subtype.ext hxx')
  · refine finrank_le_of_continuousOn_injOn (f := fun y => if hy : y ∈ V then (φ.symm ⟨y, hy⟩ : E)
      else 0) hV hVne ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have : V.domRestrict (fun y => if hy : y ∈ V then (φ.symm ⟨y, hy⟩ : E) else 0) =
          fun y : V => (φ.symm y : E) := by
        ext y
        simp [Set.domRestrict, y.2]
      rw [this]
      exact continuous_subtype_val.comp φ.symm.continuous
    · intro y hy y' hy' hyy'
      simp only [hy, hy', dif_pos] at hyy'
      simpa using φ.symm.injective (Subtype.ext hyy')

/-- Euclidean spaces of different dimensions are not homeomorphic. -/
theorem eq_of_homeomorph_euclideanSpace {m n : ℕ}
    (φ : EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin n)) : m = n := by
  have h := finrank_eq_of_homeomorph isOpen_univ isOpen_univ univ_nonempty
    ((Homeomorph.Set.univ _).trans (φ.trans (Homeomorph.Set.univ _).symm))
  simpa using h

end VectorSpace

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {M : Type*} [TopologicalSpace M]

/-- If a point has a coordinate system with values in a model space with corners in `E` and
another one with values in a model space with corners in `F`, then `dim E ≤ dim F`. -/
theorem finrank_le_of_mem_source (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph M H') {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : finrank ℝ E ≤ finrank ℝ F := by
  set s : Set E := interior (range I) ∩ I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source) with hs
  have hso : IsOpen s :=
    isOpen_interior.inter ((e.isOpen_inter_preimage_symm e'.open_source).preimage I.continuous_symm)
  have hne : s.Nonempty := by
    have hmem : I (e x) ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (mem_range_self _)
    have hnhds : I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source) ∈ 𝓝 (I (e x)) := by
      refine ((e.isOpen_inter_preimage_symm e'.open_source).preimage I.continuous_symm).mem_nhds ?_
      refine ⟨?_, ?_⟩
      · rw [I.left_inv]
        exact e.map_source hx
      · rw [mem_preimage, I.left_inv, e.left_inv hx]
        exact hx'
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.mp hmem _ hnhds
    exact ⟨q, hq2, hq1⟩
  refine finrank_le_of_continuousOn_injOn (f := fun q => J (e' (e.symm (I.symm q)))) hso hne ?_ ?_
  · exact J.continuous.comp_continuousOn (e'.continuousOn.comp
      (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun q hq => hq.2.1)
      fun q hq => hq.2.2)
  · intro q hq q' hq' hqq'
    have h2 := e'.injOn hq.2.2 hq'.2.2 (J.injective hqq')
    have h3 := e.symm.injOn hq.2.1 hq'.2.1 h2
    have h4 := congrArg I h3
    rwa [I.right_inv (interior_subset hq.1), I.right_inv (interior_subset hq'.1)] at h4

/-- **The dimension of a topological manifold with corners is well defined**: if a point has a
coordinate system with values in a model space with corners in `E` and another one with values in
a model space with corners in `F`, then `E` and `F` have the same dimension. -/
theorem finrank_eq_of_mem_source (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph M H') {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : finrank ℝ E = finrank ℝ F :=
  le_antisymm (finrank_le_of_mem_source I J e e' hx hx') (finrank_le_of_mem_source J I e' e hx' hx)

/-- A nonempty space is not at the same time a manifold with boundary of dimension `m` and one of
dimension `n ≠ m`: it cannot be charted over the half-spaces of both dimensions. -/
theorem eq_of_chartedSpace_halfSpace {m n : ℕ} [NeZero m] [NeZero n] [Nonempty M]
    [ChartedSpace (EuclideanHalfSpace m) M] [ChartedSpace (EuclideanHalfSpace n) M] : m = n := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := finrank_eq_of_mem_source (𝓡∂ m) (𝓡∂ n) (chartAt (EuclideanHalfSpace m) x)
    (chartAt (EuclideanHalfSpace n) x) (mem_chart_source _ x) (mem_chart_source _ x)
  simpa using h

/-- A nonempty space is not at the same time a manifold of dimension `m` and one of dimension
`n ≠ m`: it cannot be charted over the Euclidean spaces of both dimensions. -/
theorem eq_of_chartedSpace_euclideanSpace {m n : ℕ} [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    m = n := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := finrank_eq_of_mem_source (𝓡 m) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin m)) x)
    (chartAt (EuclideanSpace ℝ (Fin n)) x) (mem_chart_source _ x) (mem_chart_source _ x)
  simpa using h

end Dimension

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- Two local coordinate systems around a point `x`, with values in model spaces `H` and `H'` with
corners in the same finite-dimensional real vector space: if the first sends `x` to an interior
point of the range of its model, so does the second. The coordinate systems are arbitrary open
partial homeomorphisms; no atlas and no smoothness are involved. -/
theorem mem_interior_range_of_mem_interior_range (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E H') (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph M H')
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h : I (e x) ∈ interior (range I)) :
    J (e' x) ∈ interior (range J) := by
  set s : Set E := interior (range I) ∩ I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' e'.source) with hs
  have hso : IsOpen s :=
    isOpen_interior.inter ((e.isOpen_inter_preimage_symm e'.open_source).preimage I.continuous_symm)
  have hφc : ContinuousOn (fun q => J (e' (e.symm (I.symm q)))) s := by
    refine J.continuous.comp_continuousOn (e'.continuousOn.comp
      (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun q hq => hq.2.1)
      fun q hq => hq.2.2)
  have hφi : InjOn (fun q => J (e' (e.symm (I.symm q)))) s := by
    intro q hq q' hq' hqq'
    have h2 := e'.injOn hq.2.2 hq'.2.2 (J.injective hqq')
    have h3 := e.symm.injOn hq.2.1 hq'.2.1 h2
    have h4 := congrArg I h3
    rwa [I.right_inv (interior_subset hq.1), I.right_inv (interior_subset hq'.1)] at h4
  have hp : I (e x) ∈ s := by
    refine ⟨h, ?_, ?_⟩
    · rw [I.left_inv]
      exact e.map_source hx
    · rw [mem_preimage, I.left_inv, e.left_inv hx]
      exact hx'
  have hsub : (fun q => J (e' (e.symm (I.symm q)))) '' s ⊆ range J := by
    rintro _ ⟨q, -, rfl⟩
    exact mem_range_self _
  have hmem := interior_maximal hsub (isOpen_image_of_injOn_of_finrank_eq rfl hso hφc hφi)
    (mem_image_of_mem _ hp)
  simpa only [I.left_inv, e.left_inv hx] using hmem

variable [ChartedSpace H M]

/-- **Interior points do not depend on the chart**, for topological manifolds with corners of
finite dimension: a point `x` is an interior point if and only if some, or any, open partial
homeomorphism `e` to the model space defined at `x` sends it to the interior of the range of the
model. -/
theorem isInteriorPoint_iff_of_mem_source (I : ModelWithCorners ℝ E H)
    (e : OpenPartialHomeomorph M H) {x : M} (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ I (e x) ∈ interior (range I) := by
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply]
  exact ⟨mem_interior_range_of_mem_interior_range I I _ e (mem_chart_source H x) hx,
    mem_interior_range_of_mem_interior_range I I e _ hx (mem_chart_source H x)⟩

/-- **Boundary points do not depend on the chart**, for topological manifolds with corners of
finite dimension: a point `x` is a boundary point if and only if some, or any, open partial
homeomorphism `e` to the model space defined at `x` sends it to the frontier of the range of the
model. -/
theorem isBoundaryPoint_iff_of_mem_source (I : ModelWithCorners ℝ E H)
    (e : OpenPartialHomeomorph M H) {x : M} (hx : x ∈ e.source) :
    I.IsBoundaryPoint x ↔ I (e x) ∈ frontier (range I) := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_iff_of_mem_source I e hx,
    ← closure_sdiff_interior, I.isClosed_range.closure_eq, Set.mem_sdiff]
  exact ⟨fun h => ⟨mem_range_self _, h⟩, fun h => h.2⟩

/-- A point of a topological manifold with corners of finite dimension is an interior point if and
only if it has a neighbourhood homeomorphic to an open subset of the model vector space. In
particular the interior and the boundary do not depend on the atlas. -/
theorem isInteriorPoint_iff_exists_openPartialHomeomorph (I : ModelWithCorners ℝ E H) (x : M) :
    I.IsInteriorPoint x ↔ ∃ e : OpenPartialHomeomorph M E, x ∈ e.source := by
  constructor
  · intro h
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply] at h
    set c := chartAt H x with hc
    refine ⟨{ toFun := fun y => I (c y)
              invFun := fun q => c.symm (I.symm q)
              source := c.source ∩ (fun y => I (c y)) ⁻¹' interior (range I)
              target := interior (range I) ∩ I.symm ⁻¹' c.target
              map_source' := fun y hy => ⟨hy.2, by
                rw [mem_preimage, I.left_inv]; exact c.map_source hy.1⟩
              map_target' := fun q hq => ⟨c.map_target hq.2, by
                rw [mem_preimage, c.right_inv hq.2, I.right_inv (interior_subset hq.1)]
                exact hq.1⟩
              left_inv' := fun y hy => by rw [I.left_inv, c.left_inv hy.1]
              right_inv' := fun q hq => by
                rw [c.right_inv hq.2, I.right_inv (interior_subset hq.1)]
              open_source := (I.continuous.comp_continuousOn c.continuousOn).isOpen_inter_preimage
                c.open_source isOpen_interior
              open_target := isOpen_interior.inter (c.open_target.preimage I.continuous_symm)
              continuousOn_toFun := (I.continuous.comp_continuousOn c.continuousOn).mono
                inter_subset_left
              continuousOn_invFun := c.continuousOn_symm.comp I.continuous_symm.continuousOn
                fun q hq => hq.2 }, mem_chart_source H x, h⟩
  · rintro ⟨e, hx⟩
    have h := mem_interior_range_of_mem_interior_range 𝓘(ℝ, E) I e (chartAt H x) hx
      (mem_chart_source H x) (by simp)
    rwa [ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply]

/-- The interior of a topological manifold with corners of finite dimension is open. -/
theorem isOpen_manifoldInterior (I : ModelWithCorners ℝ E H) : IsOpen (I.interior M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨e, hxe⟩ := (isInteriorPoint_iff_exists_openPartialHomeomorph I x).mp hx
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  exact (isInteriorPoint_iff_exists_openPartialHomeomorph I y).mpr ⟨e, hy⟩

/-- The boundary of a topological manifold with corners of finite dimension is closed. -/
theorem isClosed_manifoldBoundary (I : ModelWithCorners ℝ E H) : IsClosed (I.boundary M) := by
  rw [← I.compl_interior, isClosed_compl_iff]
  exact isOpen_manifoldInterior I

variable [ChartedSpace H' N]

/-- An open embedding between topological manifolds with corners of the same finite dimension,
possibly with different model spaces, preserves and reflects interior points. -/
theorem isInteriorPoint_iff_of_isOpenEmbedding (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E H') {f : M → N} (hf : IsOpenEmbedding f) (x : M) :
    J.IsInteriorPoint (f x) ↔ I.IsInteriorPoint x := by
  have : Nonempty M := ⟨x⟩
  rw [isInteriorPoint_iff_exists_openPartialHomeomorph,
    isInteriorPoint_iff_exists_openPartialHomeomorph]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨(hf.toOpenPartialHomeomorph f).trans e, by simpa using he⟩
  · rintro ⟨e, he⟩
    refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, hf.toOpenPartialHomeomorph_left_inv]
    exact he

/-- An open embedding between topological manifolds with corners of the same finite dimension
preserves and reflects boundary points. -/
theorem isBoundaryPoint_iff_of_isOpenEmbedding (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E H') {f : M → N} (hf : IsOpenEmbedding f) (x : M) :
    J.IsBoundaryPoint (f x) ↔ I.IsBoundaryPoint x := by
  rw [J.isBoundaryPoint_iff_not_isInteriorPoint, I.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_of_isOpenEmbedding I J hf]

/-- A homeomorphism between topological manifolds with corners of the same finite dimension maps
the interior onto the interior. -/
theorem image_interior_of_homeomorph (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E H')
    (φ : M ≃ₜ N) : φ '' I.interior M = J.interior N := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (isInteriorPoint_iff_of_isOpenEmbedding I J φ.isOpenEmbedding x).mpr hx
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    apply (isInteriorPoint_iff_of_isOpenEmbedding I J φ.isOpenEmbedding (φ.symm y)).mp
    rw [φ.apply_symm_apply]
    exact hy

/-- A homeomorphism between topological manifolds with corners of the same finite dimension maps
the boundary onto the boundary. -/
theorem image_boundary_of_homeomorph (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E H')
    (φ : M ≃ₜ N) : φ '' I.boundary M = J.boundary N := by
  rw [← I.compl_interior, ← J.compl_interior, image_compl_eq φ.bijective,
    image_interior_of_homeomorph I J φ]

end Manifold

section HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A point with a neighbourhood homeomorphic to an open subset of Euclidean space is not sent to
the bounding hyperplane by any coordinate system with values in the half-space of the same
dimension. -/
theorem halfSpace_coord_pos_of_mem_source
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (Ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hΦ : x ∈ Φ.source)
    (hΨ : x ∈ Ψ.source) : 0 < (Ψ x).1 0 := by
  have h := mem_interior_range_of_mem_interior_range (𝓡 n) (𝓡∂ n) Φ Ψ hΦ hΨ (by simp)
  rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h

/-- A point with a neighbourhood homeomorphic to an open subset of Euclidean space is not sent to
the bounding hyperplane by any coordinate system with values in the half-space of the same
dimension. -/
theorem halfSpace_coord_ne_zero_of_mem_source
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (Ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hΦ : x ∈ Φ.source)
    (hΨ : x ∈ Ψ.source) : (Ψ x).1 0 ≠ 0 :=
  (halfSpace_coord_pos_of_mem_source Φ Ψ hΦ hΨ).ne'

/-- **Boundary points do not depend on the coordinate system**: if one coordinate system with
values in the half-space sends a point to the bounding hyperplane, so does any other. -/
theorem halfSpace_coord_eq_zero_iff (Φ Ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M}
    (hΦ : x ∈ Φ.source) (hΨ : x ∈ Ψ.source) : (Φ x).1 0 = 0 ↔ (Ψ x).1 0 = 0 := by
  have key : ∀ (Φ Ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n)), x ∈ Φ.source →
      x ∈ Ψ.source → (Ψ x).1 0 = 0 → (Φ x).1 0 = 0 := by
    intro Φ Ψ hΦ hΨ h0
    by_contra hne
    have hpos : 0 < (Φ x).1 0 := lt_of_le_of_ne (Φ x).2 (Ne.symm hne)
    have h := mem_interior_range_of_mem_interior_range (𝓡∂ n) (𝓡∂ n) Φ Ψ hΦ hΨ
      (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact (ne_of_gt h) h0
  exact ⟨key Ψ Φ hΨ hΦ, key Φ Ψ hΦ hΨ⟩

/-- A point of the bounding hyperplane of the closed half-space has no neighbourhood, in the
half-space, that is homeomorphic to an open subset of Euclidean space of the same dimension. -/
theorem not_exists_openPartialHomeomorph_halfSpace {x : EuclideanHalfSpace n} (hx : x.1 0 = 0) :
    ¬ ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source := by
  rintro ⟨e, he⟩
  exact halfSpace_coord_ne_zero_of_mem_source e (OpenPartialHomeomorph.refl _) he (mem_univ x) hx

/-- The closed half-space is not homeomorphic to Euclidean space of the same dimension. -/
theorem not_nonempty_homeomorph_halfSpace :
    ¬ Nonempty (EuclideanHalfSpace n ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  rintro ⟨φ⟩
  refine not_exists_openPartialHomeomorph_halfSpace (x := ⟨0, by simp⟩) rfl
    ⟨φ.toOpenPartialHomeomorph, mem_univ _⟩

variable [ChartedSpace (EuclideanHalfSpace n) M]

/-- In a topological manifold with boundary, a point is a boundary point if and only if some, or
any, coordinate system with values in the half-space sends it to the bounding hyperplane. -/
theorem isBoundaryPoint_halfSpace_iff (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M}
    (hx : x ∈ e.source) : (𝓡∂ n).IsBoundaryPoint x ↔ (e x).1 0 = 0 := by
  rw [isBoundaryPoint_iff_of_mem_source (𝓡∂ n) e hx,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
  exact eq_comm

/-- In a topological manifold with boundary, the boundary points are exactly the points without
a neighbourhood homeomorphic to an open subset of Euclidean space. -/
theorem isBoundaryPoint_halfSpace_iff_not_exists (x : M) :
    (𝓡∂ n).IsBoundaryPoint x ↔
      ¬ ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  rw [(𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_exists_openPartialHomeomorph]

end HalfSpace

end Brouwer
