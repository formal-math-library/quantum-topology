import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace Manifold.BoundaryChartChange

open scoped Manifold ContDiff

open Manifold Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The vector `-e₁` of the chart at `x₀`, read in the preferred chart at a boundary point `y`,
has negative first coordinate: it points out of `M`. -/
theorem tangentCoordChange_neg_single_zero_neg {x₀ y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x₀).source) (hb : y ∈ (𝓡∂ n).boundary M) :
    tangentCoordChange (𝓡∂ n) x₀ y y (-EuclideanSpace.single 0 1) 0 < 0 := by
  rw [map_neg, PiLp.neg_apply, neg_lt_zero]
  exact tangentCoordChange_single_zero_pos hy (mem_chart_source _ y) hb

/-- The set of outward vectors at a boundary point, in the preferred chart, is convex: it is an
open half-space. -/
theorem convex_outward :
    Convex ℝ {v : EuclideanSpace ℝ (Fin n) | v 0 < 0} :=
  convex_halfSpace_lt (f := fun v : EuclideanSpace ℝ (Fin n) => v 0)
    ⟨fun a b => rfl, fun c a => by simp⟩ 0

end Manifold.BoundaryChartChange

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff Bundle

open Manifold Set Bundle Manifold.BoundaryChartChange

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

variable (M) in
/-- The tangent vectors at `y` that point out of `M` when `y` is a boundary point: read in the
preferred chart at `y`, their first coordinate is negative. At an interior point every vector is
allowed. -/
def outwardSet (y : M) : Set (TangentSpace (𝓡∂ n) y) :=
  ({v : EuclideanSpace ℝ (Fin n) | y ∈ (𝓡∂ n).boundary M → v 0 < 0} :
    Set (EuclideanSpace ℝ (Fin n)))

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- At every point the allowed vectors form a convex set: an open half-space at a boundary
point, the whole space at an interior point. -/
theorem convex_outwardSet (y : M) : Convex ℝ (outwardSet (n := n) M y) := by
  by_cases hb : y ∈ (𝓡∂ n).boundary M
  · have h : outwardSet (n := n) M y = {v : EuclideanSpace ℝ (Fin n) | v 0 < 0} := by
      ext v; simp [outwardSet, hb]
    rw [h]; exact convex_outward
  · have h : outwardSet (n := n) M y = univ :=
      eq_univ_of_forall fun _ hb' => absurd hb' hb
    rw [h]; exact convex_univ

variable (n) in
/-- The local outward field of the chart at `x₀`: the vector `-e₁` of that chart, read in the
preferred chart at each point. -/
noncomputable def localOutward (x₀ : M) (y : M) : TangentSpace (𝓡∂ n) y :=
  tangentCoordChange (𝓡∂ n) x₀ y y (-EuclideanSpace.single 0 1)

/-- Read in the chart at `x₀`, the local outward field of that chart is the constant `-e₁` on the
chart's source. -/
theorem trivializationAt_localOutward {x₀ y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x₀).source) :
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x₀
      ⟨y, localOutward n x₀ y⟩).2 = -EuclideanSpace.single 0 1 := by
  change tangentCoordChange (𝓡∂ n) y x₀ y (localOutward n x₀ y) = _
  rw [localOutward, tangentCoordChange_comp (w := x₀) ⟨⟨by rwa [extChartAt_source],
      by rw [extChartAt_source]; exact mem_chart_source _ y⟩, by rwa [extChartAt_source]⟩,
    tangentCoordChange_self (by rwa [extChartAt_source])]

/-- The local outward field of the chart at `x₀` is smooth on the chart's source. -/
theorem contMDiffOn_localOutward (x₀ : M) :
    ContMDiffOn (𝓡∂ n) ((𝓡∂ n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (localOutward n x₀ y))
      (chartAt (EuclideanHalfSpace n) x₀).source := by
  intro y hy
  have hmem : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n))
      x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [Bundle.Trivialization.contMDiffWithinAt_section _ hmem]
  refine (contMDiffWithinAt_const (c := -EuclideanSpace.single 0 1)).congr
    (fun z hz => trivializationAt_localOutward hz) (trivializationAt_localOutward hy)

/-- The local outward field of the chart at `x₀` is outward at every boundary point of the
chart's source. -/
theorem localOutward_mem_outwardSet {x₀ y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x₀).source) :
    localOutward n x₀ y ∈ outwardSet (n := n) M y :=
  fun hb => tangentCoordChange_neg_single_zero_neg hy hb

variable (M) in
/-- P7, step 1: on a Hausdorff σ-compact manifold modelled on `𝓡∂ n`, there is a smooth vector
field that points out of `M` at every boundary point. -/
theorem exists_outwardField [T2Space M] [SigmaCompactSpace M] :
    ∃ N : ContMDiffSection (𝓡∂ n) (EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞)
        (TangentSpace (𝓡∂ n) : M → Type),
      ∀ y ∈ (𝓡∂ n).boundary M, (show EuclideanSpace ℝ (Fin n) from N y) 0 < 0 := by
  obtain ⟨N, hN⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ n)
    (TangentSpace (𝓡∂ n) : M → Type) (outwardSet (n := n) M) convex_outwardSet
    fun x₀ => ⟨(chartAt (EuclideanHalfSpace n) x₀).source,
      (chartAt (EuclideanHalfSpace n) x₀).open_source.mem_nhds (mem_chart_source _ x₀),
      localOutward n x₀, contMDiffOn_localOutward x₀, fun _ hy => localOutward_mem_outwardSet hy⟩
  exact ⟨N, fun y hb => hN y hb⟩

end Manifold.BoundaryForm

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff Bundle

open Manifold Set Bundle Manifold.BoundaryChartChange

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The coordinate of a vector field `N` in the chart at `x₀`: the vector `N y` read in the chart
at `x₀`. -/
noncomputable def chartCoord (x₀ : M) (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) (y : M) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡∂ (m + 1))) x₀ ⟨y, N y⟩).2

/-- On the source of the chart at `x₀`, a vector field is its coordinate there, carried back to
the preferred chart at each point. -/
theorem tangentCoordChange_chartCoord {x₀ y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace (m + 1)) x₀).source)
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) :
    tangentCoordChange (𝓡∂ (m + 1)) x₀ y y (chartCoord x₀ N y) = N y := by
  have key (v : EuclideanSpace ℝ (Fin (m + 1))) :
      tangentCoordChange (𝓡∂ (m + 1)) x₀ y y (tangentCoordChange (𝓡∂ (m + 1)) y x₀ y v) = v := by
    rw [tangentCoordChange_comp (w := y) ⟨⟨by rw [extChartAt_source]; exact mem_chart_source _ y,
        by rwa [extChartAt_source]⟩, by rw [extChartAt_source]; exact mem_chart_source _ y⟩,
      tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source _ y)]
  exact key (N y)

/-- The coordinate of a smooth vector field in the chart at `x₀` is smooth on the chart's
source. -/
theorem contMDiffOn_chartCoord {N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y}
    (hN : ContMDiff (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
      fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) y (N y)) (x₀ : M) :
    ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (chartCoord x₀ N)
      (chartAt (EuclideanHalfSpace (m + 1)) x₀).source := by
  intro y hy
  have hmem : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡∂ (m + 1))) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  exact (Bundle.Trivialization.contMDiffWithinAt_section _ hmem).1
    (hN y).contMDiffWithinAt

/-- A vector of `ℝ^{m+1}` is the sum of its coordinates times the unit vectors. -/
theorem sum_smul_single (c : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ k, c k • EuclideanSpace.single k (1 : ℝ) = c := by
  simpa using (PiLp.basisFun 2 ℝ (Fin (m + 1))).sum_repr c

/-- The expansion by multilinearity: on the source of the chart at `x₀`,
`ω_y(N y, T_y w) = Σ_k Nᵒ_k(y) · ω_y(T_y e_k, T_y w)`, with `T_y = tangentCoordChange x₀ y y`
and `Nᵒ` the coordinate of `N` at `x₀`. -/
theorem form_cons_eq_sum (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) {x₀ y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace (m + 1)) x₀).source)
    (w : Fin m → EuclideanSpace ℝ (Fin (m + 1))) :
    α.toFun y (Fin.cons (N y) fun i => tangentCoordChange (𝓡∂ (m + 1)) x₀ y y (w i)) =
      ∑ k, chartCoord x₀ N y k * α.toFun y fun j => tangentCoordChange (𝓡∂ (m + 1)) x₀ y y
        ((Fin.cons (EuclideanSpace.single k (1 : ℝ)) w :
          Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) j) := by
  set T := tangentCoordChange (𝓡∂ (m + 1)) x₀ y y with hT
  have hcons (u : EuclideanSpace ℝ (Fin (m + 1))) :
      (fun j => T ((Fin.cons u w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) j)) =
        (Fin.cons (T u) fun i => T (w i) : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) := by
    funext j
    exact Fin.cases rfl (fun i => rfl) j
  have hN : N y = T (∑ k, chartCoord x₀ N y k • EuclideanSpace.single k (1 : ℝ)) := by
    rw [sum_smul_single, hT, tangentCoordChange_chartCoord hy N]
  let f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ := α.toFun y
  let L := f.toMultilinearMap.toLinearMap (Fin.cons 0 fun i => T (w i)) 0
  have hL (u : EuclideanSpace ℝ (Fin (m + 1))) : L u = f (Fin.cons u fun i => T (w i)) := by
    simp only [L, MultilinearMap.toLinearMap_apply, Fin.update_cons_zero]
    rfl
  rw [hN]
  change f (Fin.cons (T (∑ k, chartCoord x₀ N y k • EuclideanSpace.single k (1 : ℝ)))
    fun i => T (w i)) = _
  rw [map_sum, ← hL, map_sum]
  simp only [map_smul]
  simp only [hL, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcons]
  rfl

/-- P7, step 2 without charts on `∂M`: for a smooth vector field `N`, the function
`y ↦ ω_y(N y, T_y w₁, …, T_y w_m)` is smooth on the source of the chart at `x₀`. -/
theorem contMDiffOn_form_cons (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    {N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y}
    (hN : ContMDiff (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞
      fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) y (N y))
    (x₀ : M) (w : Fin m → EuclideanSpace ℝ (Fin (m + 1))) :
    ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ) ∞
      (fun y => α.toFun y (Fin.cons (N y) fun i => tangentCoordChange (𝓡∂ (m + 1)) x₀ y y (w i)))
      (chartAt (EuclideanHalfSpace (m + 1)) x₀).source := by
  refine ContMDiffOn.congr ?_ fun y hy => form_cons_eq_sum α N hy w
  refine contMDiffOn_finsetSum fun k _ => ContMDiffOn.mul ?_ (α.contMDiffOn_coord x₀ _)
  exact (EuclideanSpace.proj k).contMDiff.comp_contMDiffOn (contMDiffOn_chartCoord hN x₀)

end Manifold.BoundaryForm

namespace Manifold.BoundaryChartChange

open Manifold

variable {m : ℕ}

/-- The hyperplane `{v₁ = 0}` of `ℝ^{m+1}` has dimension `m`. -/
theorem finrank_boundaryHyperplane (m : ℕ) :
    Module.finrank ℝ (boundaryHyperplane m) = m := by
  have hsurj : LinearMap.range (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin (m + 1))) = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨EuclideanSpace.single 0 c, by simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin (m + 1)))
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin (m + 1)))) = m
  omega

/-- An `(m+1)`-form on `ℝ^{m+1}` vanishes on any `m + 1` vectors of the hyperplane
`{v₁ = 0}`. -/
theorem alternatingMap_hyperplane_eq_zero
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (v : Fin (m + 1) → boundaryHyperplane m) : f (fun i => (v i : EuclideanSpace ℝ _)) = 0 := by
  by_contra hne
  have hli : LinearIndependent ℝ (fun i => (v i : EuclideanSpace ℝ (Fin (m + 1)))) := by
    by_contra h
    exact hne (f.map_linearDependent _ h)
  have hli' : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (boundaryHyperplane m).subtype hli
  have := hli'.fintype_card_le_finrank
  rw [finrank_boundaryHyperplane, Fintype.card_fin] at this
  omega

/-- Against `m` vectors of the hyperplane, an `(m+1)`-form does not see a hyperplane vector
added to the first slot: `ω(u + h, w₁, …, w_m) = ω(u, w₁, …, w_m)`. -/
theorem alternatingMap_cons_add_hyperplane
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (h : boundaryHyperplane m)
    (w : Fin m → boundaryHyperplane m) :
    f (Fin.cons (u + h) fun i => (w i : EuclideanSpace ℝ _)) =
      f (Fin.cons u fun i => (w i : EuclideanSpace ℝ _)) := by
  have hc := f.toMultilinearMap.cons_add (fun i => (w i : EuclideanSpace ℝ (Fin (m + 1)))) u h
  change f _ = f _ + f _ at hc
  have h0 : f (Fin.cons (h : EuclideanSpace ℝ (Fin (m + 1)))
      fun i => (w i : EuclideanSpace ℝ _)) = 0 := by
    have := alternatingMap_hyperplane_eq_zero f (Fin.cons h w)
    convert this using 2
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hc, h0, add_zero]

end Manifold.BoundaryChartChange
