/-
The boundary of a 4-manifold as the level set around its shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Level
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.BoundaryComplex
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Neighbourhood
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy

/-!
# The boundary of a manifold that collapses onto a shadow

Let a compact oriented 4-manifold collapse onto a flat simple subpolyhedron, full in a subdivision.
An orientation preserving piecewise-affine bijection carries the manifold onto the points where
the vertices in the polyhedron have weight at least one half, so its boundary onto the level set.

Route: the regular neighbourhood of a collapse, at centres on the level.

## Main results

* `Canon.ShadowRow.exists_levelBijOn`: the bijection.
* `Canon.ShadowRow.exists_levelHomeomorph`: the boundary is the level set.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

noncomputable section

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ}

omit [DecidableEq E] in
/-- A piecewise-affine bijection of polyhedra carries boundary onto boundary. -/
theorem image_plBoundary {n : ℕ} [NeZero n] {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) {h : E → E} (hh : IsPiecewiseAffineBijOn h X Y) :
    h '' plBoundary n X = plBoundary n Y := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ image_mem_plBoundary hX hh hx)
    fun y hy ↦ ?_
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨g, hg, hinv⟩ := exists_symm_space hL hh
  exact ⟨g y, image_mem_plBoundary hY hg hy, hinv.2 hy.1⟩

end HandleCalculus

namespace Canon.ShadowRow

open HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {W K : SimplicialComplex ℝ E} {X : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- No vertex has weight one half. -/
theorem indicator_one_ne_half (X : Set E) (v : E) : X.indicator (1 : E → ℝ) v ≠ 1 / 2 := by
  by_cases h : v ∈ X <;> simp [h]

/-- A point of positive weight in a set off the boundary is off the boundary. -/
theorem weightIn_eq_zero_of_mem_plBoundary {m : ℕ}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (hint : Disjoint X (plBoundary (m + 1) K.space)) {x : E}
    (hx : x ∈ plBoundary (m + 1) K.space) : weightIn K X x = 0 := by
  classical
  rw [plBoundary_eq_space_boundary hK] at hx hint
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  rw [weightIn_eq_sum hs.1 hxs]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  obtain ⟨hus, huX⟩ := Finset.mem_filter.1 hu
  exact absurd ((K.boundary (m + 1)).convexHull_subset_space hs (subset_convexHull ℝ _ hus))
    (disjoint_left.1 hint huX)

/-- The points of weight at least one half form a manifold whose boundary is the level set. -/
theorem plBoundary_superlevel {m : ℕ} (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (hint : Disjoint X (plBoundary (m + 1) K.space)) :
    IsPLManifoldSet (m + 1) {y ∈ K.space | 1 / 2 ≤ weightIn K X y} ∧
      plBoundary (m + 1) {y ∈ K.space | 1 / 2 ≤ weightIn K X y} = levelSet K X := by
  obtain ⟨h, hb⟩ := isPLManifoldSet_superlevel hK.1 (P := X.indicator 1) (c := 1 / 2)
    (n := m + 1) (fun _ _ v _ ↦ indicator_one_ne_half X v)
    fun x hx _ ↦ isPLManifoldSet_space hK x hx
  refine ⟨h, hb.trans (union_eq_left.2 fun x hx ↦ ?_)⟩
  have h0 := weightIn_eq_zero_of_mem_plBoundary hK hint hx.1
  have h1 : 1 / 2 ≤ weightIn K X x := hx.2
  rw [h0] at h1
  norm_num at h1

/-- **The manifold is the part of weight at least one half.**  A piecewise-affine bijection of
sign one, fixing the polyhedron, carries the manifold onto it and the boundary onto the level
set. -/
theorem exists_levelBijOn (hW : W.IsCombinatorialManifoldWithBoundary 4) (oW : W.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    (hK : K.faces.Finite) (hsub : IsSubdivision K W) (hfull : fullSet K X = X) :
    ∃ G : E → E,
      IsPiecewiseAffineBijOn G W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y} ∧ EqOn G id X ∧
        HasSign oW oW G W.space 1 ∧ G '' (W.boundary 4).space = levelSet K X := by
  classical
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hint : Disjoint X (plBoundary 4 K.space) :=
    hsub.space_eq.symm ▸ disjoint_plBoundary_of_flat hX
  obtain ⟨c, hc⟩ := GluingSpines.exists_isCentreMap K
  -- the centres on the level
  obtain ⟨d, hd, hlev, -⟩ := exists_levelCentres hc (X.indicator 1) (1 / 2)
  have hN : derivedNhd K d X = {y ∈ K.space | 1 / 2 ≤ weightIn K X y} := by
    have h := derivedNhd_eq_superlevel hd (fun v _ ↦ indicator_one_ne_half X v) hlev
    rwa [derivedNhd_congr (V' := X) fun v _ ↦ by by_cases hv : v ∈ X <;> simp [hv]; norm_num]
      at h
  obtain ⟨g, hg, hgX, hgs⟩ := exists_bijOn_derivedNhd_of_collapses (m := 2) hW oW
    (hsub.space_eq ▸ hint) hcol hK hsub.space_eq hfull hd
  have hG : IsPiecewiseAffineBijOn g W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y} := hN ▸ hg
  refine ⟨g, hG, hgX, hgs, ?_⟩
  rw [← plBoundary_eq_space_boundary (m := 3) hW,
    image_plBoundary ⟨W, hW.1, rfl⟩ (hN ▸ isCompactPolyhedron_derivedNhd hK) hG,
    (plBoundary_superlevel (m := 3) hKm hint).2]

/-- **The boundary is the level set**, by the restriction of an orientation preserving bijection
of the manifold onto the part of weight at least one half. -/
theorem exists_levelHomeomorph (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (oW : W.Orientation 4) (hX : IsFlatSimpleSubpolyhedron X W.space)
    (hcol : PolyhedronCollapses W.space X) (hK : K.faces.Finite) (hsub : IsSubdivision K W)
    (hfull : fullSet K X = X) :
    ∃ (G : E → E) (e : (W.boundary 4).space ≃ₜ levelSet K X),
      IsPiecewiseAffineBijOn G W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y} ∧
        HasSign oW oW G W.space 1 ∧ ∀ x, (e x : E) = G x := by
  obtain ⟨G, hG, -, hs, him⟩ := exists_levelBijOn hW oW hX hcol hK hsub hfull
  have hbs : (W.boundary 4).space ⊆ W.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact W.convexHull_subset_space hs.1 hxs
  have hbij : BijOn G (W.boundary 4).space (levelSet K X) :=
    him ▸ (hG.bijOn.injOn.mono hbs).bijOn_image
  have : CompactSpace (W.boundary 4).space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (hW.1.subset fun s hs ↦ hs.1))
  let e := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv G)
    ((hG.isPiecewiseAffineOn.1.mono hbs).mapsToRestrict hbij.mapsTo)
  exact ⟨G, e, hG, hs, fun _ ↦ rfl⟩

end Canon.ShadowRow

end
