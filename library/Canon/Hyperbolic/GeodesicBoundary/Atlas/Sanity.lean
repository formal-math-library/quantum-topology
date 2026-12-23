/-
Tests for hyperbolic 3-manifolds with totally geodesic boundary given by charts.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Hyperbolic.GeodesicBoundary.Sanity
import Canon.Lemmas.CompleteStructure.DevelopingMap
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.GeodesicBoundary.Components
import Canon.Lemmas.GeodesicBoundary.Converse
import Canon.Lemmas.GeodesicBoundary.DevelopingPair
import Canon.Lemmas.GeodesicBoundary.Forward
import Canon.Lemmas.GeodesicBoundary.OrientedPlane
import Canon.Lemmas.GeodesicBoundary.TopologicalBoundary
import Canon.Lemmas.Hyperbolic.HalfSpaceMobility
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.TopManifold.Boundary
import Canon.Models.FurtherNotions.RightAngledManifold.Atlas
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for hyperbolic 3-manifolds with totally geodesic boundary given by charts

**Planes and half-spaces.** Without coordinates: a plane is the set of the points at the same
distance from two different points, and a closed half-space the set of the points at least as close
to the one as to the other. They are the oriented planes of the library and their sides. A plane is
totally geodesic and is an isometric image of Mathlib's hyperbolic plane, and the planes are the
frontiers of the closed half-spaces. A hemisphere is a plane; a horosphere is not, and a horoball is
not a half-space.

**Atlases.** They are the `(G, X)`-structures of the library, for `X = H³` and `G` its isometry
group, whose charts map onto relatively open subsets of closed half-spaces. A subset `D` of `H³` has
a structure for which the inclusion is a development exactly when `D` is near each of its points a
closed half-space. So closed half-spaces have one, and the quarter-space between two orthogonal
planes has none. No space with an isolated point has an atlas.

**The boundary.** It is the boundary of the topological 3-manifold, in the library's sense and in
Mathlib's. It can be read in any chart. It is closed, and it is empty exactly when the images of the
charts are open; hyperbolic structures on manifolds without boundary are the case of empty boundary.
For a subset `D` of `H³` it is the part of `D` on the frontier; for a closed
half-space it is the plane that bounds it.

**Hyperbolic manifolds with non-empty boundary.** Closed half-spaces are examples, and so are the
orbit spaces of convex regions bounded by planes, among them one of finite volume that is not simply
connected. A compact example is glued from right-angled dodecahedra. Every such manifold is path
connected and metrizable. A 3-manifold without boundary has no such structure, nor has an open
subset of `H³`.

**Developing maps.** The universal covering has a developing map, which is unique up to an isometry
of `H³`. On manifolds without boundary the developing maps are those of the library, which continue
a chart analytically along paths. A chart is a development on its domain; a constant map is not one.
The inclusion in `H³` of the complement of a line is a development and no developing map, since this
complement is not simply connected.

**Regions and projections.** The region is closed and convex, its frontier is a union of disjoint
planes, and the group maps it to itself. The projection is a quotient map onto the manifold and a
covering map, and its fibres are the orbits of the group. The frontier points of the region are
those over the boundary of the manifold.
-/

namespace ComparisonTheorems.GeodesicBoundary.AtlasTests

open Set Topology Hyperbolic Filter
open Checks.GeodesicBoundaryPlanes (planes pairwiseDisjoint_planes frontier_eq_sUnion)
open Published3.Hyperbolic (OrientedPlane)
open scoped Manifold

/-! ### Planes and half-spaces -/

/-- The vertical half-plane over the imaginary axis is a plane. -/
theorem isPlane_verticalPlane : IsPlane (verticalPlane : Set H3) := ⟨1, (image_id _).symm⟩

/-- The half-space `0 ≤ Re z` is a closed half-space. -/
theorem isClosedHalfSpace_side : IsClosedHalfSpace (side : Set H3) := ⟨1, (image_id _).symm⟩

/-- Every closed half-space is the image of the half-space `0 ≤ Re z` under an isometry. -/
theorem exists_eq_image_side {P : Set H3} (h : IsClosedHalfSpace P) :
    ∃ g : H3 ≃ᵢ H3, P = g '' side := h

/-- Every plane is the image of the half-plane over the imaginary axis under an isometry. -/
theorem exists_eq_image_verticalPlane {P : Set H3} (h : IsPlane P) :
    ∃ g : H3 ≃ᵢ H3, P = g '' verticalPlane := h

/-- A closed half-space is closed. -/
theorem isClosed_of_isClosedHalfSpace {P : Set H3} (h : IsClosedHalfSpace P) : IsClosed P := by
  obtain ⟨g, rfl⟩ := h
  exact g.toHomeomorph.isClosed_image.2 isClosed_side

/-- The half-space `0 ≤ Re z` is bounded by the half-plane over the imaginary axis. -/
theorem frontier_side : frontier (side : Set H3) = verticalPlane := by
  ext p
  rw [isClosed_side.frontier_eq]
  constructor
  · rintro ⟨hp, hi⟩
    exact le_antisymm (not_lt.1 fun h => hi (mem_interior_iff_mem_nhds.2 (side_mem_nhds h))) hp
  · exact fun hp => ⟨verticalPlane_subset_side hp,
      fun h => side_notMem_nhds hp (mem_interior_iff_mem_nhds.1 h)⟩

/-- The image of the half-space `0 ≤ Re z` under an isometry is bounded by the image of the
half-plane over the imaginary axis. -/
theorem frontier_image_side (g : H3 ≃ᵢ H3) : frontier (g '' side) = g '' verticalPlane := by
  rw [← frontier_side]
  exact (g.toHomeomorph.image_frontier side).symm

/-- The planes are the frontiers of the closed half-spaces. -/
theorem isPlane_iff_exists_eq_frontier {P : Set H3} :
    IsPlane P ↔ ∃ H, IsClosedHalfSpace H ∧ P = frontier H := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := exists_eq_image_verticalPlane h
    exact ⟨g '' side, ⟨g, rfl⟩, (frontier_image_side g).symm⟩
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨g, rfl⟩ := exists_eq_image_side hH
    exact ⟨g, frontier_image_side g⟩

/-- The difference of the hyperbolic cosines of the distances from `(-u, 1)` and from `(u, 1)`. -/
theorem cosh_dist_sub_cosh_dist (u : ℝ) (p : UpperHalfSpace) :
    Real.cosh (dist p (UpperHalfSpace.mk (-u : ℝ) 1 one_pos)) -
      Real.cosh (dist p (UpperHalfSpace.mk u 1 one_pos)) = 2 * u * p.z.re / p.t := by
  have ht := p.t_pos.ne'
  rw [UpperHalfSpace.cosh_dist, UpperHalfSpace.cosh_dist]
  simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t] at ht ⊢
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp
  ring

/-- The points with `0 ≤ Re z` are those at least as close to `(u, 1)` as to `(-u, 1)`. -/
theorem dist_le_dist_iff_re {u : ℝ} (hu : 0 < u) (p : UpperHalfSpace) :
    dist p (UpperHalfSpace.mk u 1 one_pos) ≤ dist p (UpperHalfSpace.mk (-u : ℝ) 1 one_pos) ↔
      0 ≤ p.z.re := by
  rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg, ← sub_nonneg,
    cosh_dist_sub_cosh_dist, le_div_iff₀ p.t_pos, zero_mul,
    mul_nonneg_iff_of_pos_left (mul_pos two_pos hu)]

/-- The points with `Re z = 0` are those as close to `(u, 1)` as to `(-u, 1)`. -/
theorem dist_eq_dist_iff_re {u : ℝ} (hu : 0 < u) (p : UpperHalfSpace) :
    dist p (UpperHalfSpace.mk u 1 one_pos) = dist p (UpperHalfSpace.mk (-u : ℝ) 1 one_pos) ↔
      p.z.re = 0 := by
  rw [← Real.cosh_strictMonoOn.injOn.eq_iff (x := dist p _) (y := dist p _) dist_nonneg dist_nonneg,
    eq_comm, ← sub_eq_zero, cosh_dist_sub_cosh_dist, div_eq_zero_iff, or_iff_left p.t_pos.ne',
    mul_eq_zero, or_iff_right (mul_pos two_pos hu).ne']

/-- Every pair of distinct points is the image of a pair of points on both sides of the vertical
plane over the imaginary axis, at the same distance from it. -/
theorem exists_isometry_symmetric_pair {a b : UpperHalfSpace} (hab : a ≠ b) :
    ∃ (u : ℝ) (_ : 0 < u) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      g (UpperHalfSpace.mk u 1 one_pos) = a ∧ g (UpperHalfSpace.mk (-u : ℝ) 1 one_pos) = b := by
  have hd := dist_pos.2 hab
  have hs : 0 < Real.sinh (dist a b / 2) := Real.sinh_pos_iff.2 (half_pos hd)
  refine ⟨Real.sinh (dist a b / 2), hs, ?_⟩
  set u := Real.sinh (dist a b / 2)
  set a' := UpperHalfSpace.mk u 1 one_pos
  set b' := UpperHalfSpace.mk (-u : ℝ) 1 one_pos
  have h : dist a' b' = dist a b := by
    have : Real.sinh (dist a' b' / 2) = Real.sinh (dist a b / 2) := by
      rw [UpperHalfSpace.sinh_half_dist]
      simp only [a', b', UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
      have e : Complex.normSq ((u : ℂ) - ((-u : ℝ) : ℂ)) + (1 - 1 : ℝ) ^ 2 = (2 * u) ^ 2 := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [e, Real.sqrt_sq (by positivity), mul_one, Real.sqrt_one]
      ring
    linarith [Real.sinh_injective this]
  let f := upperHalfSpaceIsometryEquiv
  obtain ⟨g, hg⟩ := HalfSpaceModel.exists_isometryEquiv_of_dist_eq ![f a', f b'] ![f a, f b] <| by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f.dist_eq, h, dist_comm b' a', dist_comm b a]
  refine ⟨f.trans (g.trans f.symm), ?_, ?_⟩
  · exact f.symm_apply_eq.2 (hg 0)
  · exact f.symm_apply_eq.2 (hg 1)

/-- **Closed half-spaces without coordinates.** A set is a closed half-space exactly when, for some
two different points, it is the set of the points that are at least as close to the one as to the
other. -/
theorem isClosedHalfSpace_iff_dist_le {P : Set H3} :
    IsClosedHalfSpace P ↔ ∃ a b : H3, a ≠ b ∧ P = {x | dist x a ≤ dist x b} := by
  have key : ∀ (u : ℝ), 0 < u → ∀ g : H3 ≃ᵢ H3, g '' {p | 0 ≤ p.z.re} =
      {x | dist x (g (UpperHalfSpace.mk u 1 one_pos)) ≤
        dist x (g (UpperHalfSpace.mk (-u : ℝ) 1 one_pos))} := by
    intro u hu g
    ext x
    obtain ⟨p, rfl⟩ := g.surjective x
    rw [g.injective.mem_set_image]
    exact (dist_le_dist_iff_re hu p).symm.trans (by rw [← g.dist_eq, ← g.dist_eq p]; rfl)
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨_, _, fun h => ?_, key 1 one_pos g⟩
    have := congrArg (fun p : UpperHalfSpace => p.z.re) (g.injective h)
    norm_num [UpperHalfSpace.mk, UpperHalfSpace.z] at this
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨u, hu, g, rfl, rfl⟩ := exists_isometry_symmetric_pair hab
    exact ⟨g, (key u hu g).symm⟩

/-- **Planes without coordinates.** The planes are the sets of the points at the same distance from
two different points. -/
theorem isPlane_iff_dist_eq {P : Set H3} :
    IsPlane P ↔ ∃ a b : H3, a ≠ b ∧ P = {x | dist x a = dist x b} := by
  have key : ∀ (u : ℝ), 0 < u → ∀ g : H3 ≃ᵢ H3, g '' {p | p.z.re = 0} =
      {x | dist x (g (UpperHalfSpace.mk u 1 one_pos)) =
        dist x (g (UpperHalfSpace.mk (-u : ℝ) 1 one_pos))} := by
    intro u hu g
    ext x
    obtain ⟨p, rfl⟩ := g.surjective x
    rw [g.injective.mem_set_image]
    exact (dist_eq_dist_iff_re hu p).symm.trans (by rw [← g.dist_eq, ← g.dist_eq p]; rfl)
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨_, _, fun h => ?_, key 1 one_pos g⟩
    have := congrArg (fun p : UpperHalfSpace => p.z.re) (g.injective h)
    norm_num [UpperHalfSpace.mk, UpperHalfSpace.z] at this
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨u, hu, g, rfl, rfl⟩ := exists_isometry_symmetric_pair hab
    exact ⟨g, (key u hu g).symm⟩

/-- The closed half-spaces are the closed positive sides of the oriented planes of the library. -/
theorem isClosedHalfSpace_iff_orientedPlane {P : Set H3} :
    IsClosedHalfSpace P ↔ ∃ u : OrientedPlane, P = {p | 0 ≤ u.side p} := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨u, hu⟩ := exists_side_apply_eq g
    refine ⟨u, ext fun x => ?_⟩
    obtain ⟨p, rfl⟩ := g.surjective x
    rw [g.injective.mem_set_image]
    exact (by rw [hu, le_div_iff₀ p.t_pos, zero_mul] : 0 ≤ u.side (g p) ↔ 0 ≤ p.z.re).symm
  · rintro ⟨u, rfl⟩
    obtain ⟨a, b, hab, h⟩ := exists_dist_iff_side u
    exact isClosedHalfSpace_iff_dist_le.2 ⟨a, b, hab, ext fun p => (h p).1⟩

/-- The planes are the oriented planes of the library, without the orientation. -/
theorem isPlane_iff_orientedPlane {P : Set H3} :
    IsPlane P ↔ ∃ u : OrientedPlane, P = {p | u.side p = 0} := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨u, hu⟩ := exists_side_apply_eq g
    refine ⟨u, ext fun x => ?_⟩
    obtain ⟨p, rfl⟩ := g.surjective x
    rw [g.injective.mem_set_image]
    exact (by rw [hu, div_eq_zero_iff, or_iff_left p.t_pos.ne'] :
      u.side (g p) = 0 ↔ p.z.re = 0).symm
  · rintro ⟨u, rfl⟩
    obtain ⟨a, b, hab, h⟩ := exists_dist_iff_side u
    exact isPlane_iff_dist_eq.2 ⟨a, b, hab, ext fun p => (h p).2⟩

/-- A plane is totally geodesic: a geodesic line through two of its points stays in it. -/
theorem mem_of_isPlane {P : Set H3} (h : IsPlane P) {γ : ℝ → H3} (hγ : Isometry γ) {s s' : ℝ}
    (hs : s ≠ s') (h1 : γ s ∈ P) (h2 : γ s' ∈ P) (u : ℝ) : γ u ∈ P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_verticalPlane h
  have key : ∀ v, γ v ∈ g '' verticalPlane ↔ (g.symm (γ v)).z.re = 0 := fun v =>
    ⟨fun ⟨p, hp, hpv⟩ => by rw [← hpv, g.symm_apply_apply]; exact hp,
      fun hv => ⟨_, hv, g.apply_symm_apply _⟩⟩
  rw [key] at h1 h2 ⊢
  exact Checks.GeodesicBoundaryPlanes.re_eq_zero_of_two (g.symm.isometry.comp hγ) hs h1 h2 u

/-- A plane is a hyperbolic plane: an isometric image of the upper half-plane of Mathlib. -/
theorem exists_isometry_upperHalfPlane {P : Set H3} (h : IsPlane P) :
    ∃ f : UpperHalfPlane → H3, Isometry f ∧ range f = P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_verticalPlane h
  let f : UpperHalfPlane → H3 := fun w => UpperHalfSpace.mk (w.re * Complex.I) w.im w.im_pos
  have hf : Isometry f := Isometry.of_dist_eq fun v w => by
    refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [UpperHalfPlane.cosh_dist, UpperHalfSpace.cosh_dist, Complex.dist_eq, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [f, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
    simp [Complex.normSq_apply]
    ring
  refine ⟨g ∘ f, g.isometry.comp hf, ?_⟩
  rw [range_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    show ((w.re : ℂ) * Complex.I).re = 0
    simp
  · intro hp
    refine ⟨⟨⟨p.z.im, p.t⟩, p.t_pos⟩, ?_⟩
    refine UpperHalfSpace.ext (Complex.ext ?_ ?_) rfl
    · show ((p.z.im : ℂ) * Complex.I).re = p.z.re
      rw [show p.z.re = 0 from hp]
      simp
    · show ((p.z.im : ℂ) * Complex.I).im = p.z.im
      simp

/-- Both sides of a plane are closed half-spaces: they cover `H³` and meet in the plane. -/
theorem exists_isClosedHalfSpace_union_eq_univ {P : Set H3} (h : IsClosedHalfSpace P) :
    ∃ Q, IsClosedHalfSpace Q ∧ P ∪ Q = univ ∧ P ∩ Q = frontier P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_side h
  obtain ⟨σ, hσ⟩ := exists_reflection
  have hQ : σ '' side = {p | p.z.re ≤ 0} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_ofPred_eq, hσ]
      exact neg_nonpos.2 hq
    · intro hp
      refine ⟨σ.symm p, ?_, σ.apply_symm_apply p⟩
      have := hσ (σ.symm p)
      rw [σ.apply_symm_apply] at this
      show (0 : ℝ) ≤ _
      rw [← neg_nonpos, ← this]
      exact hp
  refine ⟨g '' (σ '' side), ⟨g * σ, (image_image g σ _).trans rfl⟩, ?_, ?_⟩
  · rw [← image_union, hQ]
    exact eq_univ_of_forall fun p => ⟨g.symm p, le_total (0 : ℝ) _, g.apply_symm_apply p⟩
  · rw [AtlasTests.frontier_image_side, ← image_inter g.injective, hQ]
    congr 1
    ext p
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨le_of_eq (Eq.symm h), le_of_eq h⟩⟩

/-- The hemisphere `|z|² + t² = 1` is a plane. -/
theorem isPlane_hemisphere : IsPlane {p : H3 | Complex.normSq p.z + p.t ^ 2 = 1} := by
  refine isPlane_iff_dist_eq.2 ⟨UpperHalfSpace.mk 0 2 two_pos,
    UpperHalfSpace.mk 0 (1 / 2) (by norm_num), fun h => ?_, ?_⟩
  · have := congrArg UpperHalfSpace.t h
    norm_num [UpperHalfSpace.mk, UpperHalfSpace.t] at this
  · ext p
    have ht := p.t_pos
    rw [mem_ofPred_eq, mem_ofPred_eq, ← Real.cosh_strictMonoOn.injOn.eq_iff dist_nonneg dist_nonneg]
    rw [UpperHalfSpace.cosh_dist, UpperHalfSpace.cosh_dist]
    simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, sub_zero] at ht ⊢
    rw [add_right_inj, div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h
      linear_combination (-3 * p.1.2) * h
    · intro h
      have : 3 * p.1.2 * (Complex.normSq p.1.1 + p.1.2 ^ 2 - 1) = 0 := by linear_combination -h
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith

/-- A horosphere is not a plane. -/
theorem not_isPlane_horosphere : ¬ IsPlane {p : H3 | p.t = 1} := fun ⟨g, hg⟩ =>
  GeodesicBoundaryStructure.not_image_verticalPlane_subset g hg.ge

/-- A horoball is not a half-space. -/
theorem not_isClosedHalfSpace_horoball : ¬ IsClosedHalfSpace {p : H3 | 1 ≤ p.t} := fun h => by
  obtain ⟨g, hg⟩ := exists_eq_image_side h
  refine GeodesicBoundaryStructure.not_image_verticalPlane_subset g ?_
  rw [← AtlasTests.frontier_image_side, ← hg]
  exact GeodesicBoundaryStructure.frontier_horoball_subset

/-- The points half-way between two points at height `1` lie on a semicircle over the segment
between their projections. -/
theorem dist_add_dist_arc (z w : ℂ) :
    let m := UpperHalfSpace.mk ((z + w) / 2) √(1 + Complex.normSq (z - w) / 4)
      (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (z - w)]))
    dist (UpperHalfSpace.mk z 1 one_pos) m + dist m (UpperHalfSpace.mk w 1 one_pos) =
      dist (UpperHalfSpace.mk z 1 one_pos) (UpperHalfSpace.mk w 1 one_pos) := by
  intro m
  set s := √(1 + Complex.normSq (z - w) / 4) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (z - w)])
  have hss : s ^ 2 = 1 + Complex.normSq (z - w) / 4 :=
    Real.sq_sqrt (by linarith [Complex.normSq_nonneg (z - w)])
  have e1 : Complex.normSq (z - (z + w) / 2) = Complex.normSq (z - w) / 4 := by
    rw [show z - (z + w) / 2 = (z - w) / 2 by ring, Complex.normSq_div]
    norm_num
  have e2 : Complex.normSq ((z + w) / 2 - w) = Complex.normSq (z - w) / 4 := by
    rw [show (z + w) / 2 - w = (z - w) / 2 by ring, Complex.normSq_div]
    norm_num
  have h1 : Real.cosh (dist (UpperHalfSpace.mk z 1 one_pos) m) = s := by
    rw [UpperHalfSpace.cosh_dist]
    simp only [m, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, e1]
    rw [← hs]
    field_simp
    linear_combination -4 * hss
  have h2 : Real.cosh (dist m (UpperHalfSpace.mk w 1 one_pos)) = s := by
    rw [UpperHalfSpace.cosh_dist]
    simp only [m, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t, e2]
    rw [← hs]
    field_simp
    linear_combination -4 * hss
  have h3 := Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg (h1.trans h2.symm)
  refine Real.cosh_strictMonoOn.injOn (add_nonneg dist_nonneg dist_nonneg) dist_nonneg ?_
  rw [← h3, ← two_mul, Real.cosh_two_mul, Real.sinh_sq, h1, UpperHalfSpace.cosh_dist]
  simp only [UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]
  linear_combination 2 * hss

/-- A closed half-space is convex. -/
theorem mem_of_dist_add_eq {P : Set H3} (h : IsClosedHalfSpace P) {x y m : UpperHalfSpace}
    (hx : x ∈ P) (hy : y ∈ P) (hm : dist x m + dist m y = dist x y) : m ∈ P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_side h
  obtain ⟨σ, hσ⟩ := exists_reflection
  have key : ∀ v : UpperHalfSpace, v ∈ g '' side ↔ (σ (g.symm v)).z.re ≤ 0 := fun v => by
    rw [hσ, neg_nonpos]
    exact ⟨fun ⟨p, hp, hpv⟩ => by rw [← hpv, g.symm_apply_apply]; exact hp,
      fun hv => ⟨_, hv, g.apply_symm_apply _⟩⟩
  rw [key] at hx hy ⊢
  refine UpperHalfSpace.re_le_of_dist_add_eq hx hy ?_
  rw [σ.dist_eq, σ.dist_eq, σ.dist_eq]
  exact (congrArg₂ (· + ·) (g.symm.dist_eq x m) (g.symm.dist_eq m y)).trans
    (hm.trans (g.symm.dist_eq x y).symm)

/-- The part of `H³` outside a closed half-space is convex. -/
theorem notMem_of_dist_add_eq {P : Set H3} (h : IsClosedHalfSpace P) {x y m : UpperHalfSpace}
    (hx : x ∉ P) (hy : y ∉ P) (hm : dist x m + dist m y = dist x y) : m ∉ P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_side h
  have key : ∀ v : UpperHalfSpace, v ∉ g '' side ↔ (g.symm v).z.re < 0 := fun v => by
    rw [← not_le, not_iff_not]
    exact ⟨fun ⟨p, hp, hpv⟩ => by rw [← hpv, g.symm_apply_apply]; exact hp,
      fun hv => ⟨_, hv, g.apply_symm_apply _⟩⟩
  rw [key] at hx hy ⊢
  refine UpperHalfSpace.re_lt_of_dist_add_eq hx hy ?_
  exact (congrArg₂ (· + ·) (g.symm.dist_eq x m) (g.symm.dist_eq m y)).trans
    (hm.trans (g.symm.dist_eq x y).symm)

/-- At the edge of a quarter-space, `H³` cut by two planes at a right angle, the quarter-space is
no half-space. -/
theorem not_eventually_mem_quarterSpace_iff {P : Set H3} (hP : IsClosedHalfSpace P) :
    ¬ ∀ᶠ y : H3 in 𝓝 (UpperHalfSpace.mk 0 1 one_pos : H3),
      (y ∈ {p : H3 | 0 ≤ p.z.re ∧ 0 ≤ p.z.im} ↔ y ∈ P) := by
  intro h
  let z : ℝ → ℂ := fun s => ⟨-s, 2 * s⟩
  let w : ℝ → ℂ := fun s => ⟨2 * s, -s⟩
  have hz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun s : ℝ => (-s, 2 * s)) (by fun_prop)
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun s : ℝ => (2 * s, -s)) (by fun_prop)
  have hcont : ∀ (f : ℝ → ℂ) (r : ℝ → ℝ) (hr : ∀ s, 0 < r s), Continuous f → Continuous r →
      f 0 = 0 → r 0 = 1 → Tendsto (fun s => (UpperHalfSpace.mk (f s) (r s) (hr s) : H3)) (𝓝 0)
        (𝓝 (UpperHalfSpace.mk 0 1 one_pos)) := by
    intro f r hr hf hr' h0 h1
    have : Continuous fun s => (UpperHalfSpace.mk (f s) (r s) (hr s) : H3) :=
      UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 (hf.prodMk hr')
    convert this.tendsto 0 using 2
    exact UpperHalfSpace.ext h0.symm h1.symm
  have hz0 : z 0 = 0 := by simp [z, Complex.ext_iff]
  have hw0 : w 0 = 0 := by simp [w, Complex.ext_iff]
  have ha := (hcont z (fun _ => 1) (fun _ => one_pos) hz continuous_const hz0 rfl).eventually h
  have hb := (hcont w (fun _ => 1) (fun _ => one_pos) hw continuous_const hw0 rfl).eventually h
  have hm := (hcont (fun s => (z s + w s) / 2) (fun s => √(1 + Complex.normSq (z s - w s) / 4))
    (fun s => Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (z s - w s)]))
    ((hz.add hw).div_const 2)
    (((Complex.continuous_normSq.comp (hz.sub hw)).div_const 4).const_add 1).sqrt
    (by simp [hz0, hw0]) (by simp [hz0, hw0])).eventually h
  obtain ⟨s, ⟨⟨ha, hb⟩, hm⟩, hs⟩ :=
    (((ha.and hb).and hm).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), _).exists
  have hs : 0 < s := hs
  refine notMem_of_dist_add_eq hP (mt ha.2 fun h => ?_) (mt hb.2 fun h => ?_)
    (dist_add_dist_arc (z s) (w s)) (hm.1 ?_)
  · exact absurd (show (0 : ℝ) ≤ -s from h.1) (by linarith)
  · exact absurd (show (0 : ℝ) ≤ -s from h.2) (by linarith)
  · have e : (z s + w s) / 2 = ⟨s / 2, s / 2⟩ := by
      apply Complex.ext <;> simp [z, w] <;> ring
    constructor
    · show 0 ≤ ((z s + w s) / 2).re
      rw [e]
      positivity
    · show 0 ≤ ((z s + w s) / 2).im
      rw [e]
      positivity

/-! ### Atlases -/

/-- **Geometric structures.** The atlases are those of the `(G, X)`-structures of the library, where
`X` is `H³` and `G` its isometry group, whose charts are homeomorphisms onto relatively open subsets
of closed half-spaces. -/
theorem exists_atlas_eq_iff {M : Type*} [TopologicalSpace M] {A : Set (PartialHomeomorph M H3)} :
    (∃ S : Atlas M, S.atlas = PartialHomeomorph.toPartialEquiv '' A) ↔
      (∃ T : GXStructure (H3 ≃ᵢ H3) H3 M, T.atlas = A) ∧
        ∀ φ ∈ A, ∃ P, IsClosedHalfSpace P ∧ ∃ U, IsOpen U ∧ φ.target = U ∩ P := by
  constructor
  · rintro ⟨S, h⟩
    refine ⟨⟨S.toGXStructure, ?_⟩, fun φ hφ => S.exists_halfSpace _ (h ▸ mem_image_of_mem _ hφ)⟩
    change PartialHomeomorph.toPartialEquiv ⁻¹' S.atlas = A
    rw [h, preimage_image_eq _ PartialHomeomorph.toPartialEquiv_injective]
  · rintro ⟨⟨T, rfl⟩, h⟩
    exact ⟨.ofGXStructure T h, rfl⟩

/-- Every atlas comes from a geometric structure in this way, with the same developments. -/
theorem exists_gxStructure {M : Type*} [TopologicalSpace M] (S : Atlas M) :
    ∃ T : GXStructure (H3 ≃ᵢ H3) H3 M, S.atlas = PartialHomeomorph.toPartialEquiv '' T.atlas ∧
      ∀ (E : Type*) [TopologicalSpace E] (p : C(E, M)) (dev : E → H3),
        T.IsDevelopingMap p dev ↔ S.IsDevelopment p dev :=
  ⟨S.toGXStructure, Subset.antisymm (fun _ hφ => ⟨S.chart hφ, hφ, rfl⟩) (image_preimage_subset _ _),
    fun _ _ _ _ => Atlas.isDevelopingMap_toGXStructure⟩

/-- Charts with open domains that cover a space, with relatively open subsets of closed half-spaces
as images, and that differ by isometries of `H³`, are the atlas of a structure. -/
theorem exists_atlas_eq {M : Type*} [TopologicalSpace M] {A : Set (PartialHomeomorph M H3)}
    (hopen : ∀ φ ∈ A, IsOpen φ.source) (hcover : ∀ x, ∃ φ ∈ A, x ∈ φ.source)
    (himage : ∀ φ ∈ A, ∃ P, IsClosedHalfSpace P ∧ ∃ U, IsOpen U ∧ φ.target = U ∩ P)
    (htrans : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : H3 ≃ᵢ H3, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃ S : Atlas M, S.atlas = PartialHomeomorph.toPartialEquiv '' A := by
  refine exists_atlas_eq_iff.2 ⟨⟨⟨A, hopen, fun φ hφ => ?_, hcover, htrans⟩, rfl⟩, himage⟩
  obtain ⟨P, hP, U, hU, h⟩ := himage φ hφ
  obtain ⟨g, rfl⟩ := exists_eq_image_side hP
  rw [h]
  exact inter_image_side_subset_closure_interior hU g

/-- If the inclusion of a subset `D` of `H³` is a development for a structure on `D`, then `D` is
near each of its points a closed half-space. -/
theorem eventually_mem_iff_of_isDevelopment {D : Set H3} {S : Atlas D}
    (hS : S.IsDevelopment (.id D) Subtype.val) (x : D) :
    ∃ P, IsClosedHalfSpace P ∧ ∀ᶠ y in 𝓝 (x : H3), (y ∈ D ↔ y ∈ P) := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  obtain ⟨g, hg⟩ := hS x φ hφ hx
  obtain ⟨P, hP, U, hU, ht⟩ := S.exists_halfSpace φ hφ
  have hg' : ∀ᶠ q : D in 𝓝 x, (q : H3) = g (φ q) := hg
  have hxφ : (x : H3) = g (φ x) := hg'.self_of_nhds
  refine ⟨g '' P, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hP
    exact ⟨g * k, (image_image g k _).trans rfl⟩
  · have h1 : ∀ᶠ y in 𝓝 (x : H3), y ∈ D → y ∈ g '' P := by
      have : ∀ᶠ q : D in 𝓝 x, (q : H3) ∈ g '' P := by
        filter_upwards [hg', (S.isOpen_source φ hφ).mem_nhds hx] with q hq hqs
        rw [hq]
        exact mem_image_of_mem g (ht.subset (φ.map_source hqs)).2
      rw [nhds_subtype_eq_comap, eventually_comap] at this
      filter_upwards [this] with y hy hyD
      exact hy ⟨y, hyD⟩ rfl
    have h2 : ∀ᶠ w in 𝓝 (φ x), w ∈ P → g w ∈ D := by
      have hc := S.continuousOn_symm φ hφ (φ x) (φ.map_source hx)
      rw [ContinuousWithinAt, φ.left_inv hx] at hc
      filter_upwards [eventually_nhdsWithin_iff.1 (hc.eventually hg'),
        hU.mem_nhds (ht.subset (φ.map_source hx)).1] with w hw hwU hwP
      have hwt : w ∈ φ.target := ht.superset ⟨hwU, hwP⟩
      have := hw hwt
      rw [φ.right_inv hwt] at this
      rw [← this]
      exact (φ.symm w).2
    have h3 : ∀ᶠ y in 𝓝 (x : H3), y ∈ g '' P → y ∈ D := by
      have hc : Tendsto g.symm (𝓝 (x : H3)) (𝓝 (φ x)) := by
        have := g.symm.continuous.tendsto (x : H3)
        rwa [hxφ, g.symm_apply_apply, ← hxφ] at this
      filter_upwards [hc.eventually h2] with y hy
      rintro ⟨w, hw, rfl⟩
      rw [g.symm_apply_apply] at hy
      exact hy hw
    filter_upwards [h1, h3] with y h h' using ⟨h, h'⟩

/-- The inclusion of the part in `V` of a subset `D` of `H³`, as a chart. -/
noncomputable def pieceChart {D : Set H3} (x : D) (V : Set H3) : PartialHomeomorph D H3 where
  toFun := Subtype.val
  invFun := fun y => by
    classical
    exact if hy : y ∈ D then ⟨y, hy⟩ else x
  source := Subtype.val ⁻¹' V
  target := V ∩ D
  map_source' y hy := ⟨hy, y.2⟩
  map_target' y hy := by
    rw [dif_pos hy.2]
    exact hy.1
  left_inv' y _ := by simp
  right_inv' y hy := by simp [hy.2]
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.subtype_mk (p := (· ∈ D)) fun y : ↥(V ∩ D) => y.2.2).congr
      fun y => ?_
    simp [domRestrict, y.2.2]

/-- **The subsets of `H³` that are hyperbolic manifolds with totally geodesic boundary.** The
inclusion of a subset of `H³` is a development for some structure on it exactly when the subset is
near each of its points a closed half-space. -/
theorem exists_atlas_isDevelopment_iff (D : Set H3) :
    (∃ S : Atlas D, S.IsDevelopment (.id D) Subtype.val) ↔
      ∀ x ∈ D, ∃ P, IsClosedHalfSpace P ∧ ∀ᶠ y in 𝓝 x, (y ∈ D ↔ y ∈ P) := by
  refine ⟨fun ⟨S, hS⟩ x hx => eventually_mem_iff_of_isDevelopment hS ⟨x, hx⟩, fun h => ?_⟩
  have h' : ∀ x : D, ∃ P, IsClosedHalfSpace P ∧ ∃ V, IsOpen V ∧ (x : H3) ∈ V ∧ V ∩ D = V ∩ P := by
    intro x
    obtain ⟨P, hP, hx⟩ := h x x.2
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hx
    refine ⟨P, hP, V, hVo, hxV, ?_⟩
    ext y
    exact ⟨fun hy => ⟨hy.1, (hV hy.1).1 hy.2⟩, fun hy => ⟨hy.1, (hV hy.1).2 hy.2⟩⟩
  choose P hP V hV hxV hVP using h'
  have hval : ∀ φ ∈ range fun x : D => pieceChart x (V x), ∀ y, φ y = (y : H3) := by
    rintro _ ⟨x, rfl⟩ y
    rfl
  obtain ⟨S, hS⟩ := exists_atlas_eq (A := range fun x : D => pieceChart x (V x))
    (by rintro _ ⟨x, rfl⟩; exact (hV x).preimage continuous_subtype_val)
    (fun x => ⟨_, ⟨x, rfl⟩, hxV x⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨P x, hP x, V x, hV x, hVP x⟩)
    (fun φ hφ ψ hψ x _ => ⟨1, Eventually.of_forall fun y => by rw [hval φ hφ, hval ψ hψ]; rfl⟩)
  refine ⟨S, fun e φ hφ _ => ⟨1, Eventually.of_forall fun y => ?_⟩⟩
  obtain ⟨ψ, hψ, rfl⟩ := hS.subset hφ
  exact (hval ψ hψ y).symm

/-- A relatively open subset of a closed half-space is a hyperbolic manifold with totally geodesic
boundary. -/
theorem exists_atlas_of_isOpen_inter {U P : Set H3} (hU : IsOpen U) (hP : IsClosedHalfSpace P) :
    ∃ S : Atlas ↥(U ∩ P), S.IsDevelopment (.id ↥(U ∩ P)) Subtype.val :=
  (exists_atlas_isDevelopment_iff _).2 fun _ hx =>
    ⟨P, hP, eventually_of_mem (hU.mem_nhds hx.1) fun _ hy => and_iff_right hy⟩

/-- A closed half-space is a hyperbolic manifold with totally geodesic boundary. -/
theorem exists_atlas_of_isClosedHalfSpace {P : Set H3} (hP : IsClosedHalfSpace P) :
    ∃ S : Atlas P, S.IsDevelopment (.id P) Subtype.val :=
  (exists_atlas_isDevelopment_iff P).2 fun _ _ => ⟨P, hP, .of_forall fun _ => Iff.rfl⟩

/-- **The image of a chart need not be open in `H³`.** A closed half-space has a structure with a
single chart, the inclusion into `H³`.  Its image is the half-space, which is not open. -/
theorem exists_atlas_eq_singleton {P : Set H3} (hP : IsClosedHalfSpace P) :
    ∃ (S : Atlas P) (φ : PartialEquiv P H3), S.atlas = {φ} ∧ φ.source = univ ∧
      (∀ x, φ x = (x : H3)) ∧ φ.target = P ∧ ¬ IsOpen φ.target := by
  obtain ⟨g, hg⟩ := exists_eq_image_verticalPlane (isPlane_iff_exists_eq_frontier.2 ⟨P, hP, rfl⟩)
  have hx : g (UpperHalfSpace.mk 0 1 one_pos) ∈ frontier P := by
    rw [hg]
    exact ⟨_, rfl, rfl⟩
  have hxP := (isClosed_of_isClosedHalfSpace hP).frontier_subset hx
  obtain ⟨S, hS⟩ := exists_atlas_eq (A := {pieceChart (⟨_, hxP⟩ : P) univ})
    (by rintro _ rfl; exact isOpen_univ) (fun _ => ⟨_, rfl, mem_univ _⟩)
    (by rintro _ rfl; exact ⟨P, hP, univ, isOpen_univ, rfl⟩)
    (by rintro _ rfl _ rfl _ _; exact ⟨1, .of_forall fun _ => rfl⟩)
  refine ⟨S, _, hS.trans image_singleton, rfl, fun _ => rfl, univ_inter P, fun h => ?_⟩
  have h' : IsOpen P := univ_inter P ▸ h
  exact (h'.inter_frontier_eq.subset ⟨hxP, hx⟩).elim

/-- A corner is not allowed: the quarter-space between two orthogonal planes is not a hyperbolic
manifold with totally geodesic boundary. -/
theorem not_exists_atlas_quarterSpace :
    ¬ ∃ S : Atlas {p : H3 | 0 ≤ p.z.re ∧ 0 ≤ p.z.im},
      S.IsDevelopment (.id {p : H3 | 0 ≤ p.z.re ∧ 0 ≤ p.z.im}) Subtype.val := by
  rw [exists_atlas_isDevelopment_iff]
  intro h
  obtain ⟨P, hP, hx⟩ := h (UpperHalfSpace.mk 0 1 one_pos) ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩
  exact not_eventually_mem_quarterSpace_iff hP hx

section Manifold

variable {M : Type*} [TopologicalSpace M] (S : Atlas M)

include S in
/-- A space with an atlas of half-space charts has no isolated point. -/
theorem singleton_notMem_nhds (x : M) : {x} ∉ 𝓝 x := by
  intro h
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  have hc := S.continuousOn_symm φ hφ (φ x) (φ.map_source hx)
  rw [ContinuousWithinAt, φ.left_inv hx] at hc
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hc.eventually h))
  have hsub : V ∩ φ.target ⊆ {φ x} := fun w hw => by
    have : φ.symm w = x := hV hw.1 hw.2
    rw [mem_singleton_iff, ← this, φ.right_inv hw.2]
  obtain ⟨w, hwV, hw⟩ := mem_closure_iff.1
    (S.toGXStructure.target_subset_closure_interior (S.chart hφ) hφ (φ.map_source hx)) V hVo hxV
  obtain ⟨⟨a, ha, hlt⟩, b, hb, hgt⟩ := UpperHalfSpace.exists_re_lt_and_gt_mem (c := w.z.re) rfl
    (hVo.inter isOpen_interior) ⟨hwV, hw⟩
  have h1 := hsub ⟨ha.1, interior_subset ha.2⟩
  have h2 := hsub ⟨hb.1, interior_subset hb.2⟩
  rw [mem_singleton_iff] at h1 h2
  rw [h1] at hlt
  rw [h2] at hgt
  exact absurd hlt hgt.not_gt

/-! ### The boundary -/

include S in
/-- A space with an atlas of half-space charts is locally a 3-manifold with boundary: each point
lies in the domain of a chart in the Euclidean half-space. -/
theorem exists_openPartialHomeomorph_mem_source (x : M) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source := by
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  obtain ⟨P, hP, U, hU, ht⟩ := S.exists_halfSpace φ hφ
  obtain ⟨g, rfl⟩ := exists_eq_image_side hP
  exact (exists_openPartialHomeomorph (φ := S.chart hφ) (S.isOpen_source φ hφ) hU ht hx).imp
    fun _ h => h.1

/-- The boundary points of a hyperbolic manifold with totally geodesic boundary are its boundary
points as a topological 3-manifold. -/
theorem boundary_eq_topManifoldBoundary : S.boundary = TopManifold.boundary 3 M := by
  ext x
  constructor
  · rintro ⟨φ, hφ, hx, P, hP, ⟨U, hU, ht⟩, hf⟩
    obtain ⟨g, rfl⟩ := exists_eq_image_side hP
    rw [AtlasTests.frontier_image_side] at hf
    exact (mem_boundary_iff (φ := S.chart hφ) (S.isOpen_source φ hφ) hU ht hx).2 hf
  · intro h
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    obtain ⟨P, hP, U, hU, ht⟩ := S.exists_halfSpace φ hφ
    obtain ⟨g, rfl⟩ := exists_eq_image_side hP
    refine ⟨φ, hφ, hx, _, hP, ⟨U, hU, ht⟩, ?_⟩
    rw [AtlasTests.frontier_image_side]
    exact (mem_boundary_iff (φ := S.chart hφ) (S.isOpen_source φ hφ) hU ht hx).1 h

/-- They are its boundary points in Mathlib's sense, for any charts in the Euclidean half-space. -/
theorem boundary_eq_modelBoundary [ChartedSpace (EuclideanHalfSpace 3) M] :
    S.boundary = (𝓡∂ 3).boundary M := by
  rw [boundary_eq_topManifoldBoundary, TopManifold.Charts.boundary_eq_modelBoundary]

/-- Whether a point is a boundary point can be seen in any chart at it, and for any half-space that
contains the image of the chart as a relatively open subset. -/
theorem mem_boundary_iff_mem_frontier {φ : PartialEquiv M H3} (hφ : φ ∈ S.atlas) {x : M}
    (hx : x ∈ φ.source) {P U : Set H3} (hP : IsClosedHalfSpace P) (hU : IsOpen U)
    (ht : φ.target = U ∩ P) : x ∈ S.boundary ↔ φ x ∈ frontier P := by
  obtain ⟨g, rfl⟩ := exists_eq_image_side hP
  rw [boundary_eq_topManifoldBoundary, AtlasTests.frontier_image_side]
  exact mem_boundary_iff (φ := S.chart hφ) (S.isOpen_source φ hφ) hU ht hx

/-- The boundary points are those that a chart does not send to an interior point of its image. -/
theorem mem_boundary_iff_target_notMem_nhds {φ : PartialEquiv M H3} (hφ : φ ∈ S.atlas) {x : M}
    (hx : x ∈ φ.source) : x ∈ S.boundary ↔ φ.target ∉ 𝓝 (φ x) := by
  obtain ⟨P, hP, U, hU, ht⟩ := S.exists_halfSpace φ hφ
  have hmem := ht.subset (φ.map_source hx)
  rw [mem_boundary_iff_mem_frontier S hφ hx hP hU ht,
    (isClosed_of_isClosedHalfSpace hP).frontier_eq, Set.mem_sdiff, and_iff_right hmem.2,
    mem_interior_iff_mem_nhds, ht, inter_mem_iff, and_iff_right (hU.mem_nhds hmem.1)]

/-- The boundary is closed. -/
theorem isClosed_boundary : IsClosed S.boundary := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨φ, hφ, hxφ⟩ := S.exists_mem_source x
  have h : φ.target ∈ 𝓝 (φ x) :=
    not_not.1 fun h => hx ((mem_boundary_iff_target_notMem_nhds S hφ hxφ).2 h)
  have hs := (S.isOpen_source φ hφ).mem_nhds hxφ
  filter_upwards [hs, ((S.continuousOn φ hφ).continuousAt hs).eventually
    (eventually_mem_nhds_iff.2 h)] with y hy hyt
  exact fun hyb => (mem_boundary_iff_target_notMem_nhds S hφ hy).1 hyb hyt

/-- The boundary is empty exactly when the charts are charts of a manifold without boundary: their
images are open in `H³`. -/
theorem boundary_eq_empty_iff : S.boundary = ∅ ↔ ∀ φ ∈ S.atlas, IsOpen φ.target := by
  constructor
  · intro h φ hφ
    refine isOpen_iff_mem_nhds.2 fun y hy => not_not.1 fun hn => ?_
    have := (mem_boundary_iff_target_notMem_nhds S hφ (φ.map_target hy)).2
      (by rwa [φ.right_inv hy])
    rw [h] at this
    exact this
  · intro h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨φ, hφ, hxφ⟩ := S.exists_mem_source x
    exact (mem_boundary_iff_target_notMem_nhds S hφ hxφ).1 hx ((h φ hφ).mem_nhds (φ.map_source hxφ))

/-- Hyperbolic 3-manifolds without boundary are the case of empty boundary: the charts of a
hyperbolic structure, restricted to smaller domains, are half-space charts. -/
theorem exists_boundary_eq_empty_of_hyperbolicStructure (H : HyperbolicStructure M) :
    ∃ S : Atlas M, S.boundary = ∅ ∧
      ∀ ψ ∈ S.atlas, ∃ φ ∈ H.atlas, ψ.source ⊆ φ.source ∧ ∀ x, ψ x = φ x :=
  exists_atlas_of_hyperbolicStructure H

/-- Let the inclusion of a subset `D` of `H³` be a development for a structure on `D`.  Then the
boundary of `D` consists of the points of `D` on its frontier. -/
theorem boundary_eq_preimage_frontier {D : Set H3} {S : Atlas D}
    (hS : S.IsDevelopment (.id D) Subtype.val) :
    S.boundary = Subtype.val ⁻¹' frontier D := by
  ext x
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
  obtain ⟨g, hg⟩ := hS x φ hφ hx
  have hg' : ∀ᶠ q : D in 𝓝 x, (q : H3) = g (φ q) := hg
  have hxφ : (x : H3) = g (φ x) := hg'.self_of_nhds
  rw [mem_boundary_iff_target_notMem_nhds S hφ hx, mem_preimage, frontier, Set.mem_sdiff,
    and_iff_right (subset_closure x.2), mem_interior_iff_mem_nhds, not_iff_not]
  constructor
  · intro h
    have hc := S.continuousOn_symm φ hφ (φ x) (φ.map_source hx)
    rw [ContinuousWithinAt, φ.left_inv hx, nhdsWithin_eq_nhds.2 h] at hc
    have h1 : ∀ᶠ w in 𝓝 (φ x), g w ∈ D := by
      filter_upwards [hc.eventually hg', h] with w hw hwt
      rw [φ.right_inv hwt] at hw
      exact Eq.subst (motive := (· ∈ D)) hw (φ.symm w).2
    have h2 := g.toHomeomorph.isOpenMap.image_mem_nhds h1
    rw [hxφ]
    exact mem_of_superset h2 (image_subset_iff.2 fun w hw => hw)
  · intro h
    have h1 : ∀ᶠ y in 𝓝 (x : H3), y ∈ g '' φ.target := by
      have : ∀ᶠ q : D in 𝓝 x, (q : H3) ∈ g '' φ.target := by
        filter_upwards [hg', (S.isOpen_source φ hφ).mem_nhds hx] with q hq hqs
        rw [hq]
        exact mem_image_of_mem g (φ.map_source hqs)
      rw [nhds_subtype_eq_comap, eventually_comap] at this
      filter_upwards [this, h] with y hy hyD
      exact hy ⟨y, hyD⟩ rfl
    rw [hxφ] at h1
    have h2 := g.continuous.continuousAt.preimage_mem_nhds h1
    exact mem_of_superset h2 fun w ⟨v, hv, hvw⟩ => g.injective hvw ▸ hv

/-- The boundary of a closed half-space is the plane that bounds it. -/
theorem isPlane_image_boundary {P : Set H3} (hP : IsClosedHalfSpace P) {S : Atlas P}
    (hS : S.IsDevelopment (.id P) Subtype.val) : IsPlane (Subtype.val '' S.boundary) := by
  rw [boundary_eq_preimage_frontier hS, Subtype.image_preimage_coe,
    inter_eq_right.2 (isClosed_of_isClosedHalfSpace hP).frontier_subset]
  exact isPlane_iff_exists_eq_frontier.2 ⟨P, hP, rfl⟩

/-! ### Hyperbolic manifolds with non-empty boundary -/

/-- A convex subset of `H³` whose inclusion is a development, and that meets its frontier, is a
hyperbolic manifold with non-empty totally geodesic boundary. -/
theorem exists_hyperbolicManifold_of_convex {D : Set H3} {S : Atlas D}
    (hS : S.IsDevelopment (.id D) Subtype.val)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hne : (D ∩ frontier D).Nonempty) :
    ∃ S' : HyperbolicManifold D, S'.toAtlas = S := by
  obtain ⟨x, hx, hxf⟩ := hne
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.1
    (UpperHalfSpace.isPathConnected_of_convex ⟨x, hx⟩ hconv)
  exact ⟨⟨S, inferInstance, inferInstance, inferInstance, ⟨x, hx⟩,
    (boundary_eq_preimage_frontier hS).superset hxf⟩, rfl⟩

/-- A closed half-space is a hyperbolic manifold with non-empty totally geodesic boundary. -/
theorem exists_hyperbolicManifold_of_isClosedHalfSpace {P : Set H3} (hP : IsClosedHalfSpace P) :
    ∃ S : HyperbolicManifold P, S.IsDevelopment (.id P) Subtype.val := by
  obtain ⟨S, hS⟩ := exists_atlas_of_isClosedHalfSpace hP
  obtain ⟨g, hg⟩ := exists_eq_image_verticalPlane (isPlane_iff_exists_eq_frontier.2 ⟨P, hP, rfl⟩)
  have hne : (frontier P).Nonempty := by
    rw [hg]
    exact ⟨_, UpperHalfSpace.mk 0 1 one_pos, rfl, rfl⟩
  obtain ⟨S', rfl⟩ := exists_hyperbolicManifold_of_convex hS
    (fun p hp q hq x => mem_of_dist_add_eq hP hp hq)
    (hne.mono fun x hx => ⟨(isClosed_of_isClosedHalfSpace hP).frontier_subset hx, hx⟩)
  exact ⟨S', hS⟩

/-- **Orbit spaces are examples.** The orbit space of a convex region of `H³` bounded by planes, by
a group that acts freely and properly discontinuously, is a hyperbolic manifold with non-empty
totally geodesic boundary, and the inclusion of the region is a developing map. -/
theorem exists_hyperbolicManifold_of_structure (T : GeodesicBoundaryStructure M) :
    ∃ S : HyperbolicManifold M, S.IsDevelopingMap (regionProj T) Subtype.val := by
  obtain ⟨S, hS, -⟩ := exists_atlas_isDevelopment T
  have := pathConnectedSpace_of_structure T
  exact ⟨⟨S, inferInstance, t2Space_of_structure T, secondCountableTopology_of_structure T,
    boundary_nonempty hS⟩, isDevelopingMap_regionProj hS⟩

/-- An example of finite volume whose fundamental group is not trivial. -/
theorem exists_hyperbolicManifold_finite_volume :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GeodesicBoundaryStructure M)
      (S : HyperbolicManifold M), S.IsDevelopingMap (regionProj T) Subtype.val ∧
        T.volume < ⊤ ∧ T.Γ ≠ ⊥ := by
  obtain ⟨M, _, T, hΓ, hvol, -⟩ := GeodesicBoundaryStructure.exists_structure_finite_volume
  obtain ⟨S, hS⟩ := exists_hyperbolicManifold_of_structure T
  exact ⟨M, _, T, S, hS, hvol, hΓ⟩

/-- **A compact example**, glued from copies of the right-angled dodecahedron. -/
theorem exists_hyperbolicManifold_compactSpace :
    ∃ (M : Type) (_ : TopologicalSpace M), CompactSpace M ∧ Nonempty (HyperbolicManifold M) :=
  ⟨RightAngled.DodecahedralSpace, inferInstance, inferInstance, ⟨RightAngled.dodecahedralManifold⟩⟩

/-- **A hyperbolic manifold is path connected and metrizable**, as every connected manifold with
boundary is. -/
theorem pathConnectedSpace_and_metrizableSpace (S : HyperbolicManifold M) :
    PathConnectedSpace M ∧ TopologicalSpace.MetrizableSpace M := by
  choose e he using exists_openPartialHomeomorph_mem_source S.toAtlas
  let _ : ChartedSpace (EuclideanHalfSpace 3) M :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have := S.connectedSpace
  have := S.t2Space
  have := S.secondCountableTopology
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  exact ⟨pathConnectedSpace_iff_connectedSpace.2 inferInstance, inferInstance⟩

/-- A 3-manifold without boundary has no such structure. -/
theorem isEmpty_hyperbolicManifold [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsEmpty (HyperbolicManifold M) := by
  refine ⟨fun S => ?_⟩
  have := S.boundary_nonempty
  rw [boundary_eq_topManifoldBoundary, TopManifold.boundary_eq_empty_of_chartedSpace] at this
  exact this.ne_empty rfl

/-- No open subset of `H³` has such a structure; in particular `H³` itself has none. -/
theorem isEmpty_hyperbolicManifold_of_isOpen {U : Set H3} (hU : IsOpen U) :
    IsEmpty (HyperbolicManifold U) := by
  have := (UpperHalfSpace.isOpenEmbedding_coords.comp hU.isOpenEmbedding_subtypeVal)
  have := euclideanCoords.isOpenEmbedding.comp this
  refine ⟨fun S => ?_⟩
  obtain ⟨x, hx⟩ := S.boundary_nonempty
  rw [boundary_eq_topManifoldBoundary, ← TopManifold.mem_boundary_iff_of_isOpenEmbedding this,
    TopManifold.boundary_euclideanSpace] at hx
  exact hx

end Manifold

/-! ### Developing maps -/

section Developing

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {S : Atlas M}

/-- **The developing map exists**: every universal covering has one. -/
theorem exists_isDevelopingMap {p : C(E, M)} {e₀ : E} {x₀ : M} (hp : IsUniversalCovering p e₀ x₀) :
    ∃ dev, S.IsDevelopingMap p dev :=
  S.exists_isDevelopingMap hp

/-- **The developing map is unique** up to an isometry of `H³`. -/
theorem exists_eq_comp_of_isDevelopingMap {p : C(E, M)} {dev dev' : E → H3}
    (h : S.IsDevelopingMap p dev) (h' : S.IsDevelopingMap p dev') :
    ∃ g : H3 ≃ᵢ H3, dev' = g ∘ dev := by
  obtain ⟨-, hp, _, -⟩ := h.isUniversalCovering
  exact (IsDeveloping.exists_isometry (Atlas.isDevelopment_iff.1 h.isDevelopment)
    (Atlas.isDevelopment_iff.1 h'.isDevelopment) hp.isLocalHomeomorph
    S.isHalfSpaceAtlas.isSideChart S.isHalfSpaceAtlas.exists_mem_source).imp fun _ => funext

/-- A developing map followed by an isometry of `H³` is a developing map. -/
theorem isDevelopingMap_isometry_comp {p : C(E, M)} {dev : E → H3} (h : S.IsDevelopingMap p dev)
    (k : H3 ≃ᵢ H3) : S.IsDevelopingMap p (k ∘ dev) := by
  refine ⟨h.isUniversalCovering, fun e φ hφ he => ?_⟩
  obtain ⟨g, hg⟩ := h.isDevelopment e φ hφ he
  exact ⟨k * g, hg.mono fun q hq => congrArg k hq⟩

/-- **Analytic continuation.** For hyperbolic structures without boundary the developing maps are
those of the library, which continue a chart analytically along all paths, up to isometries. -/
theorem isDevelopingMap_iff_of_hyperbolicStructure {H : HyperbolicStructure M}
    (hS : ∀ ψ ∈ S.atlas, ∃ φ ∈ H.atlas, ψ.source ⊆ φ.source ∧ ∀ x, ψ x = φ x) {p : C(E, M)}
    {dev : E → H3} : S.IsDevelopingMap p dev ↔ ∃ (e₀ : E) (φ₀ : Developing.ChartAt H (p e₀))
      (g : H3 ≃ᵢ H3), Developing.IsDevelopingMap H p e₀ φ₀ (g ∘ dev) := by
  constructor
  · rintro ⟨⟨e₀, hp⟩, h⟩
    have key : ∀ φ ∈ H.atlas, ∀ e, p e ∈ φ.source →
        ∃ g : H3 ≃ᵢ H3, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q)) := by
      intro φ hφ e he
      obtain ⟨ψ, hψ, hx⟩ := S.exists_mem_source (p e)
      obtain ⟨φ', hφ', hsub, heq⟩ := hS ψ hψ
      obtain ⟨g, hg⟩ := h e ψ hψ hx
      obtain ⟨k, hk⟩ := H.compatible φ hφ φ' hφ' (p e) ⟨he, hsub hx⟩
      refine ⟨g * k, ?_⟩
      filter_upwards [hg, p.continuous.continuousAt.eventually hk] with q hq hq'
      rw [hq, heq, hq']
      rfl
    obtain ⟨φ₀, hφ₀, h₀⟩ := H.exists_mem_atlas (p e₀)
    obtain ⟨g, hg⟩ := key φ₀ hφ₀ e₀ h₀
    refine ⟨e₀, ⟨φ₀, hφ₀, h₀⟩, g⁻¹, Developing.isDevelopingMap_iff.2 ⟨hp, fun φ hφ e he => ?_,
      hg.mono fun q hq => g.symm_apply_eq.2 hq⟩⟩
    obtain ⟨k, hk⟩ := key φ hφ e he
    exact ⟨g⁻¹ * k, hk.mono fun q hq => congrArg g.symm hq⟩
  · rintro ⟨e₀, φ₀, g, h⟩
    obtain ⟨hp, hdev, -⟩ := Developing.isDevelopingMap_iff.1 h
    refine ⟨⟨e₀, hp⟩, fun e ψ hψ he => ?_⟩
    obtain ⟨φ, hφ, hsub, heq⟩ := hS ψ hψ
    obtain ⟨k, hk⟩ := hdev φ hφ e (hsub he)
    refine ⟨g⁻¹ * k, hk.mono fun q hq => ?_⟩
    rw [heq]
    exact (g.symm_apply_eq.2 hq.symm).symm

/-- A development is continuous. -/
theorem continuous_of_isDevelopment {p : C(E, M)} {dev : E → H3} (h : S.IsDevelopment p dev) :
    Continuous dev := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨φ, hφ, he⟩ := S.exists_mem_source (p e)
  obtain ⟨g, hg⟩ := h e φ hφ he
  have h1 : ContinuousAt φ (p e) :=
    (S.continuousOn φ hφ).continuousAt ((S.isOpen_source φ hφ).mem_nhds he)
  exact (g.continuous.continuousAt.comp (f := fun q => φ (p q))
    (h1.comp p.continuous.continuousAt)).congr (hg.mono fun _ h => h.symm)

/-- A chart is a development on its domain. -/
theorem isDevelopment_chart {φ : PartialEquiv M H3} (hφ : φ ∈ S.atlas) :
    S.IsDevelopment (⟨Subtype.val, continuous_subtype_val⟩ : C(φ.source, M)) fun x => φ x := by
  intro e ψ hψ he
  obtain ⟨g, hg⟩ := S.transition ψ hψ φ hφ e ⟨he, e.2⟩
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- A constant map is not a development, along the universal covering or any other local
homeomorphism. -/
theorem not_isDevelopment_const [Nonempty E] {p : C(E, M)} (hp : IsLocalHomeomorph p) (c : H3) :
    ¬ S.IsDevelopment p fun _ => c := by
  intro h
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source (p e)
  obtain ⟨g, hg⟩ := h e φ hφ hx
  have hg' := (Developing.eventually_comp_iff hp (P := fun y => c = g (φ y))).1 hg
  refine singleton_notMem_nhds S (p e) ?_
  filter_upwards [hg', (S.isOpen_source φ hφ).mem_nhds hx] with y hy hys
  exact φ.injOn hys hx (g.injective (hy.symm.trans hg'.self_of_nhds))

/-- The complement of the vertical line over `0` in `H³` is not simply connected. -/
theorem not_simplyConnectedSpace_compl_line : ¬ SimplyConnectedSpace {p : H3 | p.z ≠ 0} := by
  intro h
  have hz : Continuous UpperHalfSpace.z := continuous_fst.comp continuous_subtype_val
  let r : C({p : UpperHalfSpace | p.z ≠ 0}, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨p.1.z, p.2⟩, (hz.comp continuous_subtype_val).subtype_mk _⟩
  have hi : Continuous fun z : {z : ℂ // z ≠ 0} => UpperHalfSpace.mk z.1 1 one_pos :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let i : C({z : ℂ // z ≠ 0}, {p : UpperHalfSpace | p.z ≠ 0}) :=
    ⟨fun z => ⟨UpperHalfSpace.mk z.1 1 one_pos, z.2⟩, hi.subtype_mk _⟩
  refine Complex.not_simplyConnectedSpace_ne_zero (simply_connected_iff_paths_homotopic'.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 Complex.isPathConnected_compl_zero, fun p q => ?_⟩)
  exact (SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)).map r

/-- **The covering has to be universal.** The inclusion in `H³` of the complement of a line is a
development along the identity, and it is no developing map. -/
theorem exists_isDevelopment_not_isDevelopingMap :
    ∃ (D : Set H3) (S : Atlas D), S.IsDevelopment (.id D) Subtype.val ∧
      ¬ S.IsDevelopingMap (.id D) Subtype.val := by
  have hD : IsOpen {p : H3 | p.z ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
  obtain ⟨S, hS⟩ := (exists_atlas_isDevelopment_iff {p : H3 | p.z ≠ 0}).2 fun x hx => by
    obtain ⟨s, hs, b, hg⟩ :=
      UpperHalfSpace.exists_similarity_apply_eq (UpperHalfSpace.mk 1 1 one_pos) x
    set g := UpperHalfSpace.similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b
    have hP : g '' side ∈ 𝓝 x := by
      rw [← hg]
      exact g.toHomeomorph.isOpenMap.image_mem_nhds
        (side_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp))
    refine ⟨g '' side, ⟨g, rfl⟩, ?_⟩
    filter_upwards [hP, hD.mem_nhds hx] with y h h' using iff_of_true h' h
  exact ⟨_, S, hS, fun h =>
    not_simplyConnectedSpace_compl_line h.isUniversalCovering.choose_spec.2.1⟩

end Developing

/-! ### Regions and their projections -/

section Region

variable {M : Type*} [TopologicalSpace M] (T : GeodesicBoundaryStructure M)

/-- The region is closed. -/
theorem isClosed_region : IsClosed (region T) := T.isClosed

/-- The region is convex. -/
theorem mem_region_of_dist_add_eq {x y m : UpperHalfSpace} (hx : x ∈ region T) (hy : y ∈ region T)
    (hm : dist x m + dist m y = dist x y) : m ∈ region T := T.convex x hx y hy m hm

/-- The frontier of the region is a union of pairwise disjoint planes. -/
theorem exists_isPlane_frontier_region : ∃ 𝒞 : Set (Set H3),
    (∀ P ∈ 𝒞, IsPlane P) ∧ 𝒞.PairwiseDisjoint id ∧ frontier (region T) = ⋃₀ 𝒞 :=
  ⟨planes T, fun _ hP => hP.2, pairwiseDisjoint_planes T, frontier_eq_sUnion T⟩

/-- The group maps the region to itself. -/
theorem image_region {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ T.Γ) :
    g '' region T = region T := T.image_domain g hg

/-- Every point of the manifold is the projection of a point of the region. -/
theorem surjective_regionProj : Function.Surjective (regionProj T) := surjective_proj T

/-- Two points of the region have the same projection exactly when they lie in one orbit of the
group. -/
theorem regionProj_eq_regionProj_iff {x y : region T} :
    regionProj T x = regionProj T y ↔ ∃ g ∈ T.Γ, g (x : UpperHalfSpace) = y := proj_eq_proj_iff T

/-- The projection is a quotient map: the manifold has the quotient topology. -/
theorem isQuotientMap_regionProj : IsQuotientMap (regionProj T) :=
  T.homeomorph.symm.isQuotientMap.comp isQuotientMap_quot_mk

/-- The projection is a covering map. -/
theorem isCoveringMap_regionProj : IsCoveringMap (regionProj T) :=
  let := T.domainAction
  (isQuotientCoveringMap_proj T).isCoveringMap

/-- The frontier points of the region are exactly the points over the boundary of the manifold. -/
theorem regionProj_mem_boundary_iff {x : region T} :
    regionProj T x ∈ TopManifold.boundary 3 M ↔ (x : H3) ∈ frontier (region T) := by
  obtain ⟨S, hS, -⟩ := exists_atlas_isDevelopment T
  rw [← boundary_eq_topManifoldBoundary (S := S), boundary_eq_image_frontier hS]
  exact proj_mem_image_frontier_iff T

/-- The region of the half-space `Re z ≤ 0` with the trivial group is this half-space, and the
projection is the identity. -/
theorem regionProj_halfSpaceStructure :
    region GeodesicBoundaryStructure.halfSpaceStructure = {p | p.z.re ≤ 0} ∧
      ∀ x, regionProj GeodesicBoundaryStructure.halfSpaceStructure x = x :=
  ⟨rfl, fun _ => rfl⟩

end Region

end ComparisonTheorems.GeodesicBoundary.AtlasTests
