/-
Tests for the cuts, the cut tuples and the cut grids of an object of `FEmb_d`.
-/
import Canon.Geometry.Manifold.Bordism.Local.Cut
import Canon.Lemmas.Manifold.CutHeight
import Canon.Lemmas.Manifold.StructuredPlaneCover
import Canon.Lemmas.Manifold.StructuredSpace
import Canon.Lemmas.Manifold.StructuredTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for cuts, cut tuples and cut grids

Let `p : M → U` be an object of `FEmb_d`: a submersion with fibres of dimension `d` over a
cartesian space.

* A cut of `p` (`StructuredManifoldSite.FEmb.Cut`) is a triple of subsets of the underlying
  manifold of `M` (`redTotal`) which are the sets where a height function is negative, zero and
  positive.  A height function is a smooth function for which some open subset of `ℝ × U`
  containing `{0} × U` consists of fiberwise-regular values
  (`isHeightFunction_iff_exists_isOpen`); every cut and every cut grid then has height functions
  for which that set is open, as the source asks (`exists_cut_iff_exists_isOpen`,
  `exists_cutGrid_iff_exists_isOpen`).  The three parts of a cut are disjoint and cover the
  manifold, the outer ones are open, and the closed sides `C_≤` and `C_≥` (`Cut.leSet`,
  `Cut.geSet`) are their closures (`closure_lt`, `closure_gt`): a height function is regular
  along its zero set.  So the closed sides are the complements of the opposite open parts, they
  cover the manifold and they meet in the middle part, the common boundary of the outer parts.
* The plane over the point is cut along every line parallel to an axis (`coordCut`): for the
  `y`-axis the three parts are the half planes `x < 0`, `x > 0` and the axis.  These cuts are
  ordered as their lines are.  No cut of the plane has the whole plane as its middle part, and
  none has the `y`-axis as its middle part and nothing above it.
* The plane over the line, by the second coordinate, is cut along every vertical line
  (`vertCut`), but no cut has a fibre, a horizontal line, as its middle part
  (`not_exists_cut_eq_eq_fiber`).  The function `x ^ 2 - exp y` is a height function whose
  regularity is not uniform over the base: no neighbourhood of `0` consists of values which are
  regular on all fibres (`isHeightFunction_sqSubExp`, `not_isJointHeightFunction_sqSubExp`);
  it is the height function of a cut (`exists_cut_isHeightFunctionFor_sqSubExp`);
  over the point the regularity is uniform (`isHeightFunction_planeOverPoint_iff`).  The
  function `exp (-x) + y ^ 2 * exp x` is not a height function although `0` is a regular value
  on every fibre (`not_isHeightFunction_expAddSqMulExp`), so it is the height function of no
  cut (`not_exists_cut_isHeightFunctionFor_expAddSqMulExp`).
* For a cut tuple, `C_[j,j]` is the middle part of the `j`-th cut and `C_(j,j)` is empty; for
  the tuple of parallel lines the closed and the open regions are the closed and the open strip.
* The regions of a cut grid (`CutGrid.closedRegion`, `CutGrid.openRegion`) are the whole
  manifold for no direction, the regions of a cut tuple for one direction, and the intersection
  for a union of sets of directions; the cuts and the regions of a restricted grid
  (`CutGrid.restrict`) are cuts and regions of the grid.  For the grids of lines of the plane
  parallel to the axes (`coordGrid`) they are the closed and the open boxes.
* A grid of vertical and horizontal lines of the plane is compact (`CutGrid.IsCompact`), and so
  is every cut grid on a compact manifold; the strip grid, cut along the lines `x = 0`, `x = 1`
  in one direction and along `x = 1 / 2` in the other, is not: one of its closed regions is a
  whole line.  Over the line, the grid of vertical lines of the plane (`vertGrid`) is compact
  although its closed regions, the vertical strips, are not compact sets
  (`isCompact_vertGrid`, `not_isCompact_closedRegion_vertGrid`): what is asked is that the
  projection of each region to the base be proper.
* A grid of vertical and horizontal lines is globular (`CutGrid.IsGlobular`) exactly when its
  horizontal lines coincide.  The grid cut along the lines `x = 0`, `x = 1` and along the line
  `y = 0` and the graph `y = φ x` of a smooth function without negative values (`graphGrid`) is
  globular exactly when `φ` vanishes near `0` and near `1` (`isGlobular_graphGrid_iff`): for a
  bump over the interval `(1/4, 3/4)` it is globular with two different cuts in the second
  direction, and compact (`isGlobular_and_isCompact_graphGrid_bump`); for `φ x = (x (x - 1))²`
  it is not globular, although the two cuts agree on the vertical lines.  The pullback of a
  globular grid of lines under a shear, cut along vertical lines and a translate of a graph, is
  globular (`isGlobular_comap_shearEmb_boxGrid`).
* With three directions the regions of the other directions matter.  The three-space over the
  point, cut along the planes `x = 0` and `y = 0` in the first two directions and along the plane
  `z = 0` and the graph `z = φ y` in the third (`spaceGrid`), is globular exactly when `φ`
  vanishes near `0` (`isGlobular_spaceGrid_iff`): the cuts of the third direction have to agree
  near the `z`-axis only, and for a bump over `(1/4, 3/4)` they differ at points of the plane
  `x = 0` (`not_exists_eq_subset_spaceGrid_bump`).
* The torus in three-space over the point, cut along the planes `x = -3, 0, 3` and
  `y = -3, 0, 3`, carries a compact grid with three cuts in each of its two directions
  (`torusGrid`, `isCompact_torusGrid`): it lies strictly between the outer cuts and is met by
  the middle ones (`openRegion_torusGrid_and_nonempty_eq`).
* Transversality: in a cut grid of the plane no cut with a nonempty middle part belongs to both
  directions.
* Pullbacks and functors: the sides and the regions of a pulled back cut or cut tuple are the
  preimages (`leSet_comap`, `closedRegion_comap`), and the sides `C_≤` of a pulled back tuple grow
  with the index (`leSet_comap_subset_leSet_comap`); the exchange of the two coordinates of the
  plane pulls the cut along a vertical line back to the cut along a horizontal line
  (`comap_planeSwap_coordCut`), so it moves a cut although it lies over the identity of the point
  (`exists_comap_planeSwap_ne`), and the functors of cuts, of cut tuples and of cut grids
  (`cutFunctor`, `cutTupleBifunctor`, `cutGridFunctor`, `cutGridBifunctor`) send it, together
  with a map of (multi)simplices, to the maps which exchange the lines and reindex them; face
  maps omit a cut and degeneracy maps repeat one.  The functor of globular cut grids
  (`globularCutGridBifunctor`) is a subfunctor of the cut grid functor, a grid of vertical
  and horizontal lines is one of its values exactly when its horizontal lines coincide, and a
  map of multisimplices reindexes the lines of such a grid.
-/

namespace StructuredManifoldSite

namespace FEmb

namespace CutSanity

open CategoryTheory Set Topology Simplicial Opposite
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

section General

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d}

/-! ### Height functions -/

/-- The wording of the source: a smooth function is a height function as soon as its
fiberwise-regular values contain an open subset of `ℝ × U` containing `{0} × U`. -/
theorem isHeightFunction_of_isOpen {h : X.redTotal → ℝ}
    (hs : ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ h) {V : Set (ℝ × X.redBase)} (hV : IsOpen V)
    (h0 : ({0} : Set ℝ) ×ˢ (univ : Set X.redBase) ⊆ V)
    (hreg : ∀ q ∈ V, X.IsFiberwiseRegularValueAt h q.1 q.2) : X.IsHeightFunction h :=
  ⟨hs, Filter.mem_of_superset (hV.mem_nhdsSet.2 h0) hreg⟩

/-- A height function is a smooth function for which some open subset of `ℝ × U` containing
`{0} × U` consists of fiberwise-regular values. -/
theorem isHeightFunction_iff_exists_isOpen (h : X.redTotal → ℝ) :
    X.IsHeightFunction h ↔ ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ h ∧
      ∃ V : Set (ℝ × X.redBase), IsOpen V ∧ ({0} : Set ℝ) ×ˢ (univ : Set X.redBase) ⊆ V ∧
        ∀ q ∈ V, X.IsFiberwiseRegularValueAt h q.1 q.2 := by
  constructor
  · rintro ⟨hs, hr⟩
    obtain ⟨V, hV, h0, hVs⟩ := mem_nhdsSet_iff_exists.1 hr
    exact ⟨hs, V, hV, h0, fun q hq => hVs hq⟩
  · rintro ⟨hs, V, hV, h0, hreg⟩
    exact isHeightFunction_of_isOpen hs hV h0 hreg

/-- The cuts are the source's: three subsets are the parts of a cut exactly when they are the sign
sets of a smooth function whose set of fiberwise-regular values is an open subset of `ℝ × U`
containing `{0} × U`. -/
theorem exists_cut_iff_exists_isOpen (lt eq gt : Set X.redTotal) :
    (∃ C : X.Cut, C.lt = lt ∧ C.eq = eq ∧ C.gt = gt) ↔
      ∃ h : X.redTotal → ℝ, ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ h ∧
        IsOpen {q : ℝ × X.redBase | X.IsFiberwiseRegularValueAt h q.1 q.2} ∧
        ({0} : Set ℝ) ×ˢ (univ : Set X.redBase) ⊆
          {q | X.IsFiberwiseRegularValueAt h q.1 q.2} ∧
        h ⁻¹' Iio 0 = lt ∧ h ⁻¹' {0} = eq ∧ h ⁻¹' Ioi 0 = gt := by
  constructor
  · rintro ⟨C, rfl, rfl, rfl⟩
    obtain ⟨h, hh⟩ := C.exists_height
    obtain ⟨h', hh', ho⟩ := hh.exists_isOpen
    exact ⟨h', hh'.1.1, ho, fun q hq => by
      obtain ⟨t, u⟩ := q
      obtain rfl : t = 0 := hq.1
      exact hh'.1.isFiberwiseRegularValueAt_zero u, hh'.2⟩
  · rintro ⟨h, hs, ho, h0, hsign⟩
    exact ⟨⟨lt, eq, gt, h, isHeightFunction_of_isOpen hs ho h0 fun q hq => hq, hsign⟩,
      rfl, rfl, rfl⟩

/-- The cut grids are the source's: tuples of cuts form a grid exactly when for every set `s` of
directions and every choice of a cut in each there is a smooth map to `ℝ^s` whose set of
fiberwise-regular values is open and contains `0`, each coordinate of which has the sign sets of
the chosen cut and an open set of fiberwise-regular values in `ℝ × U` containing `{0} × U`. -/
theorem exists_cutGrid_iff_exists_isOpen {m : Multisimplex d}
    (T : ∀ i, X.CutTuple (m i).len) :
    (∃ C : X.CutGrid m, C.tuple = T) ↔
      ∀ (s : Finset (Fin d)) (j : ∀ i, Fin ((m i).len + 1)),
        ∃ h : X.redTotal → (↥s → ℝ), ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ↥s → ℝ) ∞ h ∧
          IsOpen {t | X.IsFiberwiseRegularValue h t} ∧ X.IsFiberwiseRegularValue h 0 ∧
          ∀ i : s, X.IsHeightFunctionFor (fun x => h x i)
              (T i (j i)).lt (T i (j i)).eq (T i (j i)).gt ∧
            IsOpen {q : ℝ × X.redBase |
              X.IsFiberwiseRegularValueAt (fun x => h x i) q.1 q.2} := by
  constructor
  · rintro ⟨C, rfl⟩ s j
    obtain ⟨h, hh, hi⟩ := C.transversal s j
    obtain ⟨h', hh', ho, h0, hi'⟩ := hh.exists_isOpen hi
    exact ⟨h', hh'.1, ho, h0, hi'⟩
  · intro hT
    refine ⟨⟨T, fun s j => ?_⟩, rfl⟩
    obtain ⟨h, hs, ho, h0, hi⟩ := hT s j
    exact ⟨h, ⟨hs, ho.mem_nhds h0⟩, fun i => (hi i).1⟩

/-! ### The three parts of a cut -/

/-- The part below a cut is open. -/
theorem isOpen_lt (C : X.Cut) : IsOpen C.lt := by
  obtain ⟨h, ⟨hs, -⟩, hl, -, -⟩ := C.exists_height
  rw [← hl]
  exact isOpen_Iio.preimage hs.continuous

/-- The part above a cut is open. -/
theorem isOpen_gt (C : X.Cut) : IsOpen C.gt := by
  obtain ⟨h, ⟨hs, -⟩, -, -, hg⟩ := C.exists_height
  rw [← hg]
  exact isOpen_Ioi.preimage hs.continuous

/-- The middle part of a cut is closed. -/
theorem isClosed_eq (C : X.Cut) : IsClosed C.eq := by
  obtain ⟨h, ⟨hs, -⟩, -, he, -⟩ := C.exists_height
  rw [← he]
  exact isClosed_singleton.preimage hs.continuous

/-- The three parts of a cut cover the manifold. -/
theorem lt_union_eq_union_gt (C : X.Cut) : C.lt ∪ C.eq ∪ C.gt = univ := by
  obtain ⟨h, -, hl, he, hg⟩ := C.exists_height
  rw [← hl, ← he, ← hg]
  ext x
  simp only [mem_union, mem_preimage, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
  rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
  exacts [Or.inl (Or.inl h0), Or.inl (Or.inr h0), Or.inr h0]

/-- The part below a cut does not meet its middle part. -/
theorem disjoint_lt_eq (C : X.Cut) : Disjoint C.lt C.eq := by
  obtain ⟨h, -, hl, he, -⟩ := C.exists_height
  rw [← hl, ← he, Set.disjoint_left]
  intro x hx hx'
  exact absurd hx (by rw [mem_preimage, mem_singleton_iff.1 hx']; simp)

/-- The middle part of a cut does not meet the part above it. -/
theorem disjoint_eq_gt (C : X.Cut) : Disjoint C.eq C.gt := by
  obtain ⟨h, -, -, he, hg⟩ := C.exists_height
  rw [← he, ← hg, Set.disjoint_left]
  intro x hx hx'
  exact absurd hx' (by rw [mem_preimage, mem_singleton_iff.1 hx]; simp)

/-- The parts below and above a cut do not meet. -/
theorem disjoint_lt_gt (C : X.Cut) : Disjoint C.lt C.gt := by
  obtain ⟨h, -, hl, -, hg⟩ := C.exists_height
  rw [← hl, ← hg, Set.disjoint_left]
  intro x hx hx'
  exact lt_asymm (show h x < 0 from hx) (show 0 < h x from hx')

/-- The middle part of a cut lies in the closure of the part above it: the height is regular
along the middle part, so it has no local maximum there. -/
theorem eq_subset_closure_gt (C : X.Cut) : C.eq ⊆ closure C.gt := by
  intro x hx
  by_contra hcl
  obtain ⟨h, hh, hl, he, hg⟩ := C.exists_height
  have hx0 : h x = 0 := by rw [← he] at hx; exact hx
  refine hh.not_isLocalMax hx0 ?_
  have hU : (closure C.gt)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hcl
  filter_upwards [hU] with y hy
  rw [hx0]
  refine not_lt.1 fun hy' => hy (subset_closure ?_)
  rw [← hg]
  exact hy'

/-- A cut whose upper part is empty has an empty middle part. -/
theorem eq_eq_empty_of_gt_eq_empty (C : X.Cut) (h : C.gt = ∅) : C.eq = ∅ := by
  refine subset_empty_iff.1 fun x hx => ?_
  have := eq_subset_closure_gt C hx
  rwa [h, closure_empty] at this

/-- The middle part of a cut of a nonempty manifold is not the whole manifold. -/
theorem eq_ne_univ [Nonempty X.redTotal] (C : X.Cut) : C.eq ≠ univ := by
  intro h
  have hgt : C.gt = ∅ := by
    have := disjoint_eq_gt C
    rw [h] at this
    exact Set.univ_disjoint.1 this
  have := eq_eq_empty_of_gt_eq_empty C hgt
  rw [h] at this
  exact Set.univ_nonempty.ne_empty this

/-! ### The closed sides `C_≤` and `C_≥` of a cut -/

/-- The side `C_≤` of a cut is the complement of the part above it. -/
theorem leSet_eq_compl_gt (C : X.Cut) : C.leSet = C.gtᶜ := by
  ext x
  have hcov : x ∈ C.lt ∪ C.eq ∪ C.gt := by rw [lt_union_eq_union_gt]; trivial
  constructor
  · rintro (hx | hx) hx'
    · exact Set.disjoint_left.1 (disjoint_lt_gt C) hx hx'
    · exact Set.disjoint_left.1 (disjoint_eq_gt C) hx hx'
  · intro hx
    rcases hcov with hx' | hx'
    · exact hx'
    · exact absurd hx' hx

/-- The side `C_≥` of a cut is the complement of the part below it. -/
theorem geSet_eq_compl_lt (C : X.Cut) : C.geSet = C.ltᶜ := by
  ext x
  have hcov : x ∈ C.lt ∪ C.eq ∪ C.gt := by rw [lt_union_eq_union_gt]; trivial
  constructor
  · rintro (hx | hx) hx'
    · exact Set.disjoint_left.1 (disjoint_lt_gt C) hx' hx
    · exact Set.disjoint_left.1 (disjoint_lt_eq C) hx' hx
  · intro hx
    rcases hcov with (hx' | hx') | hx'
    · exact absurd hx' hx
    · exact Or.inr hx'
    · exact Or.inl hx'

/-- The two closed sides of a cut meet in its middle part. -/
theorem leSet_inter_geSet (C : X.Cut) : C.leSet ∩ C.geSet = C.eq := by
  ext x
  constructor
  · rintro ⟨hx | hx, hx' | hx'⟩
    · exact absurd hx' (Set.disjoint_left.1 (disjoint_lt_gt C) hx)
    · exact hx'
    · exact hx
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, Or.inr hx⟩

/-- The two closed sides of a cut cover the manifold. -/
theorem leSet_union_geSet (C : X.Cut) : C.leSet ∪ C.geSet = univ := by
  rw [geSet_eq_compl_lt]
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ C.lt
  · exact Or.inl (Or.inl hx)
  · exact Or.inr hx

/-- The closed sides of a cut are closed. -/
theorem isClosed_leSet (C : X.Cut) : IsClosed C.leSet := by
  rw [leSet_eq_compl_gt]
  exact (isOpen_gt C).isClosed_compl

theorem isClosed_geSet (C : X.Cut) : IsClosed C.geSet := by
  rw [geSet_eq_compl_lt]
  exact (isOpen_lt C).isClosed_compl

/-- The middle part of a cut lies in the closure of the part below it: the height has no local
minimum on the middle part. -/
theorem eq_subset_closure_lt (C : X.Cut) : C.eq ⊆ closure C.lt := by
  intro x hx
  by_contra hcl
  obtain ⟨h, hh, hl, he, hg⟩ := C.exists_height
  have hx0 : h x = 0 := by rw [← he] at hx; exact hx
  refine hh.not_isLocalMin hx0 ?_
  have hU : (closure C.lt)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hcl
  filter_upwards [hU] with y hy
  rw [hx0]
  refine not_lt.1 fun hy' => hy (subset_closure ?_)
  rw [← hl]
  exact hy'

/-- The side `C_≤` of a cut is the closure of the part below it. -/
theorem closure_lt (C : X.Cut) : closure C.lt = C.leSet :=
  Subset.antisymm (closure_minimal subset_union_left (isClosed_leSet C))
    (union_subset subset_closure (eq_subset_closure_lt C))

/-- The side `C_≥` of a cut is the closure of the part above it. -/
theorem closure_gt (C : X.Cut) : closure C.gt = C.geSet :=
  Subset.antisymm (closure_minimal subset_union_left (isClosed_geSet C))
    (union_subset subset_closure (eq_subset_closure_gt C))

/-- The middle part of a cut is the boundary of the part below it. -/
theorem frontier_lt (C : X.Cut) : frontier C.lt = C.eq := by
  rw [(isOpen_lt C).frontier_eq, closure_lt]
  ext x
  constructor
  · rintro ⟨hx | hx, hx'⟩
    · exact absurd hx hx'
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun hx' => Set.disjoint_left.1 (disjoint_lt_eq C) hx' hx⟩

/-- The middle part of a cut is the boundary of the part above it. -/
theorem frontier_gt (C : X.Cut) : frontier C.gt = C.eq := by
  rw [(isOpen_gt C).frontier_eq, closure_gt]
  ext x
  constructor
  · rintro ⟨hx | hx, hx'⟩
    · exact absurd hx hx'
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun hx' => Set.disjoint_left.1 (disjoint_eq_gt C) hx hx'⟩

end General

section Plane

/-! ### Cuts of the plane over the point -/

/-- The underlying manifold of the plane over the point is the plane: for the site of ordinary
manifolds the reduction is the identity. -/
theorem redTotal_planeOverPoint : planeOverPoint.redTotal = planeMan := rfl

/-- For the site of ordinary manifolds, the underlying manifold of `p : M → U` is `M`. -/
theorem redTotal_manSite {d : ℕ} (X : manSite.FEmb d) : X.redTotal = X.obj.obj.left := rfl

theorem nonempty_planeMan : Nonempty planeOverPoint.redTotal := ⟨planePoint 0 0⟩

/-- A smooth map on the plane whose differential is onto at every point has only regular values
on the one fibre of the plane over the point. -/
theorem isJointHeightFunction_of_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : planeMan → E} (hs : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ h)
    (hsurj : ∀ x w, ∃ v : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) 𝓘(ℝ, E) h x v = w) :
    planeOverPoint.IsJointHeightFunction h :=
  ⟨hs, Filter.univ_mem' fun _ _ x _ _ w =>
    let ⟨v, hv⟩ := hsurj x w
    ⟨v, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, hv⟩⟩

/-- A smooth function on the plane whose differential is nonzero at every point is a height
function of the plane over the point: every value is regular on the one fibre. -/
theorem isHeightFunction_of_surjective {h : planeMan → ℝ} (hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hsurj : ∀ x w, ∃ v : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h x v = w) :
    planeOverPoint.IsHeightFunction h :=
  isHeightFunction_of_mem_nhds hs (isJointHeightFunction_of_surjective hs hsurj).2

/-- Over the point the regularity of a height function is uniform: a function on the plane is a
height function of the plane over the point exactly when its regular values form a neighbourhood
of `0`. -/
theorem isHeightFunction_planeOverPoint_iff (h : planeMan → ℝ) :
    planeOverPoint.IsHeightFunction h ↔ planeOverPoint.IsJointHeightFunction h := by
  refine ⟨fun hh => ⟨hh.1, ?_⟩, fun hh => isHeightFunction_of_mem_nhds hh.1 hh.2⟩
  have h0 : {q : ℝ × planeOverPoint.redBase | planeOverPoint.IsFiberwiseRegularValueAt h q.1 q.2} ∈
      𝓝 ((0 : ℝ), (default : point)) := mem_nhdsSet_iff_forall.1 hh.2 _ ⟨rfl, trivial⟩
  have hc : Continuous fun t : ℝ => ((t, (default : point)) : ℝ × planeOverPoint.redBase) :=
    continuous_id.prodMk continuous_const
  refine Filter.mem_of_superset (hc.tendsto 0 h0) fun t ht u => ?_
  have hu : u = (default : point) := Subsingleton.elim (α := point) _ _
  rw [hu]
  exact ht

/-- The cut of the plane along the line on which the `i`-th coordinate is `a`, with the height
function `z ↦ zᵢ - a`.  For `i = 0` and `a = 0` it is the cut along the `y`-axis. -/
noncomputable def coordCut (i : Fin 2) (a : ℝ) : planeOverPoint.Cut where
  lt := {z : planeMan | planeCoord i z < a}
  eq := {z : planeMan | planeCoord i z = a}
  gt := {z : planeMan | a < planeCoord i z}
  exists_height := ⟨fun z : planeMan => planeCoord i z - a,
    isHeightFunction_of_surjective (contMDiff_planeCoord_sub i a)
      (exists_mfderiv_planeCoord_sub_eq i a),
    Set.ext fun z => sub_neg (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_eq_zero (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_pos (a := planeCoord i z) (b := a)⟩

/-- The cut of the plane along the `y`-axis: its three parts are the half planes `x < 0` and
`x > 0` and the axis `x = 0`. -/
theorem planePoint_mem_coordCut_zero_zero (a b : ℝ) :
    (planePoint a b ∈ (coordCut 0 0).lt ↔ a < 0) ∧ (planePoint a b ∈ (coordCut 0 0).eq ↔ a = 0) ∧
      (planePoint a b ∈ (coordCut 0 0).gt ↔ 0 < a) := by
  refine ⟨?_, ?_, ?_⟩
  · change planeCoord 0 (planePoint a b) < 0 ↔ a < 0
    rw [planeCoord_planePoint_zero]
  · change planeCoord 0 (planePoint a b) = 0 ↔ a = 0
    rw [planeCoord_planePoint_zero]
  · change 0 < planeCoord 0 (planePoint a b) ↔ 0 < a
    rw [planeCoord_planePoint_zero]

/-- The side `C_≤` of the cut along the line `zᵢ = a` is the closed half plane `zᵢ ≤ a`. -/
theorem leSet_coordCut (i : Fin 2) (a : ℝ) :
    (coordCut i a).leSet = {z : planeMan | planeCoord i z ≤ a} := by
  ext z
  exact (le_iff_lt_or_eq (a := planeCoord i z) (b := a)).symm

/-- The side `C_≥` of the cut along the line `zᵢ = a` is the closed half plane `a ≤ zᵢ`. -/
theorem geSet_coordCut (i : Fin 2) (a : ℝ) :
    (coordCut i a).geSet = {z : planeMan | a ≤ planeCoord i z} := by
  ext z
  exact ((le_iff_lt_or_eq (a := a) (b := planeCoord i z)).trans (or_congr Iff.rfl eq_comm)).symm

theorem exists_planeCoord_eq (i : Fin 2) (a : ℝ) : ∃ z : planeMan, planeCoord i z = a := by
  fin_cases i
  · exact ⟨planePoint a 0, planeCoord_planePoint_zero a 0⟩
  · exact ⟨planePoint 0 a, planeCoord_planePoint_one 0 a⟩

/-- The cuts along parallel lines are ordered as the lines are. -/
theorem coordCut_le_coordCut_iff (i : Fin 2) (a b : ℝ) : coordCut i a ≤ coordCut i b ↔ a ≤ b := by
  change (coordCut i a).leSet ⊆ (coordCut i b).leSet ↔ a ≤ b
  rw [leSet_coordCut, leSet_coordCut]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_planeCoord_eq i a
    have h' : planeCoord i z ≤ b := h (show planeCoord i z ≤ a from hz.le)
    rwa [hz] at h'
  · intro h z hz
    exact le_trans hz h

/-- The lines of two different cuts parallel to an axis are different. -/
theorem coordCut_injective (i : Fin 2) : Function.Injective (coordCut i) := fun a b h =>
  le_antisymm ((coordCut_le_coordCut_iff i a b).1 h.le) ((coordCut_le_coordCut_iff i b a).1 h.ge)

/-- No cut of the plane has the whole plane as its middle part: the zero function is not a
height function. -/
theorem not_exists_cut_eq_eq_univ : ¬ ∃ C : planeOverPoint.Cut, C.eq = univ := by
  rintro ⟨C, h⟩
  have := nonempty_planeMan
  exact eq_ne_univ C h

/-- No cut of the plane has the `y`-axis as its middle part and nothing above it: the function
`-x ^ 2` is not a height function. -/
theorem not_exists_cut_gt_eq_empty :
    ¬ ∃ C : planeOverPoint.Cut, C.gt = ∅ ∧ C.eq = {z : planeMan | planeCoord 0 z = 0} := by
  rintro ⟨C, h, h'⟩
  have h0 : planePoint 0 0 ∈ C.eq := by
    rw [h']
    exact planeCoord_planePoint_zero 0 0
  rw [eq_eq_empty_of_gt_eq_empty C h] at h0
  exact h0

/-! ### Cut tuples -/

section Tuple

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d} {n : ℕ}

/-- The region `C_[j,j]` is the middle part of the `j`-th cut. -/
theorem closedRegion_self (C : X.CutTuple n) (j : Fin (n + 1)) :
    C.closedRegion j j = (C j).eq := by
  rw [CutTuple.closedRegion, inter_comm, leSet_inter_geSet]

/-- The region `C_(j,j)` is empty. -/
theorem openRegion_self (C : X.CutTuple n) (j : Fin (n + 1)) : C.openRegion j j = ∅ := by
  rw [CutTuple.openRegion, inter_comm]
  exact (disjoint_lt_gt (C j)).inter_eq

/-- Nothing lies strictly between a later cut of a tuple and an earlier one: the cuts increase. -/
theorem openRegion_eq_empty_of_le (C : X.CutTuple n) {j j' : Fin (n + 1)} (h : j' ≤ j) :
    C.openRegion j j' = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h1 : x ∈ (C j).leSet := C.monotone h (Or.inl hx.2)
  rw [leSet_eq_compl_gt] at h1
  exact h1 hx.1

/-- The closed region from a later cut of a tuple to an earlier one is the common part of their
level sets. -/
theorem closedRegion_eq_inter_of_le (C : X.CutTuple n) {j j' : Fin (n + 1)} (h : j' ≤ j) :
    C.closedRegion j j' = (C j).eq ∩ (C j').eq := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have h1 : x ∈ (C j).leSet := C.monotone h hx'
    have h2 : x ∈ (C j').geSet := Cut.geSet_subset_geSet_of_le (C.monotone h) hx
    rw [← leSet_inter_geSet, ← leSet_inter_geSet]
    exact ⟨⟨h1, hx⟩, hx', h2⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨Or.inr hx, Or.inr hx'⟩

/-- The open region between two cuts lies in the closed one. -/
theorem openRegion_subset_closedRegion (C : X.CutTuple n) (j j' : Fin (n + 1)) :
    C.openRegion j j' ⊆ C.closedRegion j j' := fun _ hx => ⟨Or.inl hx.1, Or.inl hx.2⟩

/-- The closed region between two cuts is the union of the open one and the parts of it on the
two cuts. -/
theorem closedRegion_eq_union (C : X.CutTuple n) (j j' : Fin (n + 1)) :
    C.closedRegion j j' =
      C.openRegion j j' ∪ (C j).eq ∩ (C j').leSet ∪ (C j).geSet ∩ (C j').eq := by
  ext x
  constructor
  · rintro ⟨hx | hx, hx' | hx'⟩
    · exact Or.inl (Or.inl ⟨hx, hx'⟩)
    · exact Or.inr ⟨Or.inl hx, hx'⟩
    · exact Or.inl (Or.inr ⟨hx, Or.inl hx'⟩)
    · exact Or.inr ⟨Or.inr hx, hx'⟩
  · rintro ((hx | hx) | hx)
    · exact ⟨Or.inl hx.1, Or.inl hx.2⟩
    · exact ⟨Or.inr hx.1, hx.2⟩
    · exact ⟨hx.1, Or.inr hx.2⟩

/-- The closed region between two cuts is closed and the open one is open. -/
theorem isClosed_closedRegion (C : X.CutTuple n) (j j' : Fin (n + 1)) :
    IsClosed (C.closedRegion j j') :=
  (isClosed_geSet (C j)).inter (isClosed_leSet (C j'))

theorem isOpen_openRegion (C : X.CutTuple n) (j j' : Fin (n + 1)) :
    IsOpen (C.openRegion j j') :=
  (isOpen_gt (C j)).inter (isOpen_lt (C j'))

/-- The cuts of the tuple `C_⟨j,j+l⟩` are the cuts `C_j, …, C_{j+l}`. -/
theorem restrict_apply (C : X.CutTuple n) (j l : ℕ) (h : j + l ≤ n) (k : Fin (l + 1)) :
    C.restrict j l h k = C ⟨j + k, by have := k.isLt; omega⟩ := by
  change C ((SimplexCategory.subinterval j l h).toOrderHom k) = _
  congr 1
  ext
  change k.val + j = j + k.val
  omega

end Tuple

/-- The tuple of the cuts of the plane along the lines on which the `i`-th coordinate takes the
values `c 0 ≤ … ≤ c n`. -/
noncomputable def coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) :
    planeOverPoint.CutTuple n where
  toFun j := coordCut i (c j)
  monotone' _ _ h := (coordCut_le_coordCut_iff i _ _).2 (c.monotone h)

/-- The closed region between two parallel lines of the plane is the closed strip. -/
theorem closedRegion_coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) (j j' : Fin (n + 1)) :
    (coordTuple i c).closedRegion j j' =
      {z : planeMan | c j ≤ planeCoord i z ∧ planeCoord i z ≤ c j'} := by
  change (coordCut i (c j)).geSet ∩ (coordCut i (c j')).leSet = _
  rw [geSet_coordCut, leSet_coordCut]
  rfl

/-- The open region between two parallel lines of the plane is the open strip. -/
theorem openRegion_coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) (j j' : Fin (n + 1)) :
    (coordTuple i c).openRegion j j' =
      {z : planeMan | c j < planeCoord i z ∧ planeCoord i z < c j'} :=
  rfl

/-- The cuts of the subtuple `C_⟨j,j+l⟩` of a tuple of parallel lines of the plane are the lines
with the values `c j, …, c (j + l)`. -/
theorem restrict_coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) (j l : ℕ) (h : j + l ≤ n)
    (k : Fin (l + 1)) :
    (coordTuple i c).restrict j l h k = coordCut i (c ⟨j + k, by have := k.isLt; omega⟩) :=
  restrict_apply _ _ _ _ _

/-- The closed regions of the subtuple `C_⟨j,j+l⟩` of a tuple of parallel lines of the plane are
the closed strips between the lines with the values `c (j + a)` and `c (j + a')`. -/
theorem closedRegion_restrict_coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) (j l : ℕ)
    (h : j + l ≤ n) (a a' : Fin (l + 1)) :
    ((coordTuple i c).restrict j l h).closedRegion a a' =
      {z : planeMan | c ⟨j + a, by have := a.isLt; omega⟩ ≤ planeCoord i z ∧
        planeCoord i z ≤ c ⟨j + a', by have := a'.isLt; omega⟩} := by
  change ((coordTuple i c).restrict j l h a).geSet ∩ ((coordTuple i c).restrict j l h a').leSet = _
  rw [restrict_coordTuple, restrict_coordTuple, geSet_coordCut, leSet_coordCut]
  rfl

/-! ### Cut grids -/

section Grid

variable {S : StructuredManifoldSite} {d : ℕ} {X : S.FEmb d} {m : Multisimplex d}

/-- With no direction chosen the closed region is the whole manifold. -/
theorem closedRegion_empty (C : X.CutGrid m) (j j' : ∀ i, Fin ((m i).len + 1)) :
    C.closedRegion ∅ j j' = univ := by
  simp [CutGrid.closedRegion]

/-- With one direction chosen the closed region is the closed region of its cut tuple. -/
theorem closedRegion_singleton (C : X.CutGrid m) (i : Fin d)
    (j j' : ∀ i, Fin ((m i).len + 1)) :
    C.closedRegion {i} j j' = (C.tuple i).closedRegion (j i) (j' i) := by
  simp [CutGrid.closedRegion]

/-- The closed region of a union of sets of directions is the intersection of the closed
regions. -/
theorem closedRegion_union (C : X.CutGrid m) (s t : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) :
    C.closedRegion (s ∪ t) j j' = C.closedRegion s j j' ∩ C.closedRegion t j j' := by
  ext x
  simp only [CutGrid.closedRegion, mem_iInter, mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

/-- With no direction chosen the open region is the whole manifold. -/
theorem openRegion_empty (C : X.CutGrid m) (j j' : ∀ i, Fin ((m i).len + 1)) :
    C.openRegion ∅ j j' = univ := by
  simp [CutGrid.openRegion]

/-- With one direction chosen the open region is the open region of its cut tuple. -/
theorem openRegion_singleton (C : X.CutGrid m) (i : Fin d)
    (j j' : ∀ i, Fin ((m i).len + 1)) :
    C.openRegion {i} j j' = (C.tuple i).openRegion (j i) (j' i) := by
  simp [CutGrid.openRegion]

/-- The regions of a cut grid depend only on the indices in the chosen directions. -/
theorem closedRegion_congr (C : X.CutGrid m) (s : Finset (Fin d))
    {j₁ j₂ j₁' j₂' : ∀ i, Fin ((m i).len + 1)} (h : ∀ i ∈ s, j₁ i = j₂ i)
    (h' : ∀ i ∈ s, j₁' i = j₂' i) : C.closedRegion s j₁ j₁' = C.closedRegion s j₂ j₂' :=
  iInter₂_congr fun i hi => by rw [h i hi, h' i hi]

theorem openRegion_congr (C : X.CutGrid m) (s : Finset (Fin d))
    {j₁ j₂ j₁' j₂' : ∀ i, Fin ((m i).len + 1)} (h : ∀ i ∈ s, j₁ i = j₂ i)
    (h' : ∀ i ∈ s, j₁' i = j₂' i) : C.openRegion s j₁ j₁' = C.openRegion s j₂ j₂' :=
  iInter₂_congr fun i hi => by rw [h i hi, h' i hi]

/-- The open region of a cut grid lies in the closed one. -/
theorem openRegion_subset_closedRegion_grid (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) : C.openRegion s j j' ⊆ C.closedRegion s j j' := by
  intro x hx
  simp only [CutGrid.openRegion, CutGrid.closedRegion, mem_iInter] at hx ⊢
  exact fun i hi => openRegion_subset_closedRegion _ _ _ (hx i hi)

/-- The closed regions of a cut grid are closed. -/
theorem isClosed_closedRegion_grid (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) : IsClosed (C.closedRegion s j j') :=
  isClosed_biInter fun i _ => isClosed_closedRegion (C.tuple i) (j i) (j' i)

/-- The open regions of a cut grid are open. -/
theorem isOpen_openRegion_grid (C : X.CutGrid m) (s : Finset (Fin d))
    (j j' : ∀ i, Fin ((m i).len + 1)) : IsOpen (C.openRegion s j j') :=
  isOpen_biInter_finset fun i _ => isOpen_openRegion (C.tuple i) (j i) (j' i)

/-- The cuts of the grid `C_⟨j,j+l⟩` are the cuts `C^i_{j_i}, …, C^i_{j_i+l_i}` of `C`. -/
theorem restrict_tuple_apply (C : X.CutGrid m) (j l : Fin d → ℕ)
    (h : ∀ i, j i + l i ≤ (m i).len) (i : Fin d) (k : Fin (l i + 1)) :
    (C.restrict j l h).tuple i k = C.tuple i ⟨j i + k, by have := h i; have := k.isLt; omega⟩ := by
  change C.tuple i ((SimplexCategory.subinterval (j i) (l i) (h i)).toOrderHom k) = _
  congr 1
  ext
  change k.val + j i = j i + k.val
  omega

/-- The closed regions of the grid `C_⟨j,j+l⟩` are closed regions of `C`. -/
theorem closedRegion_restrict (C : X.CutGrid m) (j l : Fin d → ℕ)
    (h : ∀ i, j i + l i ≤ (m i).len) (s : Finset (Fin d)) (a a' : ∀ i, Fin (l i + 1)) :
    (C.restrict j l h).closedRegion s a a' =
      C.closedRegion s (fun i => ⟨j i + a i, by have := h i; have := (a i).isLt; omega⟩)
        (fun i => ⟨j i + a' i, by have := h i; have := (a' i).isLt; omega⟩) := by
  simp only [CutGrid.closedRegion, CutTuple.closedRegion, restrict_tuple_apply]

/-- A cut grid is compact as soon as its closed regions in all directions are compact. -/
theorem isCompact_of_isCompact_closedRegion (C : X.CutGrid m)
    (hC : ∀ j j' : ∀ i, Fin ((m i).len + 1), IsCompact (C.closedRegion Finset.univ j j')) :
    C.IsCompact := by
  intro j j' _
  have : CompactSpace ↥(C.closedRegion Finset.univ j j') := isCompact_iff_compactSpace.1 (hC j j')
  exact Continuous.isProperMap
    ((ContMDiffMap.contMDiff X.redProj).continuous.comp continuous_subtype_val)

/-- Every cut grid on a compact manifold is compact. -/
theorem isCompact_of_compactSpace [CompactSpace X.redTotal] (C : X.CutGrid m) : C.IsCompact :=
  isCompact_of_isCompact_closedRegion C fun j j' => (isClosed_closedRegion_grid C _ j j').isCompact

/-- Over a compact base, the closed regions in all directions of a compact cut grid are
compact. -/
theorem isCompact_closedRegion_of_isCompact [CompactSpace X.redBase] {C : X.CutGrid m}
    (hC : C.IsCompact) (j j' : ∀ i, Fin ((m i).len + 1)) (hjj' : ∀ i, j i ≤ j' i) :
    IsCompact (C.closedRegion Finset.univ j j') := by
  have h := (hC j j' hjj').isCompact_preimage isCompact_univ
  rw [preimage_univ] at h
  exact isCompact_iff_isCompact_univ.2 h

end Grid

/-- A family of coordinates of the plane shifted by constants is a height function of the plane
over the point when two members of the family which use the same coordinate have different
constants: if the coordinates are distinct all values are regular, and otherwise no point is
sent near `0`. -/
theorem isJointHeightFunction_planeLevels {ι : Type} [Fintype ι] (k : ι → Fin 2) (c : ι → ℝ)
    (hkc : ∀ i i', i ≠ i' → k i = k i' → c i ≠ c i') :
    planeOverPoint.IsJointHeightFunction (planeLevels k c) := by
  by_cases hinj : Function.Injective k
  · exact isJointHeightFunction_of_surjective (contMDiff_planeLevels k c)
      (exists_mfderiv_planeLevels_eq hinj c)
  · obtain ⟨i, i', hkk, hne⟩ : ∃ i i', k i = k i' ∧ i ≠ i' := by
      simpa [Function.Injective] using hinj
    have hc := hkc i i' hne hkk
    refine ⟨contMDiff_planeLevels k c, Filter.mem_of_superset
      (Metric.ball_mem_nhds (0 : ι → ℝ) (half_pos (abs_pos.2 (sub_ne_zero.2 hc)))) ?_⟩
    intro t ht _ x _ hx
    exfalso
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h1 : planeCoord (k i) x - c i = t i := congrFun hx i
    have h2 : planeCoord (k i') x - c i' = t i' := congrFun hx i'
    rw [← hkk] at h2
    have h3 : c i - c i' = t i' - t i := by linarith
    have h4 : |t i| ≤ ‖t‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm t i
    have h5 : |t i'| ≤ ‖t‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm t i'
    have h6 : |c i - c i'| ≤ |t i'| + |t i| := by rw [h3]; exact abs_sub _ _
    linarith

/-- The grid of the lines of the plane parallel to the axes: in the direction `i` the plane is
cut along the lines on which the coordinate `k i` takes the values `c i 0 ≤ … ≤ c i (m i)`.
When the two directions use the same coordinate their lines are supposed to be different (they
do not meet then, so they are transverse). -/
noncomputable def coordGrid (m : Multisimplex 2) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j') :
    planeOverPoint.CutGrid m where
  tuple i := coordTuple (k i) (c i)
  transversal s j := ⟨planeLevels (fun i : ↥s => k i) (fun i : ↥s => c i (j i)),
    isJointHeightFunction_planeLevels _ _ (by
      rintro ⟨i, hi⟩ ⟨i', hi'⟩ hne hkk
      have hne' : i ≠ i' := fun h => hne (Subtype.ext h)
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · obtain rfl | rfl : i' = 0 ∨ i' = 1 := by fin_cases i' <;> simp
        · exact absurd rfl hne'
        · exact hk hkk _ _
      · obtain rfl | rfl : i' = 0 ∨ i' = 1 := by fin_cases i' <;> simp
        · exact (hk hkk.symm _ _).symm
        · exact absurd rfl hne'),
    fun i => ⟨isHeightFunction_of_surjective (contMDiff_planeCoord_sub _ _)
        (exists_mfderiv_planeCoord_sub_eq _ _),
      Set.ext fun z => sub_neg (a := planeCoord (k i) z) (b := c i (j i)),
      Set.ext fun z => sub_eq_zero (a := planeCoord (k i) z) (b := c i (j i)),
      Set.ext fun z => sub_pos (a := planeCoord (k i) z) (b := c i (j i))⟩⟩

/-- The closed regions of a grid of lines parallel to the axes are the closed boxes. -/
theorem closedRegion_coordGrid (m : Multisimplex 2) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j')
    (s : Finset (Fin 2)) (j j' : ∀ i, Fin ((m i).len + 1)) :
    (coordGrid m k c hk).closedRegion s j j' =
      {z : planeMan |
        ∀ i ∈ s, c i (j i) ≤ planeCoord (k i) z ∧ planeCoord (k i) z ≤ c i (j' i)} := by
  ext z
  change z ∈ ⋂ i ∈ s, (coordTuple (k i) (c i)).closedRegion (j i) (j' i) ↔ _
  rw [mem_iInter₂]
  refine forall₂_congr fun i _ => ?_
  rw [closedRegion_coordTuple]
  rfl

/-- The open regions of a grid of lines parallel to the axes are the open boxes. -/
theorem openRegion_coordGrid (m : Multisimplex 2) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j')
    (s : Finset (Fin 2)) (j j' : ∀ i, Fin ((m i).len + 1)) :
    (coordGrid m k c hk).openRegion s j j' =
      {z : planeMan |
        ∀ i ∈ s, c i (j i) < planeCoord (k i) z ∧ planeCoord (k i) z < c i (j' i)} := by
  ext z
  change z ∈ ⋂ i ∈ s, (coordTuple (k i) (c i)).openRegion (j i) (j' i) ↔ _
  rw [mem_iInter₂]
  refine forall₂_congr fun i _ => ?_
  rw [openRegion_coordTuple]
  rfl

/-! ### Compact grids of the plane -/

/-- The plane with its two coordinates is the product of two lines. -/
noncomputable def planeHomeomorph : planeMan ≃ₜ (Fin 2 → ℝ) :=
  planeDiffeo.toHomeomorph.trans (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph

theorem planeHomeomorph_apply (z : planeMan) (l : Fin 2) :
    planeHomeomorph z l = planeCoord l z := rfl

/-- A grid of lines of the plane parallel to the two axes is compact: its closed regions are
closed boxes. -/
theorem isCompact_coordGrid (m : Multisimplex 2) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j')
    (hinj : Function.Injective k) : (coordGrid m k c hk).IsCompact := by
  refine isCompact_of_isCompact_closedRegion _ fun j j' => ?_
  have hsurj : Function.Surjective k := Finite.surjective_of_injective hinj
  have hK : IsCompact (Set.pi univ fun l : Fin 2 =>
      Icc (c (Function.surjInv hsurj l) (j (Function.surjInv hsurj l)))
        (c (Function.surjInv hsurj l) (j' (Function.surjInv hsurj l)))) :=
    isCompact_univ_pi fun l => isCompact_Icc
  refine (planeHomeomorph.isCompact_preimage.2 hK).of_isClosed_subset
    (isClosed_closedRegion_grid _ _ j j') ?_
  rw [closedRegion_coordGrid]
  intro z hz l _
  have h := hz (Function.surjInv hsurj l) (Finset.mem_univ _)
  rw [Function.surjInv_eq hsurj l] at h
  exact h

/-- The levels of the strip grid: the lines `x = 0` and `x = 1` in the direction `0`, and twice
the line `x = 1 / 2` in the direction `1`. -/
noncomputable def stripLevels (i : Fin 2) : Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ :=
  if i = 0 then ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  else ⟨fun _ => 1 / 2, fun _ _ _ => le_rfl⟩

/-- The strip grid: the plane is cut in the direction `0` along the lines `x = 0` and `x = 1`
and in the direction `1` along the line `x = 1 / 2`, which does not meet them. -/
noncomputable def stripGrid : planeOverPoint.CutGrid fun _ => ⦋1⦌ :=
  coordGrid (fun _ => ⦋1⦌) (fun _ => 0) stripLevels (by
    intro _ j j'
    change ((j : ℕ) : ℝ) ≠ 1 / 2
    intro h
    have h2 : ((2 * (j : ℕ) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega)

/-- The strip grid is not compact: the region between the lines `x = 0` and `x = 1` which lies
on the line `x = 1 / 2` is this whole line. -/
theorem not_isCompact_stripGrid : ¬ stripGrid.IsCompact := by
  intro hC
  have : CompactSpace planeOverPoint.redBase := inferInstanceAs (CompactSpace point)
  have h := isCompact_closedRegion_of_isCompact hC (fun _ => 0) (fun _ => 1)
    (fun _ => Fin.zero_le _)
  rw [stripGrid, closedRegion_coordGrid] at h
  have himg := h.image (continuous_planeCoord 1)
  have hu : planeCoord 1 '' {z : planeMan | ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      stripLevels i 0 ≤ planeCoord 0 z ∧ planeCoord 0 z ≤ stripLevels i 1} = univ := by
    refine eq_univ_of_forall fun t => ⟨planePoint (1 / 2) t, fun i _ => ?_,
      planeCoord_planePoint_one _ t⟩
    rw [planeCoord_planePoint_zero]
    fin_cases i
    · change ((0 : ℕ) : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ ((1 : ℕ) : ℝ)
      norm_num
    · change (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2
      exact ⟨le_rfl, le_rfl⟩
  exact noncompact_univ ℝ ((congrArg IsCompact hu).mp himg)

/-! ### Globular grids of the plane -/

/-- The grid of the lines of the plane parallel to the two axes: the direction `0` is cut along
the vertical lines `x = c 0 j` and the direction `1` along the horizontal lines `y = c 1 j`. -/
noncomputable def boxGrid (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    planeOverPoint.CutGrid m :=
  coordGrid m id c fun h => absurd h (by decide)

/-- A grid of vertical and horizontal lines is compact. -/
theorem isCompact_boxGrid (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (boxGrid m c).IsCompact :=
  isCompact_coordGrid m id c _ Function.injective_id

/-- A grid of vertical and horizontal lines is globular exactly when its horizontal lines
coincide: near the vertical lines all the cuts of the second direction have to agree. -/
theorem isGlobular_boxGrid_iff (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (boxGrid m c).IsGlobular ↔ ∀ l, c 1 l = c 1 0 := by
  constructor
  · intro hG l
    obtain ⟨N, -, hcore, hagree⟩ := hG 0 0
    have hp : planePoint (c 0 0) (c 1 l) ∈ N := by
      refine hcore ⟨planeCoord_planePoint_zero _ _, ?_⟩
      refine mem_iInter₂.2 fun k hk0 => ?_
      obtain rfl : k = 1 := by fin_cases k <;> simp_all
      change planePoint (c 0 0) (c 1 l) ∈ (coordTuple 1 (c 1)).closedRegion 0 (Fin.last _)
      rw [closedRegion_coordTuple]
      change c 1 0 ≤ planeCoord 1 (planePoint (c 0 0) (c 1 l)) ∧
        planeCoord 1 (planePoint (c 0 0) (c 1 l)) ≤ c 1 (Fin.last _)
      rw [planeCoord_planePoint_one]
      exact ⟨(c 1).monotone (Fin.zero_le _), (c 1).monotone (Fin.le_last _)⟩
    have hle : planePoint (c 0 0) (c 1 l) ∈ (coordCut 1 (c 1 l)).leSet ∩ N := by
      refine ⟨?_, hp⟩
      rw [leSet_coordCut]
      exact (planeCoord_planePoint_one _ _).le
    have h1 : (coordCut 1 (c 1 l)).leSet ∩ N = (coordCut 1 (c 1 0)).leSet ∩ N :=
      (hagree 1 (by decide) l).1
    rw [h1, leSet_coordCut] at hle
    have h2 : planeCoord 1 (planePoint (c 0 0) (c 1 l)) ≤ c 1 0 := hle.1
    rw [planeCoord_planePoint_one] at h2
    exact le_antisymm h2 ((c 1).monotone (Fin.zero_le _))
  · intro hconst i j
    refine ⟨univ, isOpen_univ, subset_univ _, fun k hik l => ?_⟩
    obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd hik (Fin.not_lt_zero i)
      · rfl
    have e : (boxGrid m c).tuple 1 l = (boxGrid m c).tuple 1 0 :=
      congrArg (coordCut 1) (hconst l)
    rw [e]
    exact ⟨rfl, rfl⟩

/-! ### Transversality -/

/-- In a cut grid of the plane, a cut with a nonempty middle part is not a cut of both
directions: along it the two height functions would have the same sign, and a map to the plane
whose two components have the same sign is not regular at their common zeros. -/
theorem tuple_zero_ne_tuple_one {m : Multisimplex 2} (C : planeOverPoint.CutGrid m)
    (j : ∀ i, Fin ((m i).len + 1)) (hne : (C.tuple 0 (j 0)).eq.Nonempty) :
    C.tuple 0 (j 0) ≠ C.tuple 1 (j 1) := by
  intro heq
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h, hreg, hfor⟩ := C.transversal Finset.univ j
  obtain ⟨⟨hs0, -⟩, -, he0, hg0⟩ := hfor ⟨0, Finset.mem_univ _⟩
  obtain ⟨⟨hs1, -⟩, hl1, he1, -⟩ := hfor ⟨1, Finset.mem_univ _⟩
  have hx0 : h x ⟨0, Finset.mem_univ _⟩ = 0 := (Set.ext_iff.1 he0 x).2 hx
  have hx1 : h x ⟨1, Finset.mem_univ _⟩ = 0 := (Set.ext_iff.1 he1 x).2 (heq ▸ hx)
  have hzero : h x = 0 := by
    funext i
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact hx0
    · exact hx1
  obtain ⟨v, -, hv⟩ := mem_of_mem_nhds hreg.2 _ x rfl hzero
    (fun i => if i = ⟨0, Finset.mem_univ _⟩ then 1 else -1)
  have hne01 : (⟨1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin 2))) ≠
      ⟨0, Finset.mem_univ _⟩ := fun e => absurd (congrArg Subtype.val e) (by decide)
  let g₀ : planeMan → ℝ := fun z => h z ⟨0, Finset.mem_univ _⟩
  let g₁ : planeMan → ℝ := fun z => h z ⟨1, Finset.mem_univ _⟩
  have hv0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₀ x v = (1 : ℝ) :=
    (mfderiv_pi_apply (M := planeMan) hreg.1 x v _).symm.trans
      ((congrFun hv _).trans (if_pos rfl))
  have hv1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₁ x v = (-1 : ℝ) :=
    (mfderiv_pi_apply (M := planeMan) hreg.1 x v _).symm.trans
      ((congrFun hv _).trans (if_neg hne01))
  obtain ⟨y, hy0, hy1⟩ := exists_pos_and_neg_of_mfderiv (g₀ := g₀) (g₁ := g₁) hs0 hs1 hx0 hx1 v
    (hv0 ▸ one_pos) (hv1 ▸ neg_one_lt_zero)
  have hygt : y ∈ (C.tuple 0 (j 0)).gt := (Set.ext_iff.1 hg0 y).1 hy0
  have hylt : y ∈ (C.tuple 1 (j 1)).lt := (Set.ext_iff.1 hl1 y).1 hy1
  rw [heq] at hygt
  exact Set.disjoint_left.1 (disjoint_lt_gt _) hylt hygt

/-- There is no cut grid of the plane both of whose directions are cut along the `y`-axis. -/
theorem not_exists_cutGrid_tuple_eq_coordCut :
    ¬ ∃ C : planeOverPoint.CutGrid fun _ => ⦋0⦌,
      C.tuple 0 0 = coordCut 0 0 ∧ C.tuple 1 0 = coordCut 0 0 := by
  rintro ⟨C, h0, h1⟩
  refine tuple_zero_ne_tuple_one C (fun _ => 0) ?_ (h0.trans h1.symm)
  rw [h0]
  exact ⟨planePoint 0 0, planeCoord_planePoint_zero 0 0⟩

/-! ### The plane over the line -/

/-- The underlying map of the plane over the line is the second coordinate. -/
theorem redProj_planeOverLine : planeOverLine.redProj = planeToLine 1 := rfl

/-- Fiberwise-regular values over the line, in coordinates: `(t, u)` is a fiberwise-regular value
of a smooth function `g` on the plane exactly when the derivative of `g` along the first
coordinate does not vanish at the points of the horizontal line over `u` at which `g` is `t`. -/
theorem isFiberwiseRegularValueAt_planeOverLine_iff {g : planeMan → ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g) {g' : planeMan → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hg' : ∀ x, HasFDerivAt (g ∘ planeDiffeo.symm) (g' x) (planeDiffeo x)) (t : ℝ) (u : line) :
    planeOverLine.IsFiberwiseRegularValueAt g t u ↔
      ∀ x, planeCoord 1 x = lineCoord u → g x = t → g' x (EuclideanSpace.single 0 1) ≠ 0 := by
  have hvert : ∀ (x : planeMan) (v : TangentSpace (𝓡 2) x),
      mfderiv (𝓡 2) (𝓡 line.dim) (planeToLine 1) x v = 0 →
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v =
          EuclideanSpace.proj (𝕜 := ℝ) 0 (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) *
            g' x (EuclideanSpace.single 0 1) := by
    intro x v hv
    rw [mfderiv_planeToLine_eq_zero_iff] at hv
    rw [mfderiv_eq_of_hasFDerivAt hg (hg' x) v]
    have e : ∀ y : EuclideanSpace ℝ (Fin 2), EuclideanSpace.proj (𝕜 := ℝ) 1 y = 0 →
        g' x y = EuclideanSpace.proj (𝕜 := ℝ) 0 y * g' x (EuclideanSpace.single 0 1) := by
      intro y hy
      have ey : y = EuclideanSpace.proj (𝕜 := ℝ) 0 y •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) := by
        ext i
        fin_cases i
        · simp
        · simpa using hy
      conv_lhs => rw [ey]
      rw [map_smul, smul_eq_mul]
    exact e _ hv
  constructor
  · intro h x hx hxt h0
    obtain ⟨v, hv, hv1⟩ := h x ((planeToLine_eq_iff 1 x u).2 hx) hxt 1
    have hv1' : @Eq ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v) 1 := hv1
    rw [hvert x v hv, h0, mul_zero] at hv1'
    exact zero_ne_one hv1'
  · intro h (x : planeMan) (hx : planeToLine 1 x = u) hxt w
    have hD := h x ((planeToLine_eq_iff 1 x u).1 hx) hxt
    obtain ⟨v, hv⟩ := exists_mfderiv_planeDiffeo_eq x
      ((w / g' x (EuclideanSpace.single 0 1)) • EuclideanSpace.single 0 1)
    have hv0 : mfderiv (𝓡 2) (𝓡 line.dim) (planeToLine 1) x v = 0 := by
      rw [mfderiv_planeToLine_eq_zero_iff, hv]
      simp
    have key : @Eq ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g x v) w := by
      rw [hvert x v hv0, hv]
      simp [div_mul_cancel₀ _ hD]
    exact ⟨v, hv0, key⟩

/-- Over the line, the first coordinate shifted by a constant is a height function of the plane:
every value is regular on every horizontal line. -/
theorem isHeightFunction_planeCoord_zero_sub (a : ℝ) :
    planeOverLine.IsHeightFunction fun z : planeMan => planeCoord 0 z - a :=
  ⟨contMDiff_planeCoord_sub 0 a, Filter.univ_mem' fun q =>
    (isFiberwiseRegularValueAt_planeOverLine_iff (contMDiff_planeCoord_sub 0 a)
      (hasFDerivAt_planeCoord_sub 0 a) q.1 q.2).2 fun x _ _ => by simp⟩

/-- The cut of the plane over the line along the vertical line on which the first coordinate is
`a`: it meets every fibre, a horizontal line, in one point. -/
noncomputable def vertCut (a : ℝ) : planeOverLine.Cut where
  lt := {z : planeMan | planeCoord 0 z < a}
  eq := {z : planeMan | planeCoord 0 z = a}
  gt := {z : planeMan | a < planeCoord 0 z}
  exists_height := ⟨fun z : planeMan => planeCoord 0 z - a, isHeightFunction_planeCoord_zero_sub a,
    Set.ext fun z => sub_neg (a := planeCoord 0 z) (b := a),
    Set.ext fun z => sub_eq_zero (a := planeCoord 0 z) (b := a),
    Set.ext fun z => sub_pos (a := planeCoord 0 z) (b := a)⟩

/-- No cut of the plane over the line has a fibre as its middle part: a height function is
regular along the fibres, whereas a function vanishing on a fibre has no derivative along it. -/
theorem not_exists_cut_eq_eq_fiber (b : ℝ) :
    ¬ ∃ C : planeOverLine.Cut, C.eq = {z : planeMan | planeCoord 1 z = b} := by
  rintro ⟨C, hC⟩
  obtain ⟨h, hh, -, he, -⟩ := C.exists_height
  have hmem : ∀ z : planeMan, planeCoord 1 z = b → h z = 0 := fun z hz => by
    have : z ∈ h ⁻¹' {0} := by rw [he, hC]; exact hz
    exact this
  have hx1 : planeCoord 1 (planePoint 0 b) = lineCoord (linePoint b) := by
    rw [planeCoord_planePoint_one, lineCoord_linePoint]
  refine (isFiberwiseRegularValueAt_planeOverLine_iff hh.1 (hasFDerivAt_comp_planeDiffeo_symm hh.1)
    0 (linePoint b)).1 (hh.isFiberwiseRegularValueAt_zero _) (planePoint 0 b) hx1
    (hmem _ (planeCoord_planePoint_one 0 b)) ?_
  refine eq_zero_of_hasFDerivAt_of_forall_eq_zero
    (hasFDerivAt_comp_planeDiffeo_symm hh.1 (planePoint 0 b)) fun s => hmem _ ?_
  simp [planeCoord, planePoint]

/-- The fiberwise-regular values of `x ^ 2 - exp y` over the line: on the horizontal line at
height `b` every value but the minimum `-exp b` is regular. -/
theorem isFiberwiseRegularValueAt_sqSubExp_iff (t : ℝ) (u : line) :
    planeOverLine.IsFiberwiseRegularValueAt sqSubExp t u ↔ t ≠ -Real.exp (lineCoord u) := by
  rw [isFiberwiseRegularValueAt_planeOverLine_iff contMDiff_sqSubExp hasFDerivAt_sqSubExp]
  constructor
  · rintro h rfl
    refine h (planePoint 0 (lineCoord u)) (planeCoord_planePoint_one _ _) ?_ ?_
    · simp [sqSubExp]
    · simp
  · intro h x hx hxt h0
    have hx0 : planeCoord 0 x = 0 := by simpa using h0
    apply h
    rw [← hxt, sqSubExp, hx0, hx]
    simp

/-- The function `x ^ 2 - exp y` is a height function of the plane over the line: its
fiberwise-regular values are the pairs `(t, u)` off the graph of `-exp`, an open set
containing `{0} × U`. -/
theorem isHeightFunction_sqSubExp : planeOverLine.IsHeightFunction sqSubExp := by
  refine isHeightFunction_of_isOpen contMDiff_sqSubExp
    (V := {q : ℝ × line | q.1 ≠ -Real.exp (lineCoord q.2)}) ?_ ?_
    fun q hq => (isFiberwiseRegularValueAt_sqSubExp_iff q.1 q.2).2 hq
  · exact isOpen_ne_fun continuous_fst
      (Real.continuous_exp.comp (contMDiff_lineCoord.continuous.comp continuous_snd)).neg
  · rintro ⟨t, u⟩ ⟨ht, -⟩
    obtain rfl : t = 0 := ht
    exact (neg_ne_zero.2 (Real.exp_pos _).ne').symm

/-- The values of `x ^ 2 - exp y` which are regular on all fibres over the line are the
nonnegative numbers. -/
theorem isFiberwiseRegularValue_sqSubExp_iff (t : ℝ) :
    planeOverLine.IsFiberwiseRegularValue sqSubExp t ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra ht
    push Not at ht
    refine (isFiberwiseRegularValueAt_sqSubExp_iff t (linePoint (Real.log (-t)))).1 (h _) ?_
    rw [lineCoord_linePoint, Real.exp_log (neg_pos.2 ht), neg_neg]
  · intro ht u
    refine (isFiberwiseRegularValueAt_sqSubExp_iff t u).2 fun h => ?_
    have := Real.exp_pos (lineCoord u)
    linarith

/-- The regularity of a height function is not uniform over the base: `x ^ 2 - exp y` is a height
function of the plane over the line, but no neighbourhood of `0` consists of values which are
regular on all fibres. -/
theorem not_isJointHeightFunction_sqSubExp : ¬ planeOverLine.IsJointHeightFunction sqSubExp := by
  rintro ⟨-, h⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  have h2 : l / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have := (isFiberwiseRegularValue_sqSubExp_iff (l / 2)).1 (hlr h2)
  linarith

/-- The value `0` is regular on every fibre for `exp (-x) + y ^ 2 * exp x`, which is positive. -/
theorem isFiberwiseRegularValueAt_expAddSqMulExp_zero (u : line) :
    planeOverLine.IsFiberwiseRegularValueAt expAddSqMulExp 0 u :=
  fun x _ hx => absurd hx (expAddSqMulExp_pos x).ne'

/-- On the horizontal line at height `s > 0` the function `exp (-x) + y ^ 2 * exp x` has the
critical value `2 * s`. -/
theorem not_isFiberwiseRegularValueAt_expAddSqMulExp {s : ℝ} (hs : 0 < s) :
    ¬ planeOverLine.IsFiberwiseRegularValueAt expAddSqMulExp (2 * s) (linePoint s) := by
  rw [isFiberwiseRegularValueAt_planeOverLine_iff contMDiff_expAddSqMulExp
    hasFDerivAt_expAddSqMulExp]
  intro h
  refine h (planePoint (-Real.log s) s) ?_ ?_ ?_
  · rw [planeCoord_planePoint_one, lineCoord_linePoint]
  · simp only [expAddSqMulExp, planeCoord_planePoint_zero, planeCoord_planePoint_one, neg_neg,
      Real.exp_log hs, Real.exp_neg]
    field_simp
    ring
  · simp only [planeCoord_planePoint_zero, planeCoord_planePoint_one, neg_neg, Real.exp_log hs,
      Real.exp_neg]
    simp
    field_simp
    ring

/-- Regularity of the value `0` on each fibre does not make a height function: for
`exp (-x) + y ^ 2 * exp x` the value `0` is regular on every fibre, but the critical values
`2 * s` on the fibres at the heights `s > 0` accumulate at `0`. -/
theorem not_isHeightFunction_expAddSqMulExp :
    ¬ planeOverLine.IsHeightFunction expAddSqMulExp := by
  intro hh
  have h0 : {q : ℝ × planeOverLine.redBase |
      planeOverLine.IsFiberwiseRegularValueAt expAddSqMulExp q.1 q.2} ∈
      𝓝 ((0 : ℝ), linePoint 0) := mem_nhdsSet_iff_forall.1 hh.2 _ ⟨rfl, trivial⟩
  have hc : Continuous fun s : ℝ => ((2 * s, linePoint s) : ℝ × planeOverLine.redBase) :=
    (continuous_const.mul continuous_id).prodMk contMDiff_linePoint.continuous
  have ht : Filter.Tendsto (fun s : ℝ => ((2 * s, linePoint s) : ℝ × planeOverLine.redBase))
      (𝓝 0) (𝓝 ((0 : ℝ), linePoint 0)) := by
    have := hc.tendsto 0
    rwa [mul_zero] at this
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      planeOverLine.IsFiberwiseRegularValueAt expAddSqMulExp (2 * s) (linePoint s) :=
    (ht.eventually h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hpos⟩ := (h1.and eventually_mem_nhdsWithin).exists
  exact not_isFiberwiseRegularValueAt_expAddSqMulExp hpos hs

/-- `x ^ 2 - exp y` is a height function of a cut of the plane over the line, the cut by the sets
on which it is negative, zero and positive: the regularity asked of a height function of a cut is
not uniform over the base (`not_isJointHeightFunction_sqSubExp`). -/
theorem exists_cut_isHeightFunctionFor_sqSubExp :
    ∃ C : planeOverLine.Cut, planeOverLine.IsHeightFunctionFor sqSubExp C.lt C.eq C.gt :=
  ⟨⟨_, _, _, sqSubExp, isHeightFunction_sqSubExp, rfl, rfl, rfl⟩,
    isHeightFunction_sqSubExp, rfl, rfl, rfl⟩

/-- `exp (-x) + y ^ 2 * exp x` is a height function of no cut of the plane over the line, although
the value `0` is regular on every fibre. -/
theorem not_exists_cut_isHeightFunctionFor_expAddSqMulExp :
    ¬ ∃ C : planeOverLine.Cut, planeOverLine.IsHeightFunctionFor expAddSqMulExp C.lt C.eq C.gt :=
  fun ⟨_, h⟩ => not_isHeightFunction_expAddSqMulExp h.1

/-! ### A compact grid over the line -/

/-- The side `C_≤` of the cut along the vertical line `x = a` of the plane over the line. -/
theorem leSet_vertCut (a : ℝ) : (vertCut a).leSet = {z : planeMan | planeCoord 0 z ≤ a} := by
  ext z
  exact (le_iff_lt_or_eq (a := planeCoord 0 z) (b := a)).symm

/-- The side `C_≥` of the cut along the vertical line `x = a` of the plane over the line. -/
theorem geSet_vertCut (a : ℝ) : (vertCut a).geSet = {z : planeMan | a ≤ planeCoord 0 z} := by
  ext z
  exact ((le_iff_lt_or_eq (a := a) (b := planeCoord 0 z)).trans (or_congr Iff.rfl eq_comm)).symm

/-- Over the line too, the cuts along vertical lines are ordered as the lines are. -/
theorem vertCut_le_vertCut_iff (a b : ℝ) : vertCut a ≤ vertCut b ↔ a ≤ b := by
  change (vertCut a).leSet ⊆ (vertCut b).leSet ↔ a ≤ b
  rw [leSet_vertCut, leSet_vertCut]
  constructor
  · intro h
    have h' : planeCoord 0 (planePoint a 0) ≤ b :=
      h (show planeCoord 0 (planePoint a 0) ≤ a from (planeCoord_planePoint_zero a 0).le)
    rwa [planeCoord_planePoint_zero] at h'
  · intro h z hz
    exact le_trans hz h

/-- Over the line, a family with at most one member of first coordinates shifted by constants is
a joint height function: every value is regular on every horizontal line. -/
theorem isJointHeightFunction_planeOverLine_planeLevels {ι : Type} [Fintype ι] [Subsingleton ι]
    (c : ι → ℝ) :
    planeOverLine.IsJointHeightFunction (planeLevels (fun _ : ι => (0 : Fin 2)) c) := by
  classical
  refine ⟨contMDiff_planeLevels _ c, Filter.univ_mem' fun t u (x : planeMan) _ _ w => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ i, w i = a :=
    ⟨if h : Nonempty ι then w h.some else 0, fun i => by
      rw [dif_pos ⟨i⟩]
      exact congrArg w (Subsingleton.elim _ _)⟩
  obtain ⟨v, hv⟩ := exists_mfderiv_planeDiffeo_eq x (a • EuclideanSpace.single 0 1)
  refine ⟨v, ?_, ?_⟩
  · change mfderiv (𝓡 2) (𝓡 line.dim) (planeToLine 1) x v = 0
    rw [mfderiv_planeToLine_eq_zero_iff, hv]
    simp
  · funext i
    have h1 := mfderiv_pi_apply (M := planeMan) (contMDiff_planeLevels (fun _ : ι => (0 : Fin 2)) c)
      x v i
    have h2 := mfderiv_eq_of_hasFDerivAt (contMDiff_planeCoord_sub 0 (c i))
      (hasFDerivAt_planeCoord_sub 0 (c i) x) v
    have h3 : EuclideanSpace.proj (𝕜 := ℝ) 0 (mfderiv (𝓡 2) (𝓡 2) planeDiffeo x v) = w i := by
      rw [hv, ha i]
      simp
    exact h1.trans (h2.trans h3)

/-- The grid of vertical lines of the plane over the line: the one direction is cut along the
lines on which the first coordinate takes the values `c 0 0 ≤ … ≤ c 0 (m 0)`. -/
noncomputable def vertGrid (m : Multisimplex 1) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    planeOverLine.CutGrid m where
  tuple i :=
    { toFun := fun j => vertCut (c i j)
      monotone' := fun _ _ h => (vertCut_le_vertCut_iff _ _).2 ((c i).monotone h) }
  transversal s j := ⟨planeLevels (fun _ : ↥s => (0 : Fin 2)) (fun i : ↥s => c i (j i)),
    isJointHeightFunction_planeOverLine_planeLevels _,
    fun i => ⟨isHeightFunction_planeCoord_zero_sub _,
      Set.ext fun z => sub_neg (a := planeCoord 0 z) (b := c i (j i)),
      Set.ext fun z => sub_eq_zero (a := planeCoord 0 z) (b := c i (j i)),
      Set.ext fun z => sub_pos (a := planeCoord 0 z) (b := c i (j i))⟩⟩

/-- The closed regions of the grid of vertical lines of the plane over the line are the closed
vertical strips. -/
theorem closedRegion_vertGrid (m : Multisimplex 1) (c : ∀ i, Fin ((m i).len + 1) →o ℝ)
    (s : Finset (Fin 1)) (j j' : ∀ i, Fin ((m i).len + 1)) :
    (vertGrid m c).closedRegion s j j' =
      {z : planeMan | ∀ i ∈ s, c i (j i) ≤ planeCoord 0 z ∧ planeCoord 0 z ≤ c i (j' i)} := by
  ext z
  change z ∈ ⋂ i ∈ s, (vertCut (c i (j i))).geSet ∩ (vertCut (c i (j' i))).leSet ↔ _
  rw [mem_iInter₂]
  refine forall₂_congr fun i _ => ?_
  rw [geSet_vertCut, leSet_vertCut]
  rfl

/-- The grid of vertical lines of the plane over the line is compact: the projection of a closed
vertical strip to the line is a proper map. -/
theorem isCompact_vertGrid (m : Multisimplex 1) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (vertGrid m c).IsCompact := by
  intro j j' _
  have hcont : Continuous (((vertGrid m c).closedRegion Finset.univ j j').domRestrict
      planeOverLine.redProj) :=
    (ContMDiffMap.contMDiff planeOverLine.redProj).continuous.comp continuous_subtype_val
  have : LocallyCompactSpace planeOverLine.redBase :=
    show LocallyCompactSpace line from lineDiffeo.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have hbox : IsCompact (Set.pi univ fun l : Fin 2 =>
      if l = 0 then Icc (c 0 (j 0)) (c 0 (j' 0)) else lineCoord '' K) :=
    isCompact_univ_pi fun l => by
      split_ifs
      · exact isCompact_Icc
      · exact hK.image contMDiff_lineCoord.continuous
  have himg : Subtype.val '' (((vertGrid m c).closedRegion Finset.univ j j').domRestrict
      planeOverLine.redProj ⁻¹' K) =
      (vertGrid m c).closedRegion Finset.univ j j' ∩ planeOverLine.redProj ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨⟨y, hy⟩, hyK, rfl⟩
      exact ⟨hy, hyK⟩
    · rintro ⟨hz, hzK⟩
      exact ⟨⟨z, hz⟩, hzK, rfl⟩
  refine (congrArg IsCompact himg).mpr ?_
  refine (planeHomeomorph.isCompact_preimage.2 hbox).of_isClosed_subset
    ((isClosed_closedRegion_grid _ _ j j').inter
      (hK.isClosed.preimage (ContMDiffMap.contMDiff planeOverLine.redProj).continuous)) ?_
  rintro (z : planeMan) ⟨hz, hzK⟩ l _
  rw [closedRegion_vertGrid] at hz
  change planeCoord l z ∈ (if l = 0 then Icc (c 0 (j 0)) (c 0 (j' 0)) else lineCoord '' K)
  fin_cases l
  · exact hz 0 (Finset.mem_univ _)
  · exact ⟨_, hzK, lineCoord_planeToLine 1 z⟩

/-- A closed region of the grid of vertical lines of the plane over the line is not compact: it
is a vertical strip, which contains a whole vertical line. -/
theorem not_isCompact_closedRegion_vertGrid (m : Multisimplex 1)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (j j' : ∀ i, Fin ((m i).len + 1))
    (hjj' : ∀ i, j i ≤ j' i) :
    ¬ IsCompact ((vertGrid m c).closedRegion Finset.univ j j') := by
  intro h
  rw [closedRegion_vertGrid] at h
  have himg := h.image (continuous_planeCoord 1)
  have hu : planeCoord 1 '' {z : planeMan | ∀ i ∈ (Finset.univ : Finset (Fin 1)),
      c i (j i) ≤ planeCoord 0 z ∧ planeCoord 0 z ≤ c i (j' i)} = univ := by
    refine eq_univ_of_forall fun t => ⟨planePoint (c 0 (j 0)) t, fun i _ => ?_,
      planeCoord_planePoint_one _ t⟩
    rw [planeCoord_planePoint_zero]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨le_rfl, (c 0).monotone (hjj' 0)⟩
  exact noncompact_univ ℝ ((congrArg IsCompact hu).mp himg)

/-! ### Pullbacks of cuts and the functors of cuts -/

section Pullback

variable {S : StructuredManifoldSite} {d : ℕ} {X Y : S.FEmb d}

/-- The closed sides of the pullback of a cut are the preimages of the closed sides. -/
theorem leSet_comap (φ : X ⟶ Y) (C : Y.Cut) :
    (Cut.comap φ C).leSet = S.reduction.map φ.hom.hom.left ⁻¹' C.leSet :=
  rfl

theorem geSet_comap (φ : X ⟶ Y) (C : Y.Cut) :
    (Cut.comap φ C).geSet = S.reduction.map φ.hom.hom.left ⁻¹' C.geSet :=
  rfl

/-- The regions of the pullback of a cut tuple are the preimages of the regions. -/
theorem closedRegion_comap {n : ℕ} (φ : X ⟶ Y) (C : Y.CutTuple n) (j j' : Fin (n + 1)) :
    (CutTuple.comap φ C).closedRegion j j' =
      S.reduction.map φ.hom.hom.left ⁻¹' C.closedRegion j j' :=
  rfl

theorem openRegion_comap {n : ℕ} (φ : X ⟶ Y) (C : Y.CutTuple n) (j j' : Fin (n + 1)) :
    (CutTuple.comap φ C).openRegion j j' =
      S.reduction.map φ.hom.hom.left ⁻¹' C.openRegion j j' :=
  rfl

/-- The pullback of a cut tuple is again increasing: the sides `C_≤` of its cuts grow with the
index. -/
theorem leSet_comap_subset_leSet_comap {n : ℕ} (φ : X ⟶ Y) (C : Y.CutTuple n)
    {j j' : Fin (n + 1)} (h : j ≤ j') :
    (CutTuple.comap φ C j).leSet ⊆ (CutTuple.comap φ C j').leSet :=
  (CutTuple.comap φ C).monotone h

/-- A face map removes a cut of a tuple: the functor of cut tuples sends the `i`-th face map to
the map omitting the `i`-th cut. -/
theorem cutTupleBifunctor_map_δ {n : ℕ} (C : X.CutTuple (n + 1)) (i : Fin (n + 2)) :
    (cutTupleBifunctor S d).map (X := (op ⦋n + 1⦌, op X)) (Y := (op ⦋n⦌, op X))
      ((SimplexCategory.δ i).op, 𝟙 (op X)) C = C.comp (Fin.succAboveOrderEmb i).toOrderHom :=
  OrderHom.ext _ _ (funext fun _ => Cut.comap_id _)

/-- A degeneracy map repeats a cut of a tuple: the functor of cut tuples sends the `i`-th
degeneracy map to the map repeating the `i`-th cut. -/
theorem cutTupleBifunctor_map_σ {n : ℕ} (C : X.CutTuple n) (i : Fin (n + 1)) :
    (cutTupleBifunctor S d).map (X := (op ⦋n⦌, op X)) (Y := (op ⦋n + 1⦌, op X))
      ((SimplexCategory.σ i).op, 𝟙 (op X)) C = C.comp (Fin.predAboveOrderHom i) :=
  OrderHom.ext _ _ (funext fun _ => Cut.comap_id _)

/-- The functor of globular cut grids is a subfunctor of the cut grid functor. -/
theorem globularCutGridBifunctor_map_val {p p' : (Multisimplex d)ᵒᵖ × (S.FEmb d)ᵒᵖ} (f : p ⟶ p')
    (C : (globularCutGridBifunctor S d).obj p) :
    ((globularCutGridBifunctor S d).map f C).1 = (cutGridBifunctor S d).map f C.1 :=
  rfl

end Pullback

/-- The pullback of the cut of the plane along the line `zᵢ = a` under the exchange of the two
coordinates is the cut along the line on which the other coordinate is `a`. -/
theorem comap_planeSwap_coordCut (i : Fin 2) (a : ℝ) :
    Cut.comap planeSwap (coordCut i a) = coordCut (Equiv.swap 0 1 i) a :=
  Cut.ext
    (Set.ext fun z : planeMan =>
      show planeCoord i (planeSwapHom z) < a ↔ planeCoord (Equiv.swap 0 1 i) z < a by
        rw [planeCoord_planeSwapHom])
    (Set.ext fun z : planeMan =>
      show planeCoord i (planeSwapHom z) = a ↔ planeCoord (Equiv.swap 0 1 i) z = a by
        rw [planeCoord_planeSwapHom])
    (Set.ext fun z : planeMan =>
      show a < planeCoord i (planeSwapHom z) ↔ a < planeCoord (Equiv.swap 0 1 i) z by
        rw [planeCoord_planeSwapHom])

/-- The pullback keeps the order of the cuts: the pullbacks of the cuts along parallel lines under
the exchange of the coordinates are ordered as the lines are. -/
theorem comap_planeSwap_coordCut_le_iff (i : Fin 2) (a b : ℝ) :
    Cut.comap planeSwap (coordCut i a) ≤ Cut.comap planeSwap (coordCut i b) ↔ a ≤ b := by
  rw [comap_planeSwap_coordCut, comap_planeSwap_coordCut, coordCut_le_coordCut_iff]

/-- The exchange of the coordinates moves a cut of the plane although it lies over the identity of
the point: a cut is pulled back along the map of the total spaces. -/
theorem exists_comap_planeSwap_ne : ∃ C : planeOverPoint.Cut, Cut.comap planeSwap C ≠ C := by
  refine ⟨coordCut 0 0, fun h => ?_⟩
  rw [comap_planeSwap_coordCut] at h
  have h1 : planePoint 0 1 ∈ (coordCut 0 0).eq := planeCoord_planePoint_zero 0 1
  rw [← h] at h1
  have h2 : planeCoord (Equiv.swap 0 1 0) (planePoint 0 1) = 0 := h1
  rw [Equiv.swap_apply_left, planeCoord_planePoint_one] at h2
  exact one_ne_zero h2

/-- The functor of cuts sends the exchange of the coordinates of the plane to the map exchanging
the cuts along vertical lines with the cuts along horizontal lines. -/
theorem cutFunctor_map_planeSwap_coordCut (i : Fin 2) (a : ℝ) :
    (cutFunctor manSite 2).map planeSwap.op (coordCut i a) = coordCut (Equiv.swap 0 1 i) a :=
  comap_planeSwap_coordCut i a

/-- The values of the functor of cuts are ordered by the inclusion of the sides `C_≤`: the cuts
along parallel lines are ordered as the lines are. -/
theorem cutFunctor_obj_coordCut_le_iff (i : Fin 2) (a b : ℝ) :
    (show (cutFunctor manSite 2).obj (op planeOverPoint) from coordCut i a) ≤
      (show (cutFunctor manSite 2).obj (op planeOverPoint) from coordCut i b) ↔ a ≤ b :=
  coordCut_le_coordCut_iff i a b

/-- The pullback of a tuple of parallel lines under the exchange of the coordinates. -/
theorem comap_planeSwap_coordTuple (i : Fin 2) {n : ℕ} (c : Fin (n + 1) →o ℝ) :
    CutTuple.comap planeSwap (coordTuple i c) = coordTuple (Equiv.swap 0 1 i) c :=
  OrderHom.ext _ _ (funext fun j => comap_planeSwap_coordCut i (c j))

/-- The functor of cut tuples on a map of simplices and the exchange of the coordinates of the
plane: the tuple of parallel lines is reindexed and its lines are exchanged. -/
theorem cutTupleBifunctor_map_coordTuple {n n' : ℕ} (f : ⦋n'⦌ ⟶ ⦋n⦌) (i : Fin 2)
    (c : Fin (n + 1) →o ℝ) :
    (cutTupleBifunctor manSite 2).map
        (X := (op ⦋n⦌, op planeOverPoint)) (Y := (op ⦋n'⦌, op planeOverPoint))
        (f.op, planeSwap.op) (coordTuple i c) =
      coordTuple (Equiv.swap 0 1 i) (c.comp f.toOrderHom) :=
  OrderHom.ext _ _ (funext fun j => comap_planeSwap_coordCut i (c (f.toOrderHom j)))

/-- The functor of cut grids on a map of multisimplices: the lines of a grid of lines parallel to
the axes are reindexed in each direction. -/
theorem cutGridFunctor_map_coordGrid {m m' : Multisimplex 2} (f : m' ⟶ m) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j') :
    (cutGridFunctor planeOverPoint).map f.op (coordGrid m k c hk) =
      coordGrid m' k (fun i => (c i).comp (f i).toOrderHom) fun h _ _ => hk h _ _ :=
  rfl

/-- The cut grid functor on a map of multisimplices and the exchange of the coordinates of the
plane: the lines of the grid are reindexed in each direction, and vertical and horizontal lines
are exchanged. -/
theorem cutGridBifunctor_map_coordGrid {m m' : Multisimplex 2} (f : m' ⟶ m) (k : Fin 2 → Fin 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hk : k 0 = k 1 → ∀ j j', c 0 j ≠ c 1 j') :
    (cutGridBifunctor manSite 2).map
        (X := (op m, op planeOverPoint)) (Y := (op m', op planeOverPoint))
        (f.op, planeSwap.op) (coordGrid m k c hk) =
      coordGrid m' (fun i => Equiv.swap 0 1 (k i)) (fun i => (c i).comp (f i).toOrderHom)
        fun h _ _ => hk ((Equiv.swap 0 1).injective h) _ _ :=
  CutGrid.ext (funext fun i => OrderHom.ext _ _ (funext fun j =>
    comap_planeSwap_coordCut (k i) (c i ((f i).toOrderHom j))))

/-- A grid of vertical and horizontal lines of the plane is a value of the functor of globular
cut grids exactly when its horizontal lines coincide. -/
theorem exists_globularCutGridBifunctor_obj_eq_boxGrid_iff (m : Multisimplex 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (∃ C : (globularCutGridBifunctor manSite 2).obj (op m, op planeOverPoint),
      C.1 = boxGrid m c) ↔ ∀ l, c 1 l = c 1 0 :=
  ⟨fun ⟨C, hC⟩ => (isGlobular_boxGrid_iff m c).1 (hC ▸ C.2),
    fun h => ⟨⟨boxGrid m c, (isGlobular_boxGrid_iff m c).2 h⟩, rfl⟩⟩

/-- The functor of globular cut grids on a map of multisimplices: the lines of a globular grid of
vertical and horizontal lines are reindexed in each direction. -/
theorem globularCutGridBifunctor_map_boxGrid {m m' : Multisimplex 2} (f : m' ⟶ m)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ)
    (C : (globularCutGridBifunctor manSite 2).obj (op m, op planeOverPoint))
    (hC : C.1 = boxGrid m c) :
    ((globularCutGridBifunctor manSite 2).map
        (X := (op m, op planeOverPoint)) (Y := (op m', op planeOverPoint))
        (f.op, 𝟙 (op planeOverPoint)) C).1 =
      boxGrid m' fun i => (c i).comp (f i).toOrderHom := by
  rw [globularCutGridBifunctor_map_val, hC]
  show (cutGridFunctor planeOverPoint).map f.op
    (CutGrid.comap (𝟙 planeOverPoint) (boxGrid m c)) = _
  rw [CutGrid.comap_id]
  rfl

/-! ### A grid of the plane cut along the graph of a function -/

/-- The endomorphism of the plane over the point given by the shear `(x, y) ↦ (x, y - c x)`. -/
noncomputable def shearEmb (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : planeOverPoint ⟶ planeOverPoint :=
  planeEmb (planeShear 1 c hc) (isOpenEmbedding_planeShear 1 c hc)

theorem planeCoord_zero_planeShear (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (z : planeMan) :
    planeCoord 0 (planeShear 1 c hc z) = planeCoord 0 z :=
  planeCoord_planeShear_swap 1 c hc z

theorem planeCoord_one_planeShear (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (z : planeMan) :
    planeCoord 1 (planeShear 1 c hc z) = planeCoord 1 z - c (planeCoord 0 z) :=
  planeCoord_planeShear_self 1 c hc z

/-- The cut of the plane along the graph `y = c x` of a smooth function: the pullback of the cut
along the line `y = 0` under the shear `(x, y) ↦ (x, y - c x)`. -/
noncomputable def graphCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : planeOverPoint.Cut :=
  Cut.comap (shearEmb c hc) (coordCut 1 0)

/-- The side `C_≤` of the cut along the graph of `c` is the set of the points on or below the
graph. -/
theorem leSet_graphCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    (graphCut c hc).leSet = {z : planeMan | planeCoord 1 z ≤ c (planeCoord 0 z)} := by
  refine Set.ext fun z : planeMan => ?_
  change planeShear 1 c hc z ∈ (coordCut 1 0).leSet ↔ planeCoord 1 z ≤ c (planeCoord 0 z)
  rw [leSet_coordCut]
  change planeCoord 1 (planeShear 1 c hc z) ≤ 0 ↔ planeCoord 1 z ≤ c (planeCoord 0 z)
  rw [planeCoord_one_planeShear, sub_nonpos]

/-- The side `C_≥` of the cut along the graph of `c` is the set of the points on or above the
graph. -/
theorem geSet_graphCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    (graphCut c hc).geSet = {z : planeMan | c (planeCoord 0 z) ≤ planeCoord 1 z} := by
  refine Set.ext fun z : planeMan => ?_
  change planeShear 1 c hc z ∈ (coordCut 1 0).geSet ↔ c (planeCoord 0 z) ≤ planeCoord 1 z
  rw [geSet_coordCut]
  change 0 ≤ planeCoord 1 (planeShear 1 c hc z) ↔ c (planeCoord 0 z) ≤ planeCoord 1 z
  rw [planeCoord_one_planeShear, sub_nonneg]

/-- A shear along the graph of a function keeps the cuts of the plane along the vertical lines. -/
theorem comap_shearEmb_coordCut_zero (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (a : ℝ) :
    Cut.comap (shearEmb c hc) (coordCut 0 a) = coordCut 0 a :=
  Cut.ext
    (Set.ext fun z : planeMan =>
      show planeCoord 0 (planeShear 1 c hc z) < a ↔ planeCoord 0 z < a by
        rw [planeCoord_zero_planeShear])
    (Set.ext fun z : planeMan =>
      show planeCoord 0 (planeShear 1 c hc z) = a ↔ planeCoord 0 z = a by
        rw [planeCoord_zero_planeShear])
    (Set.ext fun z : planeMan =>
      show a < planeCoord 0 (planeShear 1 c hc z) ↔ a < planeCoord 0 z by
        rw [planeCoord_zero_planeShear])

/-- The function `z ↦ zᵢ - a` is a height function of the cut of the plane along the line
`zᵢ = a`. -/
theorem isHeightFunctionFor_coordCut (i : Fin 2) (a : ℝ) :
    planeOverPoint.IsHeightFunctionFor (fun z : planeMan => planeCoord i z - a)
      (coordCut i a).lt (coordCut i a).eq (coordCut i a).gt :=
  ⟨isHeightFunction_of_surjective (contMDiff_planeCoord_sub i a)
      (exists_mfderiv_planeCoord_sub_eq i a),
    Set.ext fun z => sub_neg (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_eq_zero (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_pos (a := planeCoord i z) (b := a)⟩

/-- Pulling back keeps a grid globular: the pullback of a grid of vertical lines and of one
horizontal line, repeated, under the shear `(x, y) ↦ (x, y - g x)` is globular.  It is cut along
the vertical lines and along a translate of the graph of `g`. -/
theorem isGlobular_comap_shearEmb_boxGrid (m : Multisimplex 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (hc : ∀ l, c 1 l = c 1 0) (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) : (CutGrid.comap (shearEmb g hg) (boxGrid m c)).IsGlobular :=
  ((isGlobular_boxGrid_iff m c).2 hc).comap _

/-- The cuts of the second direction of the pulled back grid: the sides `C_≤` are the sets of the
points on or below the graphs `y = g x + c`. -/
theorem leSet_comap_shearEmb_boxGrid (m : Multisimplex 2)
    (c : ∀ i, Fin ((m i).len + 1) →o ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (l : Fin ((m 1).len + 1)) :
    ((CutGrid.comap (shearEmb g hg) (boxGrid m c)).tuple 1 l).leSet =
      {z : planeMan | planeCoord 1 z ≤ g (planeCoord 0 z) + c 1 l} := by
  refine Set.ext fun z : planeMan => ?_
  change planeShear 1 g hg z ∈ (coordCut 1 (c 1 l)).leSet ↔ _
  rw [leSet_coordCut]
  change planeCoord 1 (planeShear 1 g hg z) ≤ c 1 l ↔ planeCoord 1 z ≤ g (planeCoord 0 z) + c 1 l
  rw [planeCoord_one_planeShear, sub_le_iff_le_add']

/-- The two levels `0` and `1`. -/
noncomputable def unitLevels : Fin 2 →o ℝ :=
  ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩

/-- The pair of the cuts of the plane along the line `y = 0` and along the graph `y = φ x` of a
smooth function without negative values. -/
noncomputable def graphTuple (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) :
    planeOverPoint.CutTuple 1 where
  toFun l := graphCut (fun x => ((l : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)
  monotone' l l' h := by
    show (graphCut _ _).leSet ⊆ (graphCut _ _).leSet
    rw [leSet_graphCut, leSet_graphCut]
    exact fun z hz => le_trans hz
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (show (l : ℕ) ≤ (l' : ℕ) from h)) (h0 _))

/-- The cut tuples of the two directions of the grid `graphGrid`. -/
noncomputable def graphTuples (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) :
    Fin 2 → planeOverPoint.CutTuple 1
  | 0 => coordTuple 0 unitLevels
  | 1 => graphTuple φ hφ h0

/-- The levels of the two coordinates on the cuts `x = j 0` and `y = 0`. -/
noncomputable def graphLevels (j : Fin 2 → Fin 2) : Fin 2 → ℝ
  | 0 => ((j 0 : ℕ) : ℝ)
  | 1 => 0

/-- The grid of the plane cut along the lines `x = 0` and `x = 1` in the first direction and, in
the second direction, along the line `y = 0` and along the graph `y = φ x` of a smooth function
without negative values.  The cuts `x = j` and `y = l φ x` are transverse: the shear
`(x, y) ↦ (x, y - l φ x)` maps them to two lines parallel to the axes. -/
noncomputable def graphGrid (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) :
    planeOverPoint.CutGrid fun _ => ⦋1⦌ where
  tuple := graphTuples φ hφ h0
  transversal s j :=
    ⟨planeLevels (fun i : ↥s => (i : Fin 2)) (fun i : ↥s => graphLevels j i) ∘
        planeShear 1 (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ),
      (isJointHeightFunction_planeLevels _ _ fun i i' hne hk => absurd (Subtype.ext hk) hne).comp
        (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)),
      fun i => by
        obtain ⟨i, hi⟩ := i
        fin_cases i
        · have h : planeOverPoint.IsHeightFunctionFor _
              (Cut.comap (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ))
                (coordCut 0 ((j 0 : ℕ) : ℝ))).lt
              (Cut.comap (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ))
                (coordCut 0 ((j 0 : ℕ) : ℝ))).eq
              (Cut.comap (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ))
                (coordCut 0 ((j 0 : ℕ) : ℝ))).gt :=
            (isHeightFunctionFor_coordCut 0 ((j 0 : ℕ) : ℝ)).comp
              (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ))
          rw [comap_shearEmb_coordCut_zero] at h
          exact h
        · exact (isHeightFunctionFor_coordCut 1 0).comp
            (shearEmb (fun x => ((j 1 : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ))⟩

theorem continuous_planePoint_comp {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => planePoint (a t) (b t) := by
  refine planeDiffeo.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_))
  fin_cases i
  · exact ha
  · exact hb

/-- If the grid `graphGrid φ` is globular, `φ` vanishes near `0` and near `1`. -/
theorem eventually_eq_zero_of_isGlobular_graphGrid {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    {h0 : ∀ x, 0 ≤ φ x} (hG : (graphGrid φ hφ h0).IsGlobular) (j : Fin 2) :
    ∀ᶠ x in 𝓝 (((j : ℕ) : ℝ)), φ x = 0 := by
  obtain ⟨N, hNo, hcore, hagree⟩ := hG 0 j
  have hl : (graphCut (fun x => (((1 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).leSet ∩ N =
      (graphCut (fun x => (((0 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).leSet ∩ N :=
    (hagree 1 (by decide) 1).1
  rw [leSet_graphCut, leSet_graphCut] at hl
  have hcont : Continuous fun t : ℝ => planePoint t (φ t) :=
    continuous_planePoint_comp continuous_id hφ.continuous
  have hmem : planePoint ((j : ℕ) : ℝ) (φ ((j : ℕ) : ℝ)) ∈ N := by
    refine hcore ⟨show planeCoord 0 (planePoint ((j : ℕ) : ℝ) (φ ((j : ℕ) : ℝ))) =
      ((j : ℕ) : ℝ) from planeCoord_planePoint_zero _ _, mem_iInter₂.2 fun k hk => ?_⟩
    obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd rfl hk
      · rfl
    change _ ∈ (graphCut (fun x => (((0 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).geSet ∩
      (graphCut (fun x => (((1 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).leSet
    rw [geSet_graphCut, leSet_graphCut]
    refine ⟨?_, ?_⟩
    · show (((0 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 (planePoint _ _)) ≤
        planeCoord 1 (planePoint _ _)
      rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
      exact h0 _
    · show planeCoord 1 (planePoint _ _) ≤
        (((1 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 (planePoint _ _))
      rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
      simp only [Fin.val_one, Nat.cast_one, one_mul, le_refl]
  filter_upwards [(hNo.preimage hcont).mem_nhds hmem] with t ht
  have h1 : planePoint t (φ t) ∈
      {z : planeMan | planeCoord 1 z ≤ (((1 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 z)} ∩ N := by
    refine ⟨?_, ht⟩
    show planeCoord 1 (planePoint t (φ t)) ≤
      (((1 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 (planePoint t (φ t)))
    rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
    simp only [Fin.val_one, Nat.cast_one, one_mul, le_refl]
  have h2 : planeCoord 1 (planePoint t (φ t)) ≤
      (((0 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 (planePoint t (φ t))) :=
    ((Set.ext_iff.1 hl (planePoint t (φ t))).1 h1).1
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_one] at h2
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul] at h2
  exact le_antisymm h2 (h0 t)

/-- The grid `graphGrid φ` is globular exactly when `φ` vanishes near `0` and near `1`: near the
two vertical lines the graph `y = φ x` has to be the line `y = 0`, and elsewhere it is free. -/
theorem isGlobular_graphGrid_iff (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) :
    (graphGrid φ hφ h0).IsGlobular ↔
      (∀ᶠ x in 𝓝 (0 : ℝ), φ x = 0) ∧ ∀ᶠ x in 𝓝 (1 : ℝ), φ x = 0 := by
  constructor
  · intro hG
    have a := eventually_eq_zero_of_isGlobular_graphGrid hG 0
    have b := eventually_eq_zero_of_isGlobular_graphGrid hG 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at a b
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩ i j
    fin_cases i
    · have hj : ∀ᶠ x in 𝓝 (((j : ℕ) : ℝ)), φ x = 0 := by
        fin_cases j
        · simpa only [Fin.val_zero, Nat.cast_zero] using a
        · simpa only [Fin.val_one, Nat.cast_one] using b
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hj
      refine ⟨{z : planeMan | dist (planeCoord 0 z) ((j : ℕ) : ℝ) < ε},
        _root_.isOpen_lt ((continuous_planeCoord 0).dist continuous_const) continuous_const,
        fun z hz => ?_, fun k hk l => ?_⟩
      · have hz1 : planeCoord 0 z = ((j : ℕ) : ℝ) := hz.1
        show dist (planeCoord 0 z) ((j : ℕ) : ℝ) < ε
        rw [hz1, dist_self]
        exact hε
      · obtain rfl : k = 1 := by
          fin_cases k
          · exact absurd hk (lt_irrefl _)
          · rfl
        change (graphCut (fun x => ((l : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).leSet ∩ _ =
            (graphCut (fun x => (((0 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).leSet ∩ _ ∧
          (graphCut (fun x => ((l : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).geSet ∩ _ =
            (graphCut (fun x => (((0 : Fin 2) : ℕ) : ℝ) * φ x) (contDiff_const.mul hφ)).geSet ∩ _
        rw [leSet_graphCut, leSet_graphCut, geSet_graphCut, geSet_graphCut]
        have hz0 : ∀ z : planeMan, dist (planeCoord 0 z) ((j : ℕ) : ℝ) < ε →
            ((l : ℕ) : ℝ) * φ (planeCoord 0 z) = (((0 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 z) := by
          intro z hz
          rw [hball hz, mul_zero, mul_zero]
        constructor
        · ext z
          exact ⟨fun hz => ⟨show planeCoord 1 z ≤ _ from hz0 z hz.2 ▸ hz.1, hz.2⟩,
            fun hz => ⟨show planeCoord 1 z ≤ _ from (hz0 z hz.2).symm ▸ hz.1, hz.2⟩⟩
        · ext z
          exact ⟨fun hz => ⟨show _ ≤ planeCoord 1 z from hz0 z hz.2 ▸ hz.1, hz.2⟩,
            fun hz => ⟨show _ ≤ planeCoord 1 z from (hz0 z hz.2).symm ▸ hz.1, hz.2⟩⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, fun k hk => absurd hk (not_lt.2 (Fin.le_last k))⟩

/-- A smooth function without negative values which vanishes outside the interval `(1/4, 3/4)`
and is positive on it. -/
noncomputable def bump (x : ℝ) : ℝ := expNegInvGlue (x - 1 / 4) * expNegInvGlue (3 / 4 - x)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The grid of the plane cut along the lines `x = 0`, `x = 1` and along the line `y = 0` and
the graph of a bump over the interval `(1/4, 3/4)` is globular: the two cuts of the second
direction agree near the two vertical lines. -/
theorem isGlobular_graphGrid_bump : (graphGrid bump contDiff_bump bump_nonneg).IsGlobular := by
  rw [isGlobular_graphGrid_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    have hx' : x < 1 / 4 := hx
    show expNegInvGlue (x - 1 / 4) * expNegInvGlue (3 / 4 - x) = 0
    rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
  · filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with x hx
    have hx' : 3 / 4 < x := hx
    show expNegInvGlue (x - 1 / 4) * expNegInvGlue (3 / 4 - x) = 0
    rw [expNegInvGlue.zero_of_nonpos (show 3 / 4 - x ≤ 0 by linarith), mul_zero]

/-- The two cuts of the second direction of the globular grid of the bump are different: they
agree near the vertical lines only. -/
theorem tuple_graphGrid_bump_ne :
    (graphGrid bump contDiff_bump bump_nonneg).tuple 1 1 ≠
      (graphGrid bump contDiff_bump bump_nonneg).tuple 1 0 := by
  intro h
  have h1 : (graphCut (fun x => (((1 : Fin 2) : ℕ) : ℝ) * bump x)
        (contDiff_const.mul contDiff_bump)).leSet =
      (graphCut (fun x => (((0 : Fin 2) : ℕ) : ℝ) * bump x)
        (contDiff_const.mul contDiff_bump)).leSet := congrArg Cut.leSet h
  rw [leSet_graphCut, leSet_graphCut] at h1
  have h2 : planePoint (1 / 2) (bump (1 / 2)) ∈ {z : planeMan |
      planeCoord 1 z ≤ (((1 : Fin 2) : ℕ) : ℝ) * bump (planeCoord 0 z)} := by
    show planeCoord 1 (planePoint (1 / 2) (bump (1 / 2))) ≤
      (((1 : Fin 2) : ℕ) : ℝ) * bump (planeCoord 0 (planePoint (1 / 2) (bump (1 / 2))))
    rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
    simp only [Fin.val_one, Nat.cast_one, one_mul, le_refl]
  have h3 : planeCoord 1 (planePoint (1 / 2) (bump (1 / 2))) ≤
      (((0 : Fin 2) : ℕ) : ℝ) * bump (planeCoord 0 (planePoint (1 / 2) (bump (1 / 2)))) :=
    (Set.ext_iff.1 h1 _).1 h2
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_one] at h3
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul] at h3
  have hpos : 0 < bump (1 / 2) :=
    mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))
  exact absurd hpos (not_lt.2 h3)

/-- The grid cut along the lines `x = 0`, `x = 1` and along the line `y = 0` and the graph
`y = φ x` is compact: its closed regions lie in the part of the strip `0 ≤ x ≤ 1` between the line
and the graph. -/
theorem isCompact_graphGrid (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 ≤ φ x) :
    (graphGrid φ hφ h0).IsCompact := by
  refine isCompact_of_isCompact_closedRegion _ fun j j' => ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hφ.continuous.continuousOn
  have hK : IsCompact (Set.pi univ fun l : Fin 2 => Icc (0 : ℝ) (if l = 0 then 1 else M)) :=
    isCompact_univ_pi fun l => isCompact_Icc
  refine (planeHomeomorph.isCompact_preimage.2 hK).of_isClosed_subset
    (isClosed_closedRegion_grid _ _ j j') ?_
  intro z hz
  have hz0 : z ∈ (coordTuple 0 unitLevels).closedRegion (j 0) (j' 0) :=
    mem_iInter₂.1 hz 0 (Finset.mem_univ _)
  have hz1 : z ∈ (graphTuple φ hφ h0).closedRegion (j 1) (j' 1) :=
    mem_iInter₂.1 hz 1 (Finset.mem_univ _)
  rw [closedRegion_coordTuple] at hz0
  obtain ⟨hx0, hx1⟩ := hz0
  have hx0' : (0 : ℝ) ≤ planeCoord 0 z := le_trans (Nat.cast_nonneg _) hx0
  have hx1' : planeCoord 0 z ≤ 1 := le_trans hx1 (by
    show (((j' 0 : Fin 2) : ℕ) : ℝ) ≤ 1
    exact_mod_cast Nat.lt_succ_iff.1 (j' 0).isLt)
  have hφM : φ (planeCoord 0 z) ≤ M := hM (mem_image_of_mem φ ⟨hx0', hx1'⟩)
  have hy0 : z ∈ (graphCut (fun x => (((j 1 : Fin 2) : ℕ) : ℝ) * φ x)
      (contDiff_const.mul hφ)).geSet := hz1.1
  have hy1 : z ∈ (graphCut (fun x => (((j' 1 : Fin 2) : ℕ) : ℝ) * φ x)
      (contDiff_const.mul hφ)).leSet := hz1.2
  rw [geSet_graphCut] at hy0
  rw [leSet_graphCut] at hy1
  have hy0' : (0 : ℝ) ≤ planeCoord 1 z :=
    le_trans (mul_nonneg (Nat.cast_nonneg _) (h0 _)) hy0
  have hy1' : planeCoord 1 z ≤ M := by
    refine le_trans hy1 (le_trans ?_ hφM)
    have hl : (((j' 1 : Fin 2) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.1 (j' 1).isLt
    calc (((j' 1 : Fin 2) : ℕ) : ℝ) * φ (planeCoord 0 z) ≤ 1 * φ (planeCoord 0 z) :=
          mul_le_mul_of_nonneg_right hl (h0 _)
      _ = φ (planeCoord 0 z) := one_mul _
  intro l _
  fin_cases l
  · exact ⟨hx0', hx1'⟩
  · exact ⟨hy0', hy1'⟩

/-- A compact globular grid with two different cuts in the second direction: the grid cut along
the lines `x = 0`, `x = 1` and along the line `y = 0` and the graph of the bump. -/
theorem isGlobular_and_isCompact_graphGrid_bump :
    (graphGrid bump contDiff_bump bump_nonneg).IsGlobular ∧
      (graphGrid bump contDiff_bump bump_nonneg).IsCompact :=
  ⟨isGlobular_graphGrid_bump, isCompact_graphGrid bump contDiff_bump bump_nonneg⟩

/-- The function `x ↦ (x (x - 1))²`, which vanishes at `0` and at `1` and nowhere else. -/
noncomputable def sqTouch (x : ℝ) : ℝ := (x * (x - 1)) ^ 2

theorem contDiff_sqTouch : ContDiff ℝ ∞ sqTouch :=
  (contDiff_id.mul (contDiff_id.sub contDiff_const)).pow 2

theorem sqTouch_nonneg (x : ℝ) : 0 ≤ sqTouch x := sq_nonneg _

/-- The grid of the plane cut along the lines `x = 0`, `x = 1` and along the line `y = 0` and
the graph `y = (x (x - 1))²`, which touches this line on the two vertical lines, is not globular:
the two cuts of the second direction agree on the vertical lines but on no neighbourhood of
them. -/
theorem not_isGlobular_graphGrid_sqTouch :
    ¬ (graphGrid sqTouch contDiff_sqTouch sqTouch_nonneg).IsGlobular := by
  rw [isGlobular_graphGrid_iff]
  rintro ⟨a, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 a
  have hpos : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (half_pos hε) (by norm_num)
  have hle : min (ε / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hx : dist (min (ε / 2) (1 / 2 : ℝ)) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h := hball hx
  rcases mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h) with h | h <;> linarith

end Plane

section Space

/-! ### A globular grid of the three-space over the point -/

/-- A smooth map on the three-space whose differential is onto at every point has only regular
values on the one fibre of the three-space over the point. -/
theorem isJointHeightFunction_space_of_surjective {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : spaceMan → E} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ h)
    (hsurj : ∀ x w, ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, E) h x v = w) :
    spaceOverPoint.IsJointHeightFunction h :=
  ⟨hs, Filter.univ_mem' fun _ _ x _ _ w =>
    let ⟨v, hv⟩ := hsurj x w
    ⟨v, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, hv⟩⟩

/-- A coordinate of the three-space, the third one measured from the graph `z = c y` of a smooth
function, is a height function of the three-space over the point. -/
theorem isHeightFunction_spaceHeight {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : Fin 3) :
    spaceOverPoint.IsHeightFunction (spaceHeight c i) :=
  isHeightFunction_of_mem_nhds (contMDiff_spaceHeight hc i)
    (isJointHeightFunction_space_of_surjective (contMDiff_spaceHeight hc i)
      (exists_mfderiv_spaceHeight_eq hc i)).2

/-- The cut of the three-space along the plane `x = 0` for `i = 0`, along the plane `y = 0` for
`i = 1`, and along the graph `z = c y` of a smooth function for `i = 2`. -/
noncomputable def spaceCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (i : Fin 3) : spaceOverPoint.Cut where
  lt := {z : spaceMan | spaceHeight c i z < 0}
  eq := {z : spaceMan | spaceHeight c i z = 0}
  gt := {z : spaceMan | 0 < spaceHeight c i z}
  exists_height := ⟨spaceHeight c i, isHeightFunction_spaceHeight hc i, rfl, rfl, rfl⟩

theorem isHeightFunctionFor_spaceCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (i : Fin 3) :
    spaceOverPoint.IsHeightFunctionFor (spaceHeight c i) (spaceCut c hc i).lt (spaceCut c hc i).eq
      (spaceCut c hc i).gt :=
  ⟨isHeightFunction_spaceHeight hc i, rfl, rfl, rfl⟩

theorem mem_leSet_spaceCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (i : Fin 3) (z : spaceMan) :
    z ∈ ((spaceCut c hc i).leSet : Set spaceMan) ↔ spaceHeight c i z ≤ 0 :=
  (le_iff_lt_or_eq (a := spaceHeight c i z) (b := 0)).symm

theorem mem_geSet_spaceCut (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (i : Fin 3) (z : spaceMan) :
    z ∈ ((spaceCut c hc i).geSet : Set spaceMan) ↔ 0 ≤ spaceHeight c i z :=
  ((le_iff_lt_or_eq (a := 0) (b := spaceHeight c i z)).trans (or_congr Iff.rfl eq_comm)).symm

/-- The side `C_≤` of the cut along the graph `z = c y` is the part of the three-space below
the graph and on it. -/
theorem leSet_spaceCut_two (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    (spaceCut c hc 2).leSet = {z : spaceMan | spaceCoord 2 z ≤ c (spaceCoord 1 z)} := by
  refine Set.ext fun z : spaceMan => (mem_leSet_spaceCut c hc 2 z).trans ?_
  rw [spaceHeight_two, sub_nonpos]
  rfl

/-- The side `C_≥` of the cut along the graph `z = c y` is the part of the three-space above
the graph and on it. -/
theorem geSet_spaceCut_two (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    (spaceCut c hc 2).geSet = {z : spaceMan | c (spaceCoord 1 z) ≤ spaceCoord 2 z} := by
  refine Set.ext fun z : spaceMan => (mem_geSet_spaceCut c hc 2 z).trans ?_
  rw [spaceHeight_two, sub_nonneg]
  rfl

/-- The middle part of the cut of the three-space in one of the first two directions is a
coordinate plane. -/
theorem eq_spaceCut_of_ne (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) {i : Fin 3} (h : i ≠ 2) :
    (spaceCut c hc i).eq = {z : spaceMan | spaceCoord i z = 0} := by
  refine Set.ext fun z : spaceMan => ?_
  show spaceHeight c i z = 0 ↔ spaceCoord i z = 0
  rw [spaceHeight_of_ne c h]

/-- The pair of cuts of the three-space in the direction `i`: the cut along the coordinate plane
twice, for the first two directions, and the cuts along the plane `z = 0` and along the graph
`z = φ y` of a smooth function without negative values, for the third. -/
noncomputable def spaceTuple (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, 0 ≤ φ y) (i : Fin 3) :
    spaceOverPoint.CutTuple 1 where
  toFun l := spaceCut (fun y => ((l : ℕ) : ℝ) * φ y) (contDiff_const.mul hφ) i
  monotone' l l' h := fun z hz =>
    (mem_leSet_spaceCut _ _ i z).2 (le_trans (by
      unfold spaceHeight
      split_ifs
      · exact sub_le_sub_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (show (l : ℕ) ≤ (l' : ℕ) from h)) (h0 _)) _
      · exact le_rfl) ((mem_leSet_spaceCut _ _ i z).1 hz))

/-- The grid of the three-space cut along the plane `x = 0` in the first direction, along the
plane `y = 0` in the second and, in the third direction, along the plane `z = 0` and along the
graph `z = φ y` of a smooth function without negative values.  Each direction has two cuts,
which coincide in the first two directions. -/
noncomputable def spaceGrid (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, 0 ≤ φ y) :
    spaceOverPoint.CutGrid fun _ => ⦋1⦌ where
  tuple := spaceTuple φ hφ h0
  transversal s j :=
    ⟨spaceLevels (fun y => ((j 2 : ℕ) : ℝ) * φ y) s,
      isJointHeightFunction_space_of_surjective
        (contMDiff_spaceLevels (contDiff_const.mul hφ) s)
        (exists_mfderiv_spaceLevels_eq (contDiff_const.mul hφ) s),
      fun i => by
        have e : spaceHeight (fun y => ((j i : ℕ) : ℝ) * φ y) i =
            fun x : spaceMan => spaceLevels (fun y => ((j 2 : ℕ) : ℝ) * φ y) s x i := by
          funext x
          show spaceHeight _ i x = spaceHeight _ i x
          by_cases h : (i : Fin 3) = 2
          · rw [h]
          · rw [spaceHeight_of_ne _ h, spaceHeight_of_ne _ h]
        exact e ▸ isHeightFunctionFor_spaceCut _ (contDiff_const.mul hφ) i⟩

theorem spaceHeight_spacePoint (c : ℝ → ℝ) (i : Fin 3) (a b t : ℝ) :
    spaceHeight c i (spacePoint a b t) = ![a, b, t - c b] i := by
  fin_cases i <;> simp [spaceHeight]

/-- The grid `spaceGrid φ` is globular exactly when `φ` vanishes near `0`.  The cuts of the first
two directions meet in the `z`-axis, and only near the part of it between the two cuts of the
third direction have these to agree: away from the plane `y = 0` the graph `z = φ y` is free,
also where it passes over the plane `x = 0`, the cut of the first direction. -/
theorem isGlobular_spaceGrid_iff (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, 0 ≤ φ y) :
    (spaceGrid φ hφ h0).IsGlobular ↔ ∀ᶠ y in 𝓝 (0 : ℝ), φ y = 0 := by
  constructor
  · intro hG
    obtain ⟨N, hNo, hcore, hagree⟩ := hG 1 0
    have hl : (spaceCut (fun y => (((1 : Fin 2) : ℕ) : ℝ) * φ y) (contDiff_const.mul hφ) 2).leSet ∩
        N = (spaceCut (fun y => (((0 : Fin 2) : ℕ) : ℝ) * φ y) (contDiff_const.mul hφ) 2).leSet ∩
        N := (hagree 2 (by decide) 1).1
    have hcont : Continuous fun t : ℝ => spacePoint 0 t (φ t) :=
      continuous_spacePoint_comp continuous_const continuous_id hφ.continuous
    have hmem : spacePoint 0 0 (φ 0) ∈ N := by
      refine hcore ⟨?_, mem_iInter₂.2 fun k hk => ?_⟩
      · show spaceHeight _ 1 (spacePoint 0 0 (φ 0)) = 0
        rw [spaceHeight_spacePoint]
        rfl
      · refine ⟨(mem_geSet_spaceCut _ (contDiff_const.mul hφ) k _).2 ?_, (mem_leSet_spaceCut _ (contDiff_const.mul hφ) k _).2 ?_⟩
        · rw [spaceHeight_spacePoint]
          fin_cases k
          · simp
          · exact absurd rfl hk
          · simp [h0]
        · rw [spaceHeight_spacePoint]
          fin_cases k
          · simp
          · exact absurd rfl hk
          · simp
    filter_upwards [(hNo.preimage hcont).mem_nhds hmem] with t ht
    have h1 : spacePoint 0 t (φ t) ∈ (spaceCut (fun y => (((1 : Fin 2) : ℕ) : ℝ) * φ y)
        (contDiff_const.mul hφ) 2).leSet ∩ N :=
      ⟨(mem_leSet_spaceCut _ (contDiff_const.mul hφ) 2 _).2 (by rw [spaceHeight_spacePoint]; simp), ht⟩
    have h2 := (mem_leSet_spaceCut _ (contDiff_const.mul hφ) 2 _).1 ((Set.ext_iff.1 hl _).1 h1).1
    rw [spaceHeight_spacePoint] at h2
    simp at h2
    exact le_antisymm h2 (h0 t)
  · intro hφ0 i j
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hφ0
    have key : ∀ (k : Fin 3) (l : Fin 2) (z : spaceMan), dist (spaceCoord 1 z) 0 < ε →
        spaceHeight (fun y => ((l : ℕ) : ℝ) * φ y) k z =
          spaceHeight (fun y => (((0 : Fin 2) : ℕ) : ℝ) * φ y) k z := by
      intro k l z hz
      unfold spaceHeight
      simp only [hball hz, mul_zero]
    refine ⟨{z : spaceMan | dist (spaceCoord 1 z) 0 < ε},
      _root_.isOpen_lt ((continuous_spaceCoord 1).dist continuous_const) continuous_const,
      fun (z : spaceMan) hz => ?_, fun k hk l => ⟨?_, ?_⟩⟩
    · have hz1 : spaceCoord 1 z = 0 := by
        by_cases hi : i = 1
        · subst hi
          exact (spaceHeight_of_ne (fun y => ((j : ℕ) : ℝ) * φ y)
            (show (1 : Fin 3) ≠ 2 by decide) z).symm.trans hz.1
        · have h := mem_iInter₂.1 hz.2 1 (Ne.symm hi)
          have ha := (mem_geSet_spaceCut _ (contDiff_const.mul hφ) 1 z).1 h.1
          have hb := (mem_leSet_spaceCut _ (contDiff_const.mul hφ) 1 z).1 h.2
          exact le_antisymm
            ((spaceHeight_of_ne _ (show (1 : Fin 3) ≠ 2 by decide) z).ge.trans hb)
            (ha.trans (spaceHeight_of_ne _ (show (1 : Fin 3) ≠ 2 by decide) z).le)
      show dist (spaceCoord 1 z) 0 < ε
      rw [hz1, dist_self]
      exact hε
    · refine Set.ext fun z : spaceMan => ⟨fun hz => ?_, fun hz => ?_⟩
      · have h := (mem_leSet_spaceCut _ (contDiff_const.mul hφ) k z).1 hz.1
        rw [key k l z hz.2] at h
        exact ⟨(mem_leSet_spaceCut _ (contDiff_const.mul hφ) k z).2 h, hz.2⟩
      · have h := (mem_leSet_spaceCut _ (contDiff_const.mul hφ) k z).1 hz.1
        rw [← key k l z hz.2] at h
        exact ⟨(mem_leSet_spaceCut _ (contDiff_const.mul hφ) k z).2 h, hz.2⟩
    · refine Set.ext fun z : spaceMan => ⟨fun hz => ?_, fun hz => ?_⟩
      · have h := (mem_geSet_spaceCut _ (contDiff_const.mul hφ) k z).1 hz.1
        rw [key k l z hz.2] at h
        exact ⟨(mem_geSet_spaceCut _ (contDiff_const.mul hφ) k z).2 h, hz.2⟩
      · have h := (mem_geSet_spaceCut _ (contDiff_const.mul hφ) k z).1 hz.1
        rw [← key k l z hz.2] at h
        exact ⟨(mem_geSet_spaceCut _ (contDiff_const.mul hφ) k z).2 h, hz.2⟩

/-- The grid of the three-space cut along the planes `x = 0`, `y = 0`, `z = 0` and along the
graph `z = bump y` of a bump over the interval `(1/4, 3/4)` is globular: the two cuts of the
third direction agree near the plane `y = 0`. -/
theorem isGlobular_spaceGrid_bump : (spaceGrid bump contDiff_bump bump_nonneg).IsGlobular := by
  rw [isGlobular_spaceGrid_iff]
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
  have hx' : x < 1 / 4 := hx
  show expNegInvGlue (x - 1 / 4) * expNegInvGlue (3 / 4 - x) = 0
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

/-- In the globular grid of the bump no set containing the whole plane `x = 0`, the cut of the
first direction, is one on which the two cuts of the third direction have the same side `C_≤`:
the point `(0, 1/2, bump (1/2))` of this plane lies on the graph and above the plane `z = 0`.
The two cuts need only agree near the `z`-axis, where the plane `x = 0` meets the regions of
the other two directions. -/
theorem not_exists_eq_subset_spaceGrid_bump :
    ¬ ∃ N : Set spaceMan, ((spaceGrid bump contDiff_bump bump_nonneg).tuple 0 0).eq ⊆ N ∧
      ((spaceGrid bump contDiff_bump bump_nonneg).tuple 2 1).leSet ∩ N =
        ((spaceGrid bump contDiff_bump bump_nonneg).tuple 2 0).leSet ∩ N := by
  rintro ⟨N, hN, hl⟩
  have hpos : 0 < bump (1 / 2) :=
    mul_pos (expNegInvGlue.pos_of_pos (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))
  have hmem : spacePoint 0 (1 / 2) (bump (1 / 2)) ∈ N :=
    hN (show spaceHeight _ 0 (spacePoint 0 (1 / 2) (bump (1 / 2))) = 0 by
      rw [spaceHeight_spacePoint]
      rfl)
  have h1 : spacePoint 0 (1 / 2) (bump (1 / 2)) ∈
      ((spaceGrid bump contDiff_bump bump_nonneg).tuple 2 1).leSet ∩ N :=
    ⟨(mem_leSet_spaceCut _ (contDiff_const.mul contDiff_bump) 2 _).2 (by
      rw [spaceHeight_spacePoint]
      simp), hmem⟩
  have h2 := (mem_leSet_spaceCut _ (contDiff_const.mul contDiff_bump) 2 _).1
    ((Set.ext_iff.1 hl _).1 h1).1
  rw [spaceHeight_spacePoint] at h2
  have h3 : bump (1 / 2) ≤ 0 := by simpa using h2
  exact absurd hpos (not_lt.2 h3)

end Space

/-! ### A grid on the torus in three-space -/

section Torus

/-- The levels `-3`, `0`, `3` at which the torus is cut in each of the first two coordinates. -/
noncomputable def torusCutLevels : Fin 3 →o ℝ :=
  ⟨fun j => 3 * ((j : ℝ) - 1), fun j j' h => by
    have : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast h
    linarith⟩

theorem torusCutLevels_apply (j : Fin 3) : torusCutLevels j = 3 * ((j : ℝ) - 1) := rfl

/-- Near `0` every value of a family of distinct ones of the first two coordinates, each shifted
by one of `-3`, `0`, `3`, is regular on the torus over the point: near the levels `±3` there are
no points, and an equator is nowhere near the axis. -/
theorem isJointHeightFunction_torusLevels {ι : Type} [Fintype ι] (k : ι → Fin 2)
    (hk : Function.Injective k) (j : ι → Fin 3) :
    torusOverPoint.IsJointHeightFunction
      (fun (z : torusMan) i => torusCoord (k i).castSucc z - torusCutLevels (j i)) := by
  refine ⟨contMDiff_pi_space.2 fun i => (contMDiff_torusCoord _).sub contMDiff_const,
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ι → ℝ) (one_half_pos (α := ℝ))) ?_⟩
  intro t ht u (z : torusMan) _ hz w
  rw [Metric.mem_ball, dist_zero_right] at ht
  have hsmall : ∀ i, |torusCoord (k i).castSucc z| < 1 / 2 := by
    intro i
    have h1 : torusCoord (k i).castSucc z - torusCutLevels (j i) = t i := congrFun hz i
    have h2 : |t i| < 1 / 2 := ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm t i)).trans_lt ht
    have h3 : |torusCoord (k i).castSucc z| ≤ 5 / 2 := abs_torusCoord_le (k i) z
    rw [abs_lt] at h2 ⊢
    rw [abs_le] at h3
    generalize j i = l at h1
    fin_cases l <;> norm_num [torusCutLevels_apply] at h1 <;> constructor <;> linarith
  obtain ⟨W, hW, hW'⟩ : ∃ W : Fin 2 → ℝ, (∀ i, W (k i) = w i) ∧
      (((torusDiffeo z).2 : ℂ).im ≠ 0 ∨
        torusCoord 0 z * W 0 + torusCoord 1 z * W 1 = 0) := by
    classical
    rcases ne_or_eq ((torusDiffeo z).2 : ℂ).im 0 with hs | hs
    · exact ⟨Function.extend k w 0, fun i => hk.extend_apply w 0 i, Or.inl hs⟩
    have hr : (3 / 2) ^ 2 ≤ torusCoord 0 z ^ 2 + torusCoord 1 z ^ 2 := by
      rw [torusCoord_zero_sq_add_one_sq]
      exact pow_le_pow_left₀ (by norm_num) (le_torusRadius z) 2
    have hsq : ∀ i, torusCoord (k i).castSucc z ^ 2 < 1 / 4 := fun i => by
      have h := abs_lt.1 (hsmall i)
      nlinarith
    by_cases h0 : ∃ i, k i = 0
    · obtain ⟨i, hi⟩ := h0
      have h1 : torusCoord 0 z ^ 2 < 1 / 4 := by simpa [hi] using hsq i
      have hy : torusCoord 1 z ≠ 0 := fun h => by rw [h] at hr; nlinarith
      refine ⟨![w i, -(torusCoord 0 z * w i) / torusCoord 1 z], fun i' => ?_, Or.inr ?_⟩
      · have hi' : k i' = 0 := by
          by_contra h
          have h' : k i' = 1 :=
            ((Fin.exists_fin_two (p := fun l => k i' = l)).1 ⟨_, rfl⟩).resolve_left h
          have h2 : torusCoord 1 z ^ 2 < 1 / 4 := by simpa [h'] using hsq i'
          linarith
        rw [hk (hi'.trans hi.symm), hi]
        rfl
      · show torusCoord 0 z * w i + torusCoord 1 z * (-(torusCoord 0 z * w i) / torusCoord 1 z) = 0
        field_simp
        ring
    · have h1' : ∀ i, k i = 1 := fun i => by
        exact ((Fin.exists_fin_two (p := fun l => k i = l)).1 ⟨_, rfl⟩).resolve_left
          fun h => h0 ⟨i, h⟩
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · exact ⟨0, fun i => isEmptyElim i, Or.inr (by simp)⟩
      have h1 : torusCoord 1 z ^ 2 < 1 / 4 := by simpa [h1' i] using hsq i
      have hx : torusCoord 0 z ≠ 0 := fun h => by rw [h] at hr; nlinarith
      refine ⟨![-(torusCoord 1 z * w i) / torusCoord 0 z, w i], fun i' => ?_, Or.inr ?_⟩
      · rw [hk ((h1' i').trans (h1' i).symm), h1' i]
        rfl
      · show torusCoord 0 z * (-(torusCoord 1 z * w i) / torusCoord 0 z) + torusCoord 1 z * w i = 0
        field_simp
        ring
  obtain ⟨v, hv⟩ := exists_mfderiv_torusCoord_eq k (fun i => torusCutLevels (j i)) z W hW'
  exact ⟨v, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, hv.trans (funext hW)⟩

/-- Each of the first two coordinates, shifted by one of `-3`, `0`, `3`, is a height function of
the torus over the point. -/
theorem isHeightFunction_torusCoord_sub (i : Fin 2) (j : Fin 3) :
    torusOverPoint.IsHeightFunction
      (fun z : torusMan => torusCoord i.castSucc z - torusCutLevels j) := by
  obtain ⟨hs, hn⟩ := isJointHeightFunction_torusLevels (fun _ : Unit => i)
    (Function.injective_of_subsingleton _) fun _ => j
  refine isHeightFunction_of_mem_nhds (contMDiff_pi_space.1 hs ()) ?_
  have hc : Continuous fun t : ℝ => fun _ : Unit => t := continuous_pi fun _ => continuous_id
  refine Filter.mem_of_superset (hc.tendsto 0 hn) fun t ht u (z : torusMan) hu hz w => ?_
  obtain ⟨v, hv0, hv⟩ := ht u z hu (funext fun _ => hz) fun _ => w
  exact ⟨v, hv0, (mfderiv_pi_apply (M := torusMan)
    (contMDiff_pi_space.2 fun _ : Unit => (contMDiff_torusCoord i.castSucc).sub contMDiff_const)
    z v ()).symm.trans (congrFun hv ())⟩

/-- The cut of the torus by the plane on which the `i`-th coordinate is the `j`-th level. -/
noncomputable def torusCut (i : Fin 2) (j : Fin 3) : torusOverPoint.Cut where
  lt := {z : torusMan | torusCoord i.castSucc z < torusCutLevels j}
  eq := {z : torusMan | torusCoord i.castSucc z = torusCutLevels j}
  gt := {z : torusMan | torusCutLevels j < torusCoord i.castSucc z}
  exists_height := ⟨fun z : torusMan => torusCoord i.castSucc z - torusCutLevels j,
    isHeightFunction_torusCoord_sub i j,
    Set.ext fun z => sub_neg (a := torusCoord i.castSucc z) (b := torusCutLevels j),
    Set.ext fun z => sub_eq_zero (a := torusCoord i.castSucc z) (b := torusCutLevels j),
    Set.ext fun z => sub_pos (a := torusCoord i.castSucc z) (b := torusCutLevels j)⟩

/-- The side `C_≤` of a cut of the torus is the part where the coordinate is at most the level. -/
theorem leSet_torusCut (i : Fin 2) (j : Fin 3) :
    (torusCut i j).leSet = {z : torusMan | torusCoord i.castSucc z ≤ torusCutLevels j} :=
  Set.ext fun z => show torusCoord i.castSucc (z : torusMan) < _ ∨ _ = _ ↔ _ from le_iff_lt_or_eq.symm

/-- The torus in three-space over the point, cut in the first two directions along the planes
`x = -3, 0, 3` and `y = -3, 0, 3`: a grid of three cuts in each of the two directions. -/
noncomputable def torusGrid : torusOverPoint.CutGrid fun _ => ⦋2⦌ where
  tuple i := ⟨torusCut i, fun j j' h => by
    show (torusCut i j).leSet ⊆ (torusCut i j').leSet
    rw [leSet_torusCut, leSet_torusCut]
    exact fun z hz => le_trans (show torusCoord i.castSucc z ≤ _ from hz) (torusCutLevels.2 h)⟩
  transversal s j := ⟨fun (z : torusMan) (i : ↥s) =>
      torusCoord (i : Fin 2).castSucc z - torusCutLevels (j i),
    isJointHeightFunction_torusLevels _ Subtype.val_injective _,
    fun i => ⟨isHeightFunction_torusCoord_sub _ _,
      Set.ext fun z => sub_neg (a := torusCoord (i : Fin 2).castSucc z) (b := torusCutLevels (j i)),
      Set.ext fun z =>
        sub_eq_zero (a := torusCoord (i : Fin 2).castSucc z) (b := torusCutLevels (j i)),
      Set.ext fun z =>
        sub_pos (a := torusCoord (i : Fin 2).castSucc z) (b := torusCutLevels (j i))⟩⟩

/-- The torus lies strictly between the outer cuts of its grid, and its middle cuts meet it. -/
theorem openRegion_torusGrid_and_nonempty_eq :
    torusGrid.openRegion Finset.univ (fun _ => 0) (fun _ => 2) = univ ∧
      ∀ i, (torusGrid.tuple i 1).eq.Nonempty := by
  have h0 : torusCutLevels 0 = -3 := by norm_num [torusCutLevels_apply]
  have h1 : torusCutLevels 1 = 0 := by norm_num [torusCutLevels_apply]
  have h2 : torusCutLevels 2 = 3 := by norm_num [torusCutLevels_apply]
  refine ⟨eq_univ_of_forall fun z => mem_iInter₂.2 fun i _ => ?_, fun i => ?_⟩
  · have h := abs_le.1 (abs_torusCoord_le i (z : torusMan))
    show torusCutLevels 0 < torusCoord i.castSucc z ∧ torusCoord i.castSucc z < torusCutLevels 2
    rw [h0, h2]
    constructor <;> linarith
  · fin_cases i
    · refine ⟨torusDiffeo.symm (Circle.exp (Real.pi / 2), 1), show torusCoord 0 _ = _ from ?_⟩
      rw [h1]
      simp [torusCoord, Circle.coe_exp]
    · refine ⟨torusDiffeo.symm (1, 1), show torusCoord 1 _ = _ from ?_⟩
      simp [torusCoord, torusCutLevels_apply]

/-- The grid on the torus is compact. -/
theorem isCompact_torusGrid : torusGrid.IsCompact :=
  haveI : CompactSpace torusOverPoint.redTotal := inferInstanceAs (CompactSpace torusMan)
  isCompact_of_compactSpace torusGrid

end Torus

end CutSanity

end FEmb

end StructuredManifoldSite
