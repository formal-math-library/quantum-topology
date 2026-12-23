/-
Doubles and connecting manifolds of oriented world sheets.
-/
import Canon.AlgebraicTopology.SingularCohomology.Functor
import Canon.DGGPR.DecoratedCobordism
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Manifold.Orientation.Prod

/-!
# The double and the connecting manifold of a world sheet

For a function `h` on the world sheet `X` that vanishes exactly on the boundary, regularly, and is
positive inside, the connecting manifold of `X` is the region `t² ≤ h x` of `X × ℝ` and the double
is its boundary `t² = h x`: two sheets `t > 0` and `t < 0` over the interior, joined along the
boundary.  The involution is `t ↦ -t` and `X` lies in the middle as `t = 0`.

## Main definitions

* `DefectTQFT.FRS.IsBoundaryDefining`: a regular equation of the boundary.
* `DefectTQFT.FRS.Double X`: doubles of `X`, as decorated surfaces.
* `DefectTQFT.FRS.Double.IsConnectingManifold`: a bordism from the empty surface to the double is
  the connecting manifold.
-/

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The standard orientation of the real line. -/
def realLine : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Module.Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (Module.finrank_self ℝ).symm)).orientation

/-- The function `h` is a regular equation of the boundary of the surface `X`: it is smooth, it is
`0` exactly on the boundary, positive elsewhere, and its differential at boundary points is not
zero. Every surface has one (`DefectTQFT.FRS.exists_isBoundaryDefining`), and it is unique up to a
positive smooth factor (`DefectTQFT.FRS.isBoundaryDefining_iff_exists_mul`).

See more: standard textbooks -/
structure IsBoundaryDefining {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] (h : X → ℝ) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h
  /-- It is nowhere negative. -/
  nonneg : ∀ x, 0 ≤ h x
  /-- Its zeros are the boundary points. -/
  eq_zero_iff : ∀ x, h x = 0 ↔ x ∈ (𝓡∂ 2).boundary X
  /-- It is regular on the boundary. -/
  mfderiv_ne_zero : ∀ x ∈ (𝓡∂ 2).boundary X, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The derivative of the real function `f` at `s` along the tangent vector `v`. -/
def rateAlong {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (f : S → ℝ) (s : S) (v : TangentSpace (𝓡 2) s) : ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f s v

/-- A double of the oriented world sheet `X`, two copies of it glued along the boundary: a decorated
surface `Ŝ` with an embedding in `X × ℝ` onto `t² = h x`, for a regular equation `h` of the
boundary.  Every sheet has one; the doubles are the source's quotient `Or(X)/~` with its marked
points and arcs (`DefectTQFT.FRS.Double.exists_orientationQuotient`) and the Lagrangian subspace
`Ker f_*` (`DefectTQFT.FRS.Double.exists_map_lagrangian_eq_ker`).

Convention: oriented sheets in `X × ℝ`; our ends have outward normals, the source's inward, so `X` and `X̂` get reversed 2-orientations and `t` changes sign: the sheet `t > 0`, oriented as `X`, is `[p, or₂]`, with `U`; `(U,+)` has its core into `M` (frs p.23), so `positive = false`; germs become band normals. 

* The sheet `t > 0` is oriented as `X`, the sheet `t < 0` oppositely.
* The Lagrangian subspace is the kernel of the inclusion into the region `t² ≤ h x` on first
  homology, in Poincaré dual form.
* A bulk insertion gives a point coloured `U` above it and one coloured `V` below it, a boundary
  insertion one point; their ribbons are directed into the region.
* The framing vector is the germ turned by minus a right angle in the double: above, followed by
  the germ it is a positive basis of `X`; below, the germ followed by it; at a boundary insertion
  it is vertical, upwards exactly when the germ is positive for the boundary orientation.

See more: ffrs-tft-construction-rcft p.53
See more: ffrs-tft-construction-rcft p.52
See more: frs-tft-construction-rcft p.23 -/
structure Double (X : WorldSheet k A) where
  /-- The equation of the boundary. -/
  height : X.carrier → ℝ
  /-- It is regular. -/
  isBoundaryDefining : IsBoundaryDefining height
  /-- The double as a decorated surface. -/
  surface : DGGPR.DecoratedSurface C
  /-- The embedding of the double. -/
  incl : C(surface.surface.carrier, X.carrier × ℝ)
  /-- The embedding is smooth. -/
  contMDiff_incl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ incl
  /-- It is injective. -/
  injective_incl : Function.Injective incl
  /-- Its differential is injective. -/
  injective_mfderiv_incl :
    ∀ s, Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) incl s)
  /-- Its image is the level set. -/
  range_incl : range incl = {p : X.carrier × ℝ | p.2 ^ 2 = height p.1}
  /-- The upper sheet is oriented as `X`. -/
  upper_orientation : ∀ s, 0 < (incl s).2 →
    surface.surface.orientation.PreservesAt X.orientation (fun y => (incl y).1) s
  /-- The lower sheet is oriented oppositely. -/
  lower_orientation : ∀ s, (incl s).2 < 0 →
    surface.surface.orientation.PreservesAt (-X.orientation) (fun y => (incl y).1) s
  /-- The Lagrangian subspace: the classes that extend to the connecting region. -/
  lagrangian_eq : surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1
    (⟨fun s => ⟨incl s, (show incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = height p.1} from
        range_incl ▸ mem_range_self s).le⟩, incl.continuous.subtype_mk _⟩ :
      C(surface.surface.carrier, {p : X.carrier × ℝ // p.2 ^ 2 ≤ height p.1})))
  /-- The points over a bulk insertion. -/
  marks_bulk : ∀ (b : X.Bulk) (above : Bool), ∃ m ∈ surface.marks,
    incl m.pt = (X.bulkPt b, (if above then 1 else -1) * Real.sqrt (height (X.bulkPt b))) ∧
    m.positive = false ∧ m.colour = (if above then X.bulkLeft b else X.bulkRight b) ∧
    if above then IsPositivePair X.orientation (X.bulkPt b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m.pt m.vec) (X.bulkVec b)
      else IsPositivePair X.orientation (X.bulkPt b) (X.bulkVec b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m.pt m.vec)
  /-- The framings above and below a bulk insertion lie over opposite directions. -/
  marks_bulk_opposite : ∀ (b : X.Bulk), ∀ m ∈ surface.marks, ∀ m' ∈ surface.marks,
    (incl m.pt).1 = X.bulkPt b → (incl m'.pt).1 = X.bulkPt b →
    0 < (incl m.pt).2 → (incl m'.pt).2 < 0 →
      ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m'.pt m'.vec) =
        -c • tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m.pt m.vec)
  /-- The point at a boundary insertion. -/
  marks_bdry : ∀ b : X.Bdry, ∃ m ∈ surface.marks, incl m.pt = (X.bdryPt b, 0) ∧
    m.positive = false ∧ m.colour = X.bdryColour b ∧
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (incl y).1) m.pt m.vec = 0 ∧
    (IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
      0 < rateAlong (fun y => (incl y).2) m.pt m.vec) ∧
    (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
      rateAlong (fun y => (incl y).2) m.pt m.vec < 0)
  /-- There is no other marked point. -/
  marks_over : ∀ m ∈ surface.marks, (incl m.pt).1 ∈ range X.bulkPt ∪ range X.bdryPt

namespace Double

variable [RightRigidCategory C] {X : WorldSheet k A} (D : Double X)

/-- The bordism `W` from the empty surface to the double is, through `e`, the connecting manifold
of the world sheet: `e` embeds it into `X × ℝ` onto the region `t² ≤ h x`, preserving the product
orientation, and on the outgoing end it is the embedding of the double.  Every double has one,
`DefectTQFT.FRS.Double.exists_connectingManifold`, and it is the source's quotient of the product of
the double and `[-1, 1]`, with its boundary, its orientation and, up to isotopy, the sheet in its
middle, `DefectTQFT.FRS.Double.IsConnectingManifold.exists_isQuotientMap_prod`.

See more: ffrs-tft-construction-rcft p.53
Convention: for oriented sheets: the region `t² ≤ h x` of `X × ℝ`, homeomorphic to `(X̂ × [-1, 1])/~` relative to the boundary; `X` is `t = 0`, with `∂X` on the boundary where the source's lines of folds are inside, so networks push boundary edges in; product orientation, outward normal giving the double. -/
structure IsConnectingManifold
    (W : BordismB (DGGPR.DecoratedSurface.empty (C := C)).surface D.surface.surface)
    (e : W.carrier → X.carrier × ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e
  /-- It is injective. -/
  injective : Function.Injective e
  /-- It preserves orientation, with invertible differential. -/
  preserves : W.orientation.Preserves (X.orientation.prod realLine) e
  /-- Its image is the region. -/
  range_eq : range e = {p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1}
  /-- The outgoing end is the double. -/
  outEnd : ∀ s, e (W.outEnd s) = D.incl s

end Double

end DefectTQFT.FRS

end
