/-
The regions of the row and their charts on the rounded handlebody.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile

/-!
# Regions of the row

A region of `g` slots from the slot `a` consists of the triangles of the row at these slots and at
the `g + 1` gaps beside them.  Its lens is the image of the rounded handlebody of genus `g` by a
chart that keeps the height: on the boundary it sends a fixed decomposition of the disc with `g`
holes to the straight triangles, inside it is smooth.

## Main definitions

* `FieldTheoryResults.Orbifold.RegionIndex`, `regionTri`: the triangles of a region.
* `FieldTheoryResults.Orbifold.regionPoint`, `regionSet`, `regionInside`: its straight points.
* `FieldTheoryResults.Orbifold.IsRegionPattern`: the decompositions of the disc with holes.
* `FieldTheoryResults.Orbifold.IsRegionChart`: the charts.
-/

open Set
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Index number rowTable slots)
open Canon.HandlebodyProfile (profile rounded edge)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The triangles of a region of `g` slots: two at every slot and at every gap. -/
abbrev RegionIndex (g : ℕ) : Type :=
  (Fin g × Bool) ⊕ (Fin (g + 1) × Bool)

/-- The triangle of the row of a triangle of the region from the slot `a`. -/
def regionTri {n g a : ℕ} (h : a + g ≤ n) : RegionIndex g → Fin (4 * (n + 1))
  | .inl (k, b) => number n (.inl (⟨a + k, by omega⟩, b))
  | .inr (k, b) => number n (.inr (.inl (⟨a + k, by omega⟩, b)))

/-- A straight point of a triangle of a region, in the increasing order of the corners. -/
def regionPoint {n g a : ℕ} (h : a + g ≤ n) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  point (position (slots n)) (fun i => (rowTable n i).1) (regionTri h x) q

/-- The straight points of a region. -/
def regionSet {n g a : ℕ} (h : a + g ≤ n) : Set ℂ :=
  ⋃ x, range (regionPoint h x)

/-- Two points of triangles of a region that are one point of the page: one straight point, and
inside a slit one side of it. -/
def IsOnePagePoint {n g a : ℕ} (h : a + g ≤ n) (x x' : RegionIndex g)
    (q q' : stdSimplex ℝ (Fin 3)) : Prop :=
  regionPoint h x q = regionPoint h x' q' ∧
    ∀ k b, x = .inl (k, b) → x' = .inl (k, !b) → ∃ l, q l = 1

/-- The straight points inside a region, off the slits. -/
def regionInside {n g a : ℕ} (h : a + g ≤ n) : Set ℂ :=
  interior (regionSet h) ∩ Cell.straightDomain (slots n)

/-- The profile of the rounded handlebody of genus `g` over a point of the plane. -/
def planeProfile (g : ℕ) (u : ℝ × ℝ) : ℝ :=
  profile g (Skein.ofCoords3 (u.1, u.2, 0))

/-- The rounded handlebody with its surface. -/
def closedRounded (g : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ^ 2 ≤ planeProfile g (p.1, p.2.1)}

/-- The inside of the rounded handlebody. -/
def openRounded (g : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ^ 2 < planeProfile g (p.1, p.2.1)}

/-- **A decomposition of the disc with `g` holes** into the triangles of a region: they cover,
open points lie inside and are points of one triangle only, they fit together as on the page,
and the middles are in the flat part. -/
structure IsRegionPattern (g : ℕ) (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) : Prop where
  /-- The triangles cover the disc with holes. -/
  cover : ⋃ x, range (δ x) = {u | 0 ≤ planeProfile g u}
  /-- An open point is inside. -/
  pos : ∀ x q, (∀ l, 0 < (q : stdSimplex ℝ (Fin 3)) l) → 0 < planeProfile g (δ x q)
  /-- An open point is in one triangle only. -/
  eq_of_eq : ∀ x x' q q', (∀ l, 0 < (q : stdSimplex ℝ (Fin 3)) l) → δ x q = δ x' q' →
    x = x' ∧ q = q'
  /-- Two points have one image exactly when they are one point of the page. -/
  glue : ∀ (h : 1 + g ≤ g + 2) x x' q q', δ x q = δ x' q' ↔ IsOnePagePoint h x x' q q'
  /-- The middles are in the flat part. -/
  flat : ∀ x, ∀ᶠ u in 𝓝 (δ x stdSimplex.barycenter), planeProfile g u = edge

/-- **A chart of the region on the rounded handlebody**: on its surface it is the straight
triangle, inside it is smooth and positive at every height and onto the points under the lens,
and about the middles of the triangles it does not depend on the height. -/
structure IsRegionChart {n g a : ℕ} (h : a + g ≤ n)
    (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K : ℝ × ℝ × ℝ → ℂ) : Prop where
  /-- The chart reaches the surface. -/
  continuousOn : ContinuousOn K (closedRounded g)
  /-- Inside it is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ K (openRounded g)
  /-- Inside it is positive at every height. -/
  cross_pos : ∀ p ∈ openRounded g,
    0 < (fderiv ℝ K p (1, 0, 0)).re * (fderiv ℝ K p (0, 1, 0)).im -
      (fderiv ℝ K p (1, 0, 0)).im * (fderiv ℝ K p (0, 1, 0)).re
  /-- Inside it is injective at every height. -/
  injOn : InjOn (fun p => (K p, p.2.2)) (openRounded g)
  /-- On the surface it is the straight triangle. -/
  boundary : ∀ x q t, t ^ 2 = planeProfile g (δ x q) →
    K ((δ x q).1, (δ x q).2, t) = regionPoint h x q
  /-- The profile depends on the straight point only. -/
  profile_eq : ∀ x x' q q', regionPoint h x q = regionPoint h x' q' →
    planeProfile g (δ x q) = planeProfile g (δ x' q')
  /-- The profile is positive exactly inside the region. -/
  profile_pos_iff : ∀ x q, 0 < planeProfile g (δ x q) ↔ regionPoint h x q ∈ regionInside h
  /-- The inside goes onto the points under the lens. -/
  image_inside : (fun p => (K p, p.2.2)) '' openRounded g =
    {z | ∃ x q, regionPoint h x q = z.1 ∧ z.2 ^ 2 < planeProfile g (δ x q)}
  /-- About the middles the height does not matter. -/
  middle : ∀ x, ∀ᶠ u in 𝓝 (δ x stdSimplex.barycenter), ∀ t, t ^ 2 ≤ edge →
    K (u.1, u.2, t) = K (u.1, u.2, √edge)

variable {n g a : ℕ} {h : a + g ≤ n} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℂ}

/-- The inside of the rounded handlebody is open. -/
theorem isOpen_openRounded (g : ℕ) : IsOpen (openRounded g) :=
  isOpen_lt (by fun_prop)
    ((Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop))

/-- The rounded handlebody with its surface, in the coordinates of the domain. -/
theorem mem_closedRounded_iff (p : ℝ × ℝ × ℝ) :
    p ∈ closedRounded g ↔ 0 ≤ rounded g (Skein.ofCoords3 p) := by
  have e : planeProfile g (p.1, p.2.1) = profile g (Skein.ofCoords3 p) :=
    Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])
  simp [closedRounded, rounded, e, Skein.ofCoords3]

/-- A point of the region is a point of one of its triangles. -/
theorem IsRegionChart.inside_eq_image (hK : IsRegionChart h δ K) :
    regionInside h = {z | ∃ x q, regionPoint h x q = z ∧ 0 < planeProfile g (δ x q)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, q, rfl⟩ := mem_iUnion.1 (interior_subset hz.1)
    exact ⟨x, q, rfl, (hK.profile_pos_iff x q).2 hz⟩
  · rintro ⟨x, q, rfl, hq⟩
    exact (hK.profile_pos_iff x q).1 hq

end FieldTheoryResults.Orbifold

end
