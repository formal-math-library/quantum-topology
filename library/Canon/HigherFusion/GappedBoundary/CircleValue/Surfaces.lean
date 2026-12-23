/-
Planar surfaces, from the circles round some discs up to the circle round a large disc.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarCuts
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSpace

/-!
# Planar surfaces

A disc of the plane with some smaller discs removed is a surface with one outgoing boundary circle
and any number of incoming ones: without holes a disc, with one hole a cylinder, with two holes a
pair of pants. Here it is the graph of a height function over the plane, with the circles round the
holes at its lower end and the circle round the large disc at its upper end.

## Main definitions

* `AdditionalLemmas.Discs.SurfaceFamily l`: planar surfaces as 3-framed bordisms, and simplices of such.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.Discs

/-- The 3-framed bordisms over `⟨m⟩` with `a` steps in the direction `t₁`: for `a = 0` tuples of
closed curves, for `a = 1` tuples of surfaces. -/
abbrev Bord (m a : ℕ) : NUpleSimplicialSpace.{0} 1 :=
  (grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)

/-- From the height `c` to `c + 1` the graph of `h` consists of the circles round the discs of `D`,
each of which rises from inside its disc to the outside. -/
def HasCircles (D : Set ((ℝ × ℝ) × ℝ × ℝ)) (c : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  (∀ d ∈ D, ∀ q, -1 / 8 < discHeight d q → discHeight d q < 9 / 8 → h q = discHeight d q + c) ∧
    (∀ d ∈ D, ∀ q, discHeight d q ≤ -1 / 8 → h q < c) ∧
    ∀ q, (∀ d ∈ D, 9 / 8 ≤ discHeight d q) → c + 1 < h q

/-- The graph `t₁ = h (x, t₀)` in a box, for a function that varies over the simplex, with the
framing of the plane: a tangent vector is sent to its components along `x`, `t₀` and `t₂`. -/
def framedGraph {k : Fin 3 → ℕ} {l : ℕ} (I : ∀ i, IntSimplex (k i) l)
    (h : (Fin (l + 1) → ℝ) → ℝ × ℝ → ℝ) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l) :=
  {z | ∃ (x : Total 1 3 l) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)), x.2 ∈ boxFamily I ∧
    h x.2.2.1 (x.1 0, x.2.1 0) = x.2.1 1 ∧
    fderiv ℝ (h x.2.2.1) (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1 ∧
    ((x.toInf, extendZero 1 u.1, u.2), ⟨PUnit.unit, boundingForm u⟩) = z}

/-- **Planar surfaces**: the disc of the bounding circle with some smaller discs removed, as a
3-framed bordism from the circles round the small discs to the bounding circle. If no disc is
removed this is a disc, for one disc a cylinder, for two discs a pair of pants.

The surface is the graph `t₁ = h (x, t₀)` of a height over the plane, and its framing is that of the
plane. For `l = 0` this is a single surface. For `l = 1` it is the straight path between two
surfaces with the same circles, and in general their simplex of convex combinations.

See more: carqueville-runkel-introductory-lectures-tqft p.36
Convention: the small discs may be ellipses along the axes; at both ends the surface has a collar of height one, and it is multiplied by an interval, as a 2-morphism of the 3-category of bordisms. -/
structure SurfaceFamily (l : ℕ) where
  /-- The discs that are removed, by their steepness along `x` and `t₀` and their centre. -/
  discs : Set ((ℝ × ℝ) × ℝ × ℝ)
  /-- The height of the circles round them. -/
  level : ℝ
  /-- The heights of the surfaces at the vertices of the simplex. -/
  height : Fin (l + 1) → ℝ × ℝ → ℝ
  contDiff i : ContDiff ℝ ∞ (height i)
  /-- The lower end consists of the circles round the small discs. -/
  lower i : HasCircles discs level (height i)
  /-- The upper end, at the height `0`, is the bounding circle. -/
  upper i : HasCircles {((64, 64), 0, 1 / 2)} 0 (height i)
  /-- The surfaces as bordisms. -/
  bordism : ((Bord 1 1).obj (op (zeroIndex 1))) _⦋l⦌
  /-- In the direction `t₀` they have the cuts of the bounding circle. -/
  cut_zero j p : (bordism.1.1 0).a j p = ![0, 3 / 4] j ∧ (bordism.1.1 0).b j p = ![1 / 4, 1] j
  /-- In the direction `t₁` they are cut at the two ends. -/
  cut_one j p : (bordism.1.1 1).a j p = ![level, 0] j ∧ (bordism.1.1 1).b j p = ![level, 0] j + 1
  /-- In the direction `t₂` they are multiplied by the unit interval. -/
  cut_two j p : (bordism.1.1 2).a j p = 0 ∧ (bordism.1.1 2).b j p = 1
  /-- They are the graphs of the heights. -/
  graph : bordism.1.2 0 = framedGraph bordism.1.1 fun p q =>
    ∑ i, ExtSimplex.mixWeight i p * height i q

end AdditionalLemmas.Discs

end
