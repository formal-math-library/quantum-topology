import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# CAT(0) spaces and CAT(0) groups

A geodesic metric space is CAT(0) when its geodesic triangles are no thicker than Euclidean
triangles with the same side lengths. A group is a CAT(0) group when it acts geometrically,
that is properly and cocompactly by isometries, on a complete CAT(0) space.

## Main definitions

* `EMetric.IsCATZero X`: the space `X` is a CAT(0) space.
* `EMetric.IsGeometricAction G X`: the action of `G` on `X` is geometric.
* `EMetric.IsCATZeroGroup G`: the group `G` is a CAT(0) group.
-/

open Set

namespace EMetric

/-- The space `X` is a CAT(0) space. It is a metric space, points at distance `0` being equal,
any two of its points are joined by a geodesic, and it satisfies the comparison inequality: for
a triangle with corners `a 0`, `a 1`, `a 2` and geodesic sides `γ i` of length `L i` from `a i`
to `a (i + 1)`, and for a Euclidean triangle `b 0`, `b 1`, `b 2` with the same side lengths, any
two points of the sides are at most as far apart as the points at the corresponding positions on
the sides of the Euclidean triangle.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Druţu, Kapovich, Geometric Group Theory, §3.11.1, Definitions 3.55, 3.56 and 3.58; Poulsen, A
gentle introduction to CAT(0) spaces, arXiv:2406.09883, Definition 3.1.1; Alexander, Kapovitch,
Petrunin, Invitation to Alexandrov geometry: CAT[0] spaces, arXiv:1701.03483, 2.2.1
Convention: distances may a priori be infinite, but geodesics have finite length, so they are finite; the empty space counts as CAT(0), and completeness is not part of the notion. -/
def IsCATZero (X : Type*) [PseudoEMetricSpace X] : Prop :=
  (∀ x y : X, edist x y = 0 → x = y) ∧
    (∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y) ∧
    ∀ (a : Fin 3 → X) (γ : Fin 3 → ℝ → X) (L : Fin 3 → ℝ)
      (b : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsGeodesic (γ i) (L i) (a i) (a (i + 1))) → (∀ i, dist (b i) (b (i + 1)) = L i) →
        ∀ i j, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L j),
          edist (γ i s) (γ j t) ≤
            edist (AffineMap.lineMap (k := ℝ) (b i) (b (i + 1)) (s / L i))
              (AffineMap.lineMap (k := ℝ) (b j) (b (j + 1)) (t / L j))

/-- The action of `G` on `X` is geometric: every element acts by an isometry, every point `x` has
a radius `r > 0` such that only finitely many elements move the open ball of radius `r` about `x`
to a set meeting that ball, and the translates of some compact set cover the space.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Wikipedia, CAT(0) group; Bosché, Tits compact CAT(0) spaces, arXiv:1106.0149
Convention: properness is the one by balls, which for a locally compact space is the same as finiteness for compact sets; the action is not required to be faithful. -/
def IsGeometricAction (G X : Type*) [Group G] [PseudoEMetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry fun x : X => g • x) ∧
    (∀ x : X, ∃ r : ℝ, 0 < r ∧
      {g : G | ((fun y : X => g • y) '' Metric.eball x (ENNReal.ofReal r) ∩
        Metric.eball x (ENNReal.ofReal r)).Nonempty}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ⋃ g : G, (fun y : X => g • y) '' K = univ

/-- The group `G` is a CAT(0) group: it acts geometrically on some non-empty complete CAT(0)
space.

See more: brady-mccammond-braids-posets-orthoschemes p.28
Convention: proper discontinuity is read as in `IsGeometricAction`; the space is non-empty and is taken in the lowest universe, which loses nothing, as such a space has at most continuum many points. -/
def IsCATZeroGroup (G : Type*) [Group G] : Prop :=
  ∃ (X : Type) (_ : PseudoEMetricSpace X) (_ : MulAction G X),
    Nonempty X ∧ CompleteSpace X ∧ IsCATZero X ∧ IsGeometricAction G X

end EMetric
