/-
Pictures of objects and morphisms of the bordism category of 2-framed manifolds, drawn in the
Euclidean plane, and the identification of such pictures under translations and reflections.
-/
import Canon.Geometry.Manifold.Bordism.FramedTwo
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Pictures in the plane of the framed bordism 2-category

A picture of dimension `d ≤ 2` is a compact `d`-dimensional submanifold with corners of the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`, with the extra data that objects (`d = 0`), 1-morphisms (`d = 1`) and
2-morphisms (`d = 2`) of the bordism 2-category of 2-framed manifolds carry: arrows of time,
drawn as vectors, an orthonormal 2-framing, and constancy data at the corners.

## Main definitions

* `Bordism.PlanePicture`: a picture in the plane.
* `Bordism.PlanePicture.Related`: two pictures differ by a translation, or by a translation and
  a reflection in a horizontal or in a vertical line.
-/

open scoped ContDiff InnerProductSpace

namespace Bordism

namespace PlanePicture

/-- `IsCornerChart d k S x φ`: the open partial diffeomorphism `φ` of the plane takes `x` to the
origin and, on its source, the set `S` to the points `y` whose coordinates `i ≥ d` vanish and
whose coordinates `i < k` are nonnegative.  Thus `S` is, near `x`, a `d`-manifold with corners,
and `x` has codimension `k` in it. -/
def IsCornerChart (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) : Prop :=
  x ∈ φ.source ∧ φ x = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    φ '' (S ∩ φ.source) =
      {y | ∀ i : Fin 2, (d ≤ i.val → y i = 0) ∧ (i.val < k → 0 ≤ y i)} ∩ φ.target

/-- The points of codimension `k` of a `d`-manifold with corners `S` in the plane: the interior
for `k = 0`, the edges for `k = 1`, the corners for `k = 2`. -/
def stratum (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) : Set S :=
  {x | k ≤ d ∧ ∃ φ, IsCornerChart d k S x φ}

end PlanePicture

open PlanePicture in
/-- A picture in the Euclidean plane of an object or a morphism of the bordism 2-category of
2-framed manifolds.  Its data are

* a compact subset `support` of the plane that is a smooth submanifold with corners of pure
  dimension `dim ≤ 2`;
* arrows of time: at each point an ordered list of linearly independent unit vectors, namely
  `2 - (dim - k)` of them at a point of codimension `k` off the intervals of constancy and two at
  every point of such an interval, continuous along each stratum; at a point of the boundary the
  arrows of the adjacent stratum that carries fewer are, as limits, the first ones;
* an orthonormal 2-framing of the plane along the support, continuous on it;
* constancy data: a free involution of the corners and an embedding of `[0, 1] × C` in the edges,
  where `C` is the set of its orbits, written as an injective path from each corner to its
  partner, along which the list of arrows is constant (`Bordism.ConstancyData`); as in (2.1) of
  Freed–Teleman the embedding itself is data, not only its image.  The first of the two arrows on
  an interval agrees with the arrow of the edge that leaves the interval at the corner; the second
  is normal to the interval.

See more: freed-teleman-gapped-boundary-3d p.12
See more: freed-teleman-gapped-boundary-3d p.12
See more: freed-teleman-gapped-boundary-3d p.11
Convention: arrows are unit vectors for oriented lines, the last ones normal to their stratum. -/
structure PlanePicture where
  /-- The dimension: `0` for an object, `1` for a 1-morphism, `2` for a 2-morphism. -/
  dim : ℕ
  dim_le : dim ≤ 2
  /-- The manifold with corners in the plane. -/
  support : Set (EuclideanSpace ℝ (Fin 2))
  isCompact_support : IsCompact support
  exists_chart : ∀ x : support, ∃ k, x ∈ stratum dim k support
  /-- The arrows of time at a point of the support. -/
  arrows : support → List (EuclideanSpace ℝ (Fin 2))
  norm_arrows : ∀ x, ∀ w ∈ arrows x, ‖w‖ = 1
  linearIndependent_arrows : ∀ x,
    LinearIndependent ℝ fun i : Fin (arrows x).length => (arrows x).get i
  /-- The constancy data: along its intervals the list of arrows is that of the corners. -/
  constancy : ConstancyData (stratum dim 2 support) (stratum dim 1 support) arrows
  /-- The number of arrows at a corner, and at a point off the intervals of constancy. -/
  length_arrows : ∀ k, ∀ x ∈ stratum dim k support,
    k = 2 ∨ x ∉ ⋃ c, Set.range (constancy.path c) → (arrows x).length = 2 - (dim - k)
  /-- The last `2 - (dim - k)` arrows at a point of codimension `k` are normal to its stratum. -/
  inner_arrows : ∀ k ≤ dim, ∀ (x : support) φ, IsCornerChart dim k support x φ →
    ∀ w ∈ (arrows x).drop ((arrows x).length - (2 - (dim - k))),
      ∀ i : Fin 2, k ≤ i.val → i.val < dim →
        ⟪w, fderiv ℝ φ.symm 0 (EuclideanSpace.single i 1)⟫_ℝ = 0
  continuousOn_arrows : ∀ k j, ContinuousOn (fun x => (arrows x).getD j 0)
    (stratum dim k support)
  /-- At a point of codimension `k + 1` the first arrows are the limits of those of the stratum of
  codimension `k`, the intervals of constancy left aside. -/
  compatible_arrows : ∀ k, ∀ x ∈ stratum dim (k + 1) support, ∀ j < 2 - (dim - k),
    ContinuousWithinAt (fun y => (arrows y).getD j 0)
      (stratum dim k support \ ⋃ c, Set.range (constancy.path c)) x
  /-- The 2-framing `(f₁, f₂)`. -/
  frame : C(support, Fin 2 → EuclideanSpace ℝ (Fin 2))
  orthonormal_frame : ∀ x, Orthonormal ℝ (frame x)

namespace PlanePicture

/-- The reflection of the plane that changes the sign of the coordinate `j`: in the horizontal
axis for `j = 1`, in the vertical axis for `j = 0`. -/
noncomputable def axisReflection (j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- Two pictures are identified, as the same object or morphism, when some map
`g x = A x + v` of the plane carries one to the other, where `A` is the identity or the
reflection in a horizontal or a vertical axis: `g` carries the support onto the support, its
linear part `A` carries the framing and the arrows of time, vector by vector, to those at the
image point, and `g` carries the constancy embedding, which is part of the data of a picture, to
that of the image: the interval starting at a corner to the interval starting at the image of
the corner, parameter by parameter.

See more: freed-teleman-gapped-boundary-3d p.12
See more: freed-teleman-gapped-boundary-3d p.12
Convention: equal dimensions (automatic for non-empty pictures); `g` need not be unique. -/
def Related (P Q : PlanePicture) : Prop :=
  P.dim = Q.dim ∧
    ∃ A ∈ insert (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (Set.range axisReflection),
      ∃ v : EuclideanSpace ℝ (Fin 2),
      Q.support = (fun x => A x + v) '' P.support ∧
      (∀ (x : P.support) (y : Q.support), (y : EuclideanSpace ℝ (Fin 2)) = A x + v →
        Q.frame y = A ∘ P.frame x ∧ Q.arrows y = (P.arrows x).map A) ∧
      ∀ (c : stratum P.dim 2 P.support) (c' : stratum Q.dim 2 Q.support),
        (c'.1 : EuclideanSpace ℝ (Fin 2)) = A c.1 + v →
          ∀ t, (Q.constancy.path c' t : EuclideanSpace ℝ (Fin 2)) = A (P.constancy.path c t) + v

end PlanePicture

end Bordism
