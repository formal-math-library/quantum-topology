/-
Surfaces in the four-ball: cobordisms to the empty link, isotopies, symmetries of the boundary.
-/
import Canon.Knot.Cobordism
import Canon.Knot.Slice
import Canon.Knot.Sphere

/-!
# Surfaces in the four-ball up to isotopy

The closed unit ball `B⁴` of `ℝ⁴` with an interior ball removed is a product of the 3-sphere with
an interval, the outer sphere at time `0`.  So a link cobordism from a link of
`ℝ³ = S³ ∖ {pole}` to the empty link is a surface in `B⁴` bounded by that link.  Surfaces in the
ball are compared by ambient isotopies of the ball, smooth or topological, which may be asked to
fix the boundary sphere.

## Main definitions

* `Knot.IsProperBallSurface K S g`: `S` is a smooth surface of genus `g` properly embedded in the
  ball with boundary `K`.
* `Knot.LinkCobordism.orientedBallSurface C`: the oriented surface in the ball of a cobordism to
  the empty link, and `Knot.LinkCobordism.ballSurface C`, its set of points.
* `Knot.TopologicallyIsotopicRelBoundary`, `Knot.SmoothlyIsotopicRelBoundary`: isotopy of subsets
  of the ball fixing the boundary sphere.
* `Knot.SmoothlyIsotopicInBall`: smooth ambient isotopy in the ball, the boundary free to move.
* `Knot.HasTrivialSymmetryGroup K`: every symmetry of the knot `K` is trivial.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot

/-- The subset `S` of `ℝ⁴` is a surface of genus `g` in the ball `B⁴` bounded by the knot `K` of
`S³ = ∂B⁴`: a compact connected orientable smooth surface, properly embedded and transverse to
the sphere, which meets the sphere in `K` (`Knot.IsSliceSurface`).

See more: hayden-sundberg-khovanov-homology-exotic p.15
See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: the surface is a set of points; being connected with one boundary circle it is orientable, and is oriented by an orientation of its boundary knot. -/
def IsProperBallSurface (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ) : Prop :=
  IsSliceSurface K S g

/-- The point of the ball that corresponds to the point `(x, t)` of `ℝ³ × ℝ`: on the ray through
`Knot.stereoInv x`, at the distance `1 - t / 2` from the centre. -/
def slabToBall (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (1 - p.2 / 2) • (stereoInv p.1 : EuclideanSpace ℝ (Fin 4))

/-- A pair of a set of points of `ℝ⁴` and a set of frames `(p, u, v)`, each a point and an ordered
pair of vectors: the data of an oriented surface. -/
def OrientedPoints : Type :=
  Set (EuclideanSpace ℝ (Fin 4)) ×
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))

/-- The points of the pair. -/
abbrev OrientedPoints.carrier (S : OrientedPoints) : Set (EuclideanSpace ℝ (Fin 4)) := S.1

/-- The frames of the pair. -/
abbrev OrientedPoints.frames (S : OrientedPoints) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) := S.2

/-- The oriented surface in the ball that a link cobordism `C` from a link `L` of `ℝ³` to the empty
link presents: `B⁴` less the open ball of radius `1 / 2` is `S³ × [0, 1]`, the unit sphere at time
`0`, and `ℝ³` is the sphere less the pole, so the point `(x, t)` of `C` becomes the point at
distance `1 - t / 2` from the centre on the ray through the image of `x`.  Only the times in
`[0, 1]` are used, not the cylinders that prolong `C`, so the surface lies in the ball and meets
the unit sphere in the image of `L`, which may have any number of components.  Its positively
oriented frames are the images of those of `C`: the partial derivatives, in their order, of the
composites with this map of the parametrizations on which the coframe of `C` is positive.

See more: hayden-sundberg-khovanov-homology-exotic p.5
See more: hayden-sundberg-khovanov-homology-exotic p.8
Convention: the removed ball has centre `0`, radius `1 / 2`, the pole is `(0, 0, 0, 1)`, the interval is affine in the radius; for every cobordism the orientation is that of `C`, carried over as the set of positive frames. -/
def LinkCobordism.orientedBallSurface {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (C : LinkCobordism L E) : OrientedPoints :=
  (slabToBall '' {p ∈ C.carrier | p.2 ∈ Icc 0 1},
    {f | ∃ V φ q, IsPositiveChart C.carrier C.coframe V φ ∧ q ∈ V ∧ (φ q).2 ∈ Icc 0 1 ∧
      f = (slabToBall (φ q), fderiv ℝ (slabToBall ∘ φ) q (1, 0),
        fderiv ℝ (slabToBall ∘ φ) q (0, 1))})

/-- The surface in the ball of a link cobordism `C` from a link to the empty link, as the set of
points of the oriented surface `C.orientedBallSurface`, to which the isotopy relations apply: the
points `(x, t)` of `C` with `t` in `[0, 1]`, at distance `1 - t / 2` from the centre on the rays
through the images of `x`.

See more: hayden-sundberg-khovanov-homology-exotic p.5
See more: hayden-sundberg-khovanov-homology-exotic p.8
Convention: the removed ball has centre `0`, radius `1 / 2`, the pole is `(0, 0, 0, 1)`, the interval is affine in the radius; for every cobordism the value is only the set of points of the oriented surface `C.orientedBallSurface`, which keeps the orientation of `C`; isotopies of surfaces move sets of points. -/
def LinkCobordism.ballSurface {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (C : LinkCobordism L E) : Set (EuclideanSpace ℝ (Fin 4)) :=
  C.orientedBallSurface.carrier

/-- The family `ψ` is a smooth ambient isotopy of the closed unit ball: it is smooth on the
product of the line with the ball, boundary included, starts at the identity, and each of its
maps is a diffeomorphism of the ball onto itself. -/
def IsBallIsotopy (ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2)
      (univ ×ˢ closedBall 0 1) ∧
    (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ 0 x = x) ∧
    ∀ t, MapsTo (ψ t) (closedBall 0 1) (closedBall 0 1) ∧
      ∃ φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
        ContDiffOn ℝ ∞ φ (closedBall 0 1) ∧ MapsTo φ (closedBall 0 1) (closedBall 0 1) ∧
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, φ (ψ t x) = x ∧ ψ t (φ x) = x

/-- The subsets `S` and `S'` of the closed unit ball are **smoothly isotopic rel boundary**: a
smooth ambient isotopy of the ball that fixes every point of the sphere at all times carries `S`
onto `S'`.

See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: the parameter runs over the line and the surface is moved by the map at time `1`; for connected surfaces with boundary the orientations then match, as the boundary is fixed pointwise. -/
def SmoothlyIsotopicRelBoundary (S S' : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧
    ∃ ψ, IsBallIsotopy ψ ∧
      (∀ t, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ t x = x) ∧ ψ 1 '' S = S'

/-- The subsets `S` and `S'` of the closed unit ball are **smoothly isotopic in the ball**: a
smooth ambient isotopy of the ball, free on the boundary sphere, carries `S` onto `S'`.

See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: the parameter runs over the line and the surface is moved by the map at time `1`; no orientations are compared, so to fail this relation is to fail the oriented one. -/
def SmoothlyIsotopicInBall (S S' : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧ ∃ ψ, IsBallIsotopy ψ ∧ ψ 1 '' S = S'

/-- The subsets `S` and `S'` of the closed unit ball are **topologically isotopic rel boundary**:
there is a family of homeomorphisms of the ball, continuous in the time and the point together,
that starts at the identity, fixes every point of the sphere at all times and at time `1` carries
`S` onto `S'`.

See more: hayden-sundberg-khovanov-homology-exotic p.15
See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: for connected surfaces with boundary the orientations then match, as the boundary is fixed pointwise. -/
def TopologicallyIsotopicRelBoundary (S S' : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧
    ∃ h : unitInterval → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous (fun p : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          h p.1 p.2) ∧
        h 0 = Homeomorph.refl _ ∧
        (∀ (t : unitInterval) (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 → h t x = x) ∧
        (fun x => (h 1 x : EuclideanSpace ℝ (Fin 4))) '' (Subtype.val ⁻¹' S) = S'

/-- The knot `K` of the 3-sphere has **trivial symmetry group**: every diffeomorphism of the pair
`(S³, K)`, whatever it does to the orientations of the sphere and of the knot, is joined to the
identity by a smooth family of diffeomorphisms of the pair.

See more: hayden-sundberg-khovanov-homology-exotic p.14
See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: the symmetry group is the group of all self-diffeomorphisms of the pair up to isotopy through such diffeomorphisms; the parameter of a family runs over the line. -/
def HasTrivialSymmetryGroup
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    f '' K.carrier = K.carrier →
    ∃ ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl (𝓡 3) _ ∞ ∧ ψ 1 = f ∧ ∀ t, ψ t '' K.carrier = K.carrier

end Knot

end
