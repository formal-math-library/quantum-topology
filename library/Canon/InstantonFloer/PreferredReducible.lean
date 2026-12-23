/-
The preferred reducible singular connection of an oriented link in a closed oriented 3-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The preferred reducible connection `θ`

For an oriented link `K` in a closed oriented 3-manifold `Y`, Kronheimer and Mrowka perturb the
product connection of `SU(2) × Y` near `K` by `β(r) (i/4) η`.  Here `r` is the distance from `K`
in a tubular neighbourhood, `β` a cut-off function and `η` an angular 1-form, whose direction
comes from the orientations of `K` and `Y`.  Relative to the product connection the result is a
1-form on `Y ∖ K` with values in the line through `i = diag(i, -i)`.

## Main definitions

* `InstantonFloer.LinkTube o c`: tubular neighbourhoods of the components of an oriented link,
  compatible with the orientations.
* `InstantonFloer.IsCutoff`: the cut-off functions.
* `InstantonFloer.tubeAngularForm a`: the angular form of the model tube for the connection form
  `a` of the normal bundle.
* `InstantonFloer.preferredReducibleConnection`: the connection `θ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer

/-- The counterclockwise unit tangent vector of the circle at `s`, read in the model space. -/
def circleVelocity (s : Circle) : EuclideanSpace ℝ (Fin 1) :=
  Manifold.circleExpVelocity (Complex.arg s)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}

/-- The differential of `f : S¹ × ℂ → Y` at `p`, read in the model spaces. -/
def modelDifferential (f : Circle × ℂ → Y) (p : Circle × ℂ) :
    EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p

/-- The value on the positive frame of `S¹ × ℂ` at `p` of the determinant of the differential of
`f`, read in the chart at `f p`: the frame is the counterclockwise vector of the circle followed
by `1` and `i`. -/
def frameDet (f : Circle × ℂ → Y) (p : Circle × ℂ) : ℝ :=
  Matrix.det (Matrix.of fun j k : Fin 3 =>
    modelDifferential f p (![(circleVelocity p.1, (0 : ℂ)), (0, 1), (0, Complex.I)] k) j)

open Classical in
/-- `1` where the standard basis of `ℝ³`, read in the preferred chart at `y`, is positive for
the orientation `o`, and `-1` where it is negative. -/
def basisSign (o : Manifold.Orientation (𝓡 3) Y) (y : Y) : ℝ :=
  if o.toFun y = (Manifold.Orientation.euclidean 3).toFun 0 then 1 else -1

/-- A tubular neighbourhood of the oriented link with the components `c i` in the 3-manifold with
the orientation `o`: disjoint smooth open embeddings `tube i` of `S¹ × ℂ` whose cores are the
components, run in their direction, and which carry the orientation of `S¹ × ℂ`, counterclockwise
in both factors, to `o`.  The last condition makes the differential invertible everywhere, so the
embeddings are diffeomorphisms onto their images, and it fixes the positive direction of turning
around the link.

See more: kronheimer-mrowka-unknot-detector p.57
Convention: a tubular neighbourhood is given with a parametrisation of each component's neighbourhood by `S¹ × ℂ`; any radius and any framing of the normal bundle. -/
structure LinkTube (o : Manifold.Orientation (𝓡 3) Y) (c : Fin n → Circle → Y) where
  /-- The embedded solid tori. -/
  tube : Fin n → Circle × ℂ → Y
  contMDiff_tube : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tube i)
  isOpenEmbedding_tube : ∀ i, Topology.IsOpenEmbedding (tube i)
  disjoint_range : Pairwise fun i j => Disjoint (range (tube i)) (range (tube j))
  tube_zero : ∀ i s, tube i (s, 0) = c i s
  frameDet_pos : ∀ i p, 0 < basisSign o (tube i p) * frameDet (tube i) p

/-- A cut-off function of the radius: smooth, `1` near `0` and `0` from radius `1` on. -/
def IsCutoff (β : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ (∃ ε > 0, ∀ r, r ≤ ε → β r = 1) ∧ ∀ r, 1 ≤ r → β r = 0

/-- The 1-form that measures the counterclockwise angle on the unit circle. -/
def circleAngle (s : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (Complex.angularForm s).comp
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) s)

/-- The angular form of `S¹ × (ℂ ∖ 0)` for the orthogonal connection on the trivialised normal
bundle with connection form `a ds`: the form `η` with `∇ s₁ = i η s₁` for `s₁ = z / |z|`, that
is, `d arg z + a(s) ds`, with `ds` the angle of the circle. -/
def tubeAngularForm (a : Circle → ℝ) (p : Circle × ℂ) :
    EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] ℝ :=
  a p.1 • (circleAngle p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ) +
    (Complex.angularForm p.2).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)

/-- The *preferred reducible singular connection* `θ` of the oriented link with components `c i`
in the closed oriented 3-manifold `Y`, as a 1-form on `Y ∖ K` relative to the product connection
of `SU(2) × Y`, with values in `su(2)`: the product connection plus `β(r) (i/4) η`.

The choices are a tubular neighbourhood `T` compatible with the orientations, the cut-off `β`
and the connection forms `a i` of the normal bundles that enter `η`.  At the point `T.tube i p`
the radius is `r = |p.2|`, the form `η` is `tubeAngularForm (a i) p` carried over by the
differential of the tube, and `i` is the matrix `diag(i, -i)`; outside the tubes the form is `0`.

See more: kronheimer-mrowka-unknot-detector p.57
See more: kronheimer-mrowka-unknot-detector p.58
See more: kronheimer-mrowka-unknot-detector p.35
Convention: a connection on the product bundle is given by its 1-form relative to the product connection; the link is given by parametrised components, each oriented by the counterclockwise circle; the tubular neighbourhood is parametrised by `S¹ × ℂ` with radius one as the end of the cut-off, the meridians turn positively when the direction of the link followed by the normal plane is positive for the orientation of `Y`. -/
def preferredReducibleConnection [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {c : Fin n → Circle → Y} (T : LinkTube o c)
    (β : ℝ → ℝ) (_hβ : IsCutoff β) (a : Fin n → Circle → ℝ)
    (_ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (a i)) (y : ↥(⋃ i, range (c i))ᶜ) :
    TangentSpace (𝓡 3) (y : Y) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (∑ i, open Classical in
    if (y : Y) ∈ range (T.tube i) then
      let p := Function.invFun (T.tube i) y
      ((β ‖p.2‖ / 4) • (tubeAngularForm (a i) p).comp
        (modelDifferential (T.tube i) p).inverse).smulRight diagI
    else 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)

end InstantonFloer

end
