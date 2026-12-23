/-
The fixed point set of a periodic diffeomorphism of the 3-sphere and the Smith conjecture:
statements.
-/
import Canon.Knot.Basic
import Canon.Knot.SmoothAmbient
import Canon.Knot.SphereUnknot
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.WeakReducibility
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Periodic diffeomorphisms of the 3-sphere

The 3-sphere is the unit sphere of `ℝ⁴`, which is also the unit sphere of `ℂ²` for the
coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃`; the great circle `w = 0` is `Knot.sphereUnknot`.
A diffeomorphism is periodic when some positive iterate of it is the identity.

* `SmithConjecture.fixedPoints_isKnot`: a non-empty fixed point set of an orientation-preserving
  periodic diffeomorphism other than the identity is a smooth knot.
* `SmithConjecture.fixedPoints_isUnknotted`: that knot is carried onto the great circle `w = 0`
  by a diffeomorphism of the sphere, and it bounds a smoothly embedded disc.
* `SmithConjecture.isUnknotted_of_forall_fixed`: a knot fixed pointwise by such a diffeomorphism
  is trivial.
-/

open Metric
open scoped Manifold ContDiff

namespace SmithConjecture

/-- **The fixed point set of a periodic rotation-type map of the 3-sphere is one circle** (Smith
theory).  Let `h` be an orientation-preserving diffeomorphism of the 3-sphere, other than the
identity, with `h^n = id` for an integer `n ≥ 1`, and suppose that it has a fixed point.  Then
the set of its fixed points is compact and connected and is the image of a smooth embedding of
the circle into the sphere, that is, of a smooth knot.

Catalogue: qt-thm-w-fixed-set-of-a-finite-order-rotation-type-map-of
First proved or stated (we believe): Smith (1939), Transformations of finite period II. -/
theorem fixedPoints_isKnot
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (Function.fixedPoints h).Nonempty) :
    IsCompact (Function.fixedPoints h) ∧ IsConnected (Function.fixedPoints h) ∧
      ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = Function.fixedPoints h :=
  sorry

/-- **The Smith conjecture: the fixed circle of a periodic map of the 3-sphere is unknotted.**
Let `h` be an orientation-preserving diffeomorphism of the unit sphere of `ℂ² = ℝ⁴`, other than
the identity, with `h^n = id` for an integer `n ≥ 1`, and suppose that it has a fixed point.
Then the set of its fixed points is the image of a smooth knot, and this knot is unknotted: some
diffeomorphism `g` of the sphere carries it onto the great circle `{(z, 0) : |z| = 1}`; and,
what is equivalent, it is the boundary circle of a smoothly embedded closed disc.

Catalogue: qt-thm-w-smith-conjecture-the-fixed-circle-of-a-periodic
First proved or stated (we believe): Thurston, Meeks, Yau, Bass, Shalen, Gordon, Litherland (1979), The Smith Conjecture (unknottedness; published 1984, eds. Morgan and Bass); Smith (1939), Transformations of finite period II (fixed set is a knot). -/
theorem fixedPoints_isUnknotted
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (n : ℕ) (hn : 1 ≤ n) (hper : (⇑h)^[n] = id) (hne : ⇑h ≠ id)
    (hfix : (Function.fixedPoints h).Nonempty) :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = Function.fixedPoints h) ∧
      (∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        g '' Function.fixedPoints h = Knot.sphereUnknot) ∧
      ∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsSmoothDisc D (Function.fixedPoints h) :=
  sorry

/-- **The Smith conjecture: periodic maps of the 3-sphere fix only unknots.**  Let `K` be a
smooth knot in the 3-sphere and let `h` be an orientation-preserving diffeomorphism of the
sphere, other than the identity, with `h^n = id` for an integer `n ≥ 2`, that fixes every point
of `K`.  Then `K` is trivial: it is the boundary circle of a smoothly embedded closed disc, and,
what is equivalent, a smooth ambient isotopy moves it onto a great circle, namely the great
circle `Knot.sphereUnknot`.  Any two great circles differ by a rotation, so nothing depends on
the one chosen.

Catalogue: qt-thm-w-smith-conjecture-periodic-maps-of-s-3-fix-only-u
First proved or stated (we believe): Thurston, Meeks, Yau, Bass, Shalen, Gordon, Litherland (1979), published in Morgan–Bass (eds.) (1984), The Smith Conjecture. -/
theorem isUnknotted_of_forall_fixed
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hne : ⇑h ≠ id) (n : ℕ) (hn : 2 ≤ n) (hper : (⇑h)^[n] = id)
    (hK : ∀ x ∈ K.carrier, h x = x) :
    (∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Manifold3.IsSmoothDisc D K.carrier) ∧
      ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Knot.SmoothAmbientIsotopic (𝓡 3) (K 0) γ ∧ Set.range γ = Knot.sphereUnknot :=
  sorry

end SmithConjecture
