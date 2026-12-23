import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Seifert fibrations of open subsets of the three-sphere

Vocabulary for the classification of links with Seifert fibred complements: points of the sphere on
one fibre, collars made of fibred tori, and tubes in which the fibres over a set of radii are the
orbits of a linear circle action.  Regular fibres are those over
`Manifold3.SeifertFibration.regularPart`.

## Main definitions

* `Manifold3.SeifertFibration.SameFibre`: two points of the sphere lie on one fibre.
* `Manifold3.SeifertFibration.IsFibredCollar`: a bicollared torus made of fibres.
* `Manifold3.SeifertFibration.HasLinearShell`: a tube with linear fibres over a set of radii.
-/

open Set Topology

namespace Manifold3

namespace SeifertFibration

variable {U : Set Canon.SphereThree}

/-- Two points of the sphere lie in the fibred subset and on one fibre of it. -/
def SameFibre (S : SeifertFibration ↥U) (x y : Canon.SphereThree) : Prop :=
  ∃ (hx : x ∈ U) (hy : y ∈ U), S.fibres ⟨x, hx⟩ ⟨y, hy⟩

/-- A bicollared torus `e` of the sphere consists of fibres: the fibre through `e ((u, v), t)` is
the circle of the points `e ((u, v'), t)`. -/
structure IsFibredCollar (S : SeifertFibration ↥U) (e : Canon.Torus × ℝ → Canon.SphereThree) :
    Prop where
  /-- The collar is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The fibre through a point of the collar is a circle of the second coordinate. -/
  sameFibre_iff : ∀ p y, S.SameFibre (e p) y ↔ ∃ v : Circle, y = e ((p.1.1, v), p.2)

/-- In the tube `g` the fibres through the points of the radii in `A` are the orbits of
`θ • (w, z) = (θ ^ a * w, θ ^ b * z)`. -/
def HasLinearShell (S : SeifertFibration ↥U) (g : Circle × ℂ → Canon.SphereThree) (a b : ℤ)
    (A : Set ℝ) : Prop :=
  ∀ w z, ‖z‖ ∈ A → ∀ y, S.SameFibre (g (w, z)) y ↔
    ∃ θ : Circle, y = g (θ ^ a * w, ((θ ^ b : Circle) : ℂ) * z)

/-- Lying on a common fibre is symmetric. -/
theorem SameFibre.symm {S : SeifertFibration ↥U} {x y : Canon.SphereThree} (h : S.SameFibre x y) :
    S.SameFibre y x :=
  let ⟨hx, hy, h⟩ := h
  ⟨hy, hx, S.fibres.symm h⟩

/-- Lying on a common fibre is transitive. -/
theorem SameFibre.trans {S : SeifertFibration ↥U} {x y z : Canon.SphereThree}
    (h : S.SameFibre x y) (h' : S.SameFibre y z) : S.SameFibre x z :=
  let ⟨hx, _, h⟩ := h
  let ⟨_, hz, h'⟩ := h'
  ⟨hx, hz, S.fibres.trans h h'⟩

/-- A point of the fibred set lies on its own fibre. -/
theorem sameFibre_self (S : SeifertFibration ↥U) {x : Canon.SphereThree} (hx : x ∈ U) :
    S.SameFibre x x :=
  ⟨hx, hx, S.fibres.refl _⟩

end SeifertFibration

/-- An open subset of the sphere, as a subspace, has empty boundary. -/
theorem boundary_eq_empty_of_isOpen_sphere {U : Set Canon.SphereThree} (hU : IsOpen U) :
    TopManifold.boundary 3 ↥U = ∅ := by
  rw [TopManifold.boundary_subtype_of_isOpen hU,
    TopManifold.boundary_eq_empty_of_chartedSpace (X := Canon.SphereThree)]
  simp

end Manifold3
