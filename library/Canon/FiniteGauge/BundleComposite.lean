/-
The composite of two based bundles which are glued along circles.
-/
import Canon.FiniteGauge.BasedBundle
import Canon.FiniteGauge.BundleMap
import Canon.FiniteGauge.CircleCut
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The composite of two based bundles

Let `Y` be a compact oriented surface with parametrised boundary: every boundary circle carries
a diffeomorphism from the unit circle, of sign `+` when it runs along the boundary orientation
(outward normal first) and of sign `-` otherwise.  Let `Y` be cut along circles into two such
surfaces `Y₁` and `Y₂`, the copies of the circles having the sign `+` in `Y₁` and the sign `-` in
`Y₂`.  A based bundle `Q₁` over `Y₁` and a based bundle `Q₂` over `Y₂` whose restrictions to the
two copies of every circle are isomorphic, by an isomorphism which takes chosen point to chosen
point, are glued along these copies to a based bundle over `Y`, written `Q₁ ∘ Q₂`.

## Main definitions

* `FiniteGauge.IsParametrisedBoundary o φ ε`: the maps `φ i` parametrise the boundary circles of
  an oriented surface, with the signs `ε i` given by the orientation.
* `FiniteGauge.IsOrientedSurfaceCut`: a cut of an oriented surface with parametrised boundary
  into two oriented surfaces with parametrised boundary.
* `FiniteGauge.BasedBundle.IsComposite`: the based bundle `Q` over `Y` is the composite
  `Q₁ ∘ Q₂` of the based bundles `Q₁` and `Q₂` over the two pieces of a cut of `Y`.
-/

open scoped Manifold ContDiff
open Module

universe u v w

namespace FiniteGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

/-- The maps `φ i` are the parametrisations of the boundary circles of the oriented surface
`(Y, o)`, and `ε i` is the sign of `φ i`.  They are smooth maps of the circle with injective
differentials, which together embed the circles onto the whole boundary of `Y`; and for a vector
`c 0` which points out of `Y` at a point of the circle `φ i`, followed by the velocity `c 1` of
`t ↦ φ i (exp (i t))` there, the basis `c` is positive for `o` exactly when `ε i = 1`.  So the
sign is `+` exactly when the parametrisation preserves the boundary orientation, outward normal
first. -/
def IsParametrisedBoundary {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y] {ι : Type w} (o : Manifold.Orientation J Y) (φ : ι → C(Circle, Y))
    (ε : ι → ℤˣ) : Prop :=
  (∀ i, ContMDiff (𝓡 1) J ∞ (φ i)) ∧ (∀ i z, Function.Injective (mfderiv (𝓡 1) J (φ i) z)) ∧
    (Function.Injective fun q : ι × Circle => φ q.1 q.2) ∧
    (⋃ i, Set.range (φ i)) = J.boundary Y ∧
    ∀ (i : ι) (t : ℝ) (c : Basis (Fin 2) ℝ (TangentSpace J (φ i (Circle.exp t)))),
      Manifold.IsOutwardPointing J (φ i (Circle.exp t)) (c 0) →
        c 1 = mfderiv 𝓘(ℝ, ℝ) J (fun s => φ i (Circle.exp s)) t (1 : ℝ) →
          ((c.reindex (finCongr (Fact.out : finrank ℝ E = 2).symm)).orientation =
              o.toFun (φ i (Circle.exp t)) ↔ ε i = 1)

variable {Y₁ Y₂ Y : Type u}
  [TopologicalSpace Y₁] [ChartedSpace H Y₁] [IsManifold J ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace H Y₂] [IsManifold J ∞ Y₂]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {ι₁ ι₂ ι S : Type w}

/-- A cut of the compact oriented surface `(Y, o)` with parametrised boundary into the compact
oriented surfaces `(Y₁, o₁)` and `(Y₂, o₂)` with parametrised boundary: the inclusions of the
pieces are smooth and preserve the orientations, the three boundaries are parametrised with the
signs of their orientations, and the pieces are glued along the circles of the cut, whose copies
have the sign `+` in `Y₁` and the sign `-` in `Y₂` (`FiniteGauge.IsCircleCut`). -/
def IsOrientedSurfaceCut [CompactSpace Y₁] [T2Space Y₁] [CompactSpace Y₂] [T2Space Y₂]
    [CompactSpace Y] [T2Space Y] (o₁ : Manifold.Orientation J Y₁) (o₂ : Manifold.Orientation J Y₂)
    (o : Manifold.Orientation J Y) (φ₁ : ι₁ → C(Circle, Y₁)) (ε₁ : ι₁ → ℤˣ)
    (φ₂ : ι₂ → C(Circle, Y₂)) (ε₂ : ι₂ → ℤˣ) (φ : ι → C(Circle, Y)) (ε : ι → ℤˣ)
    (inl : C^∞⟮J, Y₁; J, Y⟯) (inr : C^∞⟮J, Y₂; J, Y⟯) (left : S → ι₁) (right : S → ι₂)
    (index : ι → ι₁ ⊕ ι₂) : Prop :=
  IsParametrisedBoundary o₁ φ₁ ε₁ ∧ IsParametrisedBoundary o₂ φ₂ ε₂ ∧
    IsParametrisedBoundary o φ ε ∧ o₁.Preserves o inl ∧ o₂.Preserves o inr ∧
    IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε ⟨inl, inl.contMDiff.continuous⟩ ⟨inr, inr.contMDiff.continuous⟩
      left right index

namespace BasedBundle

variable {Γ : Type v} [Group Γ]

/-- The **composite `Q₁ ∘ Q₂` of two based bundles** glued along circles.  Let the compact
oriented surface `(Y, o)`, with the parametrised boundary circles `φ j` of signs `ε j`, be cut
along circles into the compact oriented surfaces `(Y₁, o₁)` and `(Y₂, o₂)`, with the parametrised
boundary circles `φ₁ i` and `φ₂ i` of signs `ε₁ i` and `ε₂ i`
(`FiniteGauge.IsOrientedSurfaceCut`): a sign is `+` exactly when the parametrisation preserves
the boundary orientation, and the copies of the circles of the cut have the sign `+` in `Y₁` and
the sign `-` in `Y₂`.  The base points are the images of the point `1` of the circle, and `Q₁`,
`Q₂` and `Q` are based `Γ`-bundles over `Y₁`, `Y₂` and `Y`: bundles with a chosen point over
each base point.  The based bundle `Q` is the composite `Q₁ ∘ Q₂`, the bundle glued from `Q₁`
and `Q₂`, when there are maps of bundles from `Q₁` and from `Q₂` to `Q` which cover the
inclusions of the pieces, take the chosen point of `Q₁` and the chosen point of `Q₂` over the
base points of the two copies of each circle of the cut to one point of `Q`, and take the
chosen points of `Q₁` and `Q₂` over the other base points to the chosen points of `Q`.  So `Q`
restricts to `Q₁` and to `Q₂` over the pieces, and the restrictions of `Q₁` and `Q₂` to the two
copies of each circle are identified by the isomorphism which takes chosen point to chosen
point.  A composite exists only if these restrictions are isomorphic in this way.

See more: freed-quinn-finite-gauge-group p.16
Convention: "`Q` is `Q₁ ∘ Q₂`" is a relation, the composite being defined up to isomorphism; surfaces are compact smooth oriented manifolds of dimension 2, their sign `+` means running along the boundary, outward normal first; `Γ` is any discrete group, bundles are topological. -/
def IsComposite [CompactSpace Y₁] [T2Space Y₁] [CompactSpace Y₂] [T2Space Y₂] [CompactSpace Y]
    [T2Space Y] (o₁ : Manifold.Orientation J Y₁) (o₂ : Manifold.Orientation J Y₂)
    (o : Manifold.Orientation J Y) (φ₁ : ι₁ → C(Circle, Y₁)) (ε₁ : ι₁ → ℤˣ)
    (φ₂ : ι₂ → C(Circle, Y₂)) (ε₂ : ι₂ → ℤˣ) (φ : ι → C(Circle, Y)) (ε : ι → ℤˣ)
    (inl : C^∞⟮J, Y₁; J, Y⟯) (inr : C^∞⟮J, Y₂; J, Y⟯) (left : S → ι₁) (right : S → ι₂)
    (index : ι → ι₁ ⊕ ι₂)
    (Q₁ : BasedBundle Γ fun i => φ₁ i 1) (Q₂ : BasedBundle Γ fun i => φ₂ i 1)
    (Q : BasedBundle Γ fun j => φ j 1) : Prop :=
  IsOrientedSurfaceCut o₁ o₂ o φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index ∧
    ∃ (Φ₁ : PrincipalBundleB.ContinuousBundleMap Q₁.bundle Q.bundle)
      (Φ₂ : PrincipalBundleB.ContinuousBundleMap Q₂.bundle Q.bundle),
      (∀ e, Q.bundle.proj (Φ₁.toFun e) = inl (Q₁.bundle.proj e)) ∧
      (∀ e, Q.bundle.proj (Φ₂.toFun e) = inr (Q₂.bundle.proj e)) ∧
      (∀ s, Φ₁.toFun (Q₁.point (left s)) = Φ₂.toFun (Q₂.point (right s))) ∧
      ∀ j, Q.point j =
        Sum.elim (fun i => Φ₁.toFun (Q₁.point i)) (fun i => Φ₂.toFun (Q₂.point i)) (index j)

end BasedBundle

end FiniteGauge
