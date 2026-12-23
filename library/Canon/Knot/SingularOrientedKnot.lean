/-
Singular oriented knots of a manifold with orientations of small balls at their double points.
-/
import Canon.Knot.FiniteType
import Canon.Manifold.Orientation

/-!
# Singular oriented knots with oriented double points

A singular oriented knot of a 3-manifold `M` is an immersion of the oriented circle into `M`
whose only singularities are double points, together with an orientation of a small ball of `M`
around each double point, and two of them are the same when an ambient isotopy of `M` carries
the one to the other.  When `M` itself is oriented, the balls carry the orientation of `M`, and
the datum is no choice.

## Main definitions

* `Knot.SingularOrientedKnotClass I M o`: the set of singular oriented knots of `M`, where `o` is
  the orientation of `M` if it has been given one, and `none` otherwise.

## Auxiliary definitions

* `Knot.MarkedSingularLink.doublePoint`: the `j`-th double point of a singular link.
* `Knot.SingularOrientedKnot I M o`: the immersed circles with their double points and an
  orientation of the tangent space of `M` at each of them.
* `Knot.SingularOrientedKnot.numDoublePoints`, `Knot.SingularOrientedKnot.toSingularLink`,
  `Knot.SingularOrientedKnot.ballOrientation`: the three components of such an object.
* `Knot.SingularOrientedKnot.AmbientIsotopic`: an ambient isotopy of `M` carries one such knot
  to another.
* `Knot.SingularOrientedKnotClass.mk`: the class of a singular oriented knot.
-/

open scoped Manifold ContDiff

open Module

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `j`-th double point of a singular link: the point of `M` at which its two branches
`branch j true` and `branch j false` cross. -/
def MarkedSingularLink.doublePoint {n k : ℕ} (K : MarkedSingularLink I M n k) (j : Fin k) : M :=
  K (K.branch j true).1 (K.branch j true).2

variable [IsManifold I 1 M]

/-- A singular oriented knot of the manifold `M` with an orientation of a small ball around each
of its double points, before ambient isotopy: the number `k` of its double points, an immersion
of the oriented circle into `M` whose only singularities are `k` transversal double points
(`Knot.MarkedSingularLink` with one component), and for each double point an orientation of the
tangent space of `M` at it.  If `M` has been given the orientation `o'` (the parameter `o` is
`some o'`), the orientation at each double point is that of `o'`; if `M` has no orientation (`o`
is `none`), it is any of the two orientations. -/
abbrev SingularOrientedKnot (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Option (Manifold.Orientation I M)) : Type _ :=
  Σ (k : ℕ) (K : MarkedSingularLink I M 1 k),
    {ρ : ∀ j : Fin k, Orientation ℝ (TangentSpace I (K.doublePoint j)) (Fin (finrank ℝ E)) //
      ∀ o' ∈ o, ∀ j, ρ j = o'.toFun (K.doublePoint j)}

/-- The number of double points of a singular oriented knot. -/
abbrev SingularOrientedKnot.numDoublePoints {o : Option (Manifold.Orientation I M)}
    (K : SingularOrientedKnot I M o) : ℕ :=
  K.1

/-- The immersed circle of a singular oriented knot, with its double points numbered. -/
abbrev SingularOrientedKnot.toSingularLink {o : Option (Manifold.Orientation I M)}
    (K : SingularOrientedKnot I M o) : MarkedSingularLink I M 1 K.numDoublePoints :=
  K.2.1

/-- The orientation of a small ball around the `j`-th double point of a singular oriented knot,
given as an orientation of the tangent space of `M` at that point. -/
abbrev SingularOrientedKnot.ballOrientation {o : Option (Manifold.Orientation I M)}
    (K : SingularOrientedKnot I M o) (j : Fin K.numDoublePoints) :
    Orientation ℝ (TangentSpace I (K.toSingularLink.doublePoint j)) (Fin (finrank ℝ E)) :=
  K.2.2.1 j

/-- An ambient isotopy of `M` carries the singular oriented knot `K` to the singular oriented
knot `K'`: there is a smooth family `Φ u`, `u ∈ ℝ`, of diffeomorphisms of `M`, with the smooth
family `Ψ u` of their inverses and with `Φ 0` the identity, such that `Φ 1` maps the curve of `K`
onto the curve of `K'`, in the same direction: `K' (θ t) = Φ 1 (K t)` for an increasing bijection
`θ` of the line that induces a bijection of the circle (two parameters are the same point of the
circle exactly when their images are); and at every double point of `K` the differential of
`Φ 1` carries the orientation chosen for `K` there to the orientation chosen for `K'` at the
image point, a double point of `K'`. -/
def SingularOrientedKnot.AmbientIsotopic {o : Option (Manifold.Orientation I M)}
    (K K' : SingularOrientedKnot I M o) : Prop :=
  ∃ (Φ Ψ : ℝ → M → M) (θ : ℝ ≃o ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
    (∀ u x, Ψ u (Φ u x) = x) ∧
    (∀ u x, Φ u (Ψ u x) = x) ∧
    (∀ x, Φ 0 x = x) ∧
    (∀ s t, SameParam ((0 : Fin 1), θ s) (0, θ t) ↔ SameParam ((0 : Fin 1), s) (0, t)) ∧
    (∀ t, K'.toSingularLink 0 (θ t) = Φ 1 (K.toSingularLink 0 t)) ∧
    ∀ j j', Φ 1 (K.toSingularLink.doublePoint j) = K'.toSingularLink.doublePoint j' →
      ∃ A : TangentSpace I (K.toSingularLink.doublePoint j) ≃ₗ[ℝ]
          TangentSpace I (K'.toSingularLink.doublePoint j'),
        (∀ v, A v = mfderiv I I (Φ 1) (K.toSingularLink.doublePoint j) v) ∧
          Orientation.map (Fin (finrank ℝ E)) A (K.ballOrientation j) = K'.ballOrientation j'

/-- The set `K^sg` of singular oriented knots of the manifold `M`: the immersions of the oriented
circle into `M` whose only singularities are double points, each double point with a chosen
orientation of a small ball of `M` around it, up to ambient isotopy of `M`.  The parameter `o`
is `some o'` if `M` has been given the orientation `o'`, and then the orientation of each ball
is that of `o'`; it is `none` if `M` has no orientation, and then the orientations of the balls
are free choices.  It is the quotient of the type of such immersions with their orientations
(`Knot.SingularOrientedKnot`) by the relation that an ambient isotopy of `M` carries one to the
other (`Knot.SingularOrientedKnot.AmbientIsotopic`), the orientations of the balls being carried
along by the differential.  The circle is `ℝ` modulo `2π`; the double points are transversal and
finitely many; a representative numbers them and orders the two preimages of each, which does
not affect the class.

See more: przytycki-skein-modules-handbook p.45
Convention: double points are transversal (independent velocities of the two branches), the standing sense for singular knots, needed by the source's resolution `K_cr = K₊ − K₋`; `M` has any dimension (source: a 3-manifold); a ball's orientation is that of the tangent space at its centre. -/
def SingularOrientedKnotClass (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Option (Manifold.Orientation I M)) : Type _ :=
  Quot (SingularOrientedKnot.AmbientIsotopic (I := I) (M := M) (o := o))

/-- The class of a singular oriented knot of `M` in the set `K^sg` of singular oriented knots
up to ambient isotopy. -/
def SingularOrientedKnotClass.mk {o : Option (Manifold.Orientation I M)}
    (K : SingularOrientedKnot I M o) : SingularOrientedKnotClass I M o :=
  Quot.mk _ K

end Knot
