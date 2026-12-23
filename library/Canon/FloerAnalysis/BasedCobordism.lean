/-
Cobordisms of based three-manifolds with an arc between the base points, and the two-handle
cobordisms of a framed knot.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Manifold.SurgeryTrace
import Canon.Manifold3.OrientedSurgery
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Based cobordisms

Hat Heegaard Floer homology is functorial for connected cobordisms of based three-manifolds that
carry an arc from one base point to the other.  Such a cobordism counts up to a diffeomorphism
that is the identity on the two ends, and its arc up to homotopy with fixed ends.

A framed knot with the base point off it gives a two-handle cobordism to the result of the
surgery, with the arc that runs vertically in the cylinder.  Doing this three times, each time
along the core of the solid torus that was glued in, gives the three cobordisms of the surgery
exact triangle.

## Main definitions

* `FloerAnalysis.BasedCobordism X X'`: a connected cobordism with an arc.
* `FloerAnalysis.BasedCobordism.IsEquiv`: diffeomorphism relative to the boundary that respects
  the homotopy class of the arc.
* `FloerAnalysis.BasedCobordism.IsComposite`: gluing, with the arcs joined.
* `FloerAnalysis.BasedCobordism.product X`: the product cobordism.
* `FloerAnalysis.BasedCobordism.IsTwoHandle W T c`: the two-handle cobordism along a framed knot.
* `FloerAnalysis.IsSurgeryTriangle T W₀ W₁ W₂`: the three cobordisms of the surgery triangle.

## See more

* P. Ozsváth, Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*, Sections
  1, 3 and 4.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FloerAnalysis

/-- The closed oriented three-manifold that underlies a based one. -/
abbrev BasedThreeManifold.toClosedOrientedManifold (X : BasedThreeManifold) :
    BordismB.ClosedOrientedManifold 3 where
  carrier := X.carrier
  orientation := X.orientation

/-- A *cobordism of based three-manifolds* from `(Y, w)` to `(Y', w')`, with a path: the pair
`(W, γ)` of a connected compact oriented smooth four-manifold `W`, whose boundary is `Y` with the
opposite orientation together with `Y'`, and of a path `γ` in `W` from `w` to `w'`.  Both
three-manifolds are connected.

The source calls `W` alone the cobordism.  It then says that the maps of `W` depend on the choice
of `γ` as well, and leaves `γ` out of the notation.  Here `γ`, called the arc, is a part of the
object, so that the maps are functions of it.

See more: hendricks-manolescu-involutive-heegaard-floer p.24
Convention: the object is the pair `(W, γ)`, where the source calls `W` alone the cobordism and `γ` a choice on which its maps depend; the cobordism `W` is a `BordismB`, which carries collars of its two ends; the arc is any continuous path and may touch the boundary. -/
structure BasedCobordism (X X' : BasedThreeManifold) where
  /-- The four-manifold with its two ends. -/
  bordism : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold
  [connectedSpace : ConnectedSpace bordism.carrier]
  /-- The arc from the base point of the incoming end to that of the outgoing end. -/
  arc : Path (bordism.inEnd X.basepoint) (bordism.outEnd X'.basepoint)

namespace BasedCobordism

variable {X X' X'' : BasedThreeManifold}

instance (W : BasedCobordism X X') : ConnectedSpace W.bordism.carrier := W.connectedSpace

/-- Two cobordisms of based three-manifolds have the same *diffeomorphism type relative to the
boundary and the same class of arc*: an orientation-preserving diffeomorphism restricts to the
identity on each of the two ends and carries the one arc to an arc homotopic, with ends fixed,
to the other.

See more: juhasz-tqft-via-surgery p.9
See more: hendricks-manolescu-involutive-heegaard-floer p.24
Convention: the cobordisms carry the path on which the hat theory depends, hence the clause on arcs, which on simply connected four-manifolds is void; only the identifications of the ends are respected, not their collars; a homotopy of arcs fixes both end points. -/
def IsEquiv (W W' : BasedCobordism X X') : Prop :=
  ∃ ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.bordism.carrier,
    W.bordism.orientation.Preserves W'.bordism.orientation ψ ∧
      (∀ x, ψ (W.bordism.inEnd x) = W'.bordism.inEnd x) ∧
      (∀ y, ψ (W.bordism.outEnd y) = W'.bordism.outEnd y) ∧
      ((⟨ψ, ψ.continuous⟩ : C(W.bordism.carrier, W'.bordism.carrier)).comp
        W.arc.toContinuousMap).HomotopicRel W'.arc.toContinuousMap {0, 1}

/-- The cobordism `W` is a *composite* of `W₁` and `W₂`: its four-manifold is the two glued along
their common end, and its arc is homotopic, with ends fixed, to the arc of `W₁` followed by that
of `W₂`.

See more: juhasz-tqft-via-surgery p.9
See more: hendricks-manolescu-involutive-heegaard-floer p.24
Convention: the cobordisms carry the path on which the hat theory depends, and the two paths meet in the base point of the common end; gluing is `BordismB.IsGluing`, smooth by the collars, so that composites are unique up to `IsEquiv`. -/
def IsComposite (W₁ : BasedCobordism X X') (W₂ : BasedCobordism X' X'')
    (W : BasedCobordism X X'') : Prop :=
  ∃ (j₁ : W₁.bordism.carrier → W.bordism.carrier) (j₂ : W₂.bordism.carrier → W.bordism.carrier)
    (a : Path (W.bordism.inEnd X.basepoint) (j₁ (W₁.bordism.outEnd X'.basepoint)))
    (b : Path (j₁ (W₁.bordism.outEnd X'.basepoint)) (W.bordism.outEnd X''.basepoint)),
    BordismB.IsGluing W₁.bordism W₂.bordism W.bordism j₁ j₂ ∧
      (∀ t, a t = j₁ (W₁.arc t)) ∧ (∀ t, b t = j₂ (W₂.arc t)) ∧
      (a.trans b).Homotopic W.arc

/-- The *product cobordism* `[0, 1] × Y` from `(Y, w)` to itself, with the arc `[0, 1] × {w}`.

See more: juhasz-tqft-via-surgery p.9
Convention: the interval is the first factor, as in `BordismB.cylinder`, oriented so that the bottom is incoming; both ends are identified with `Y` by the identity. -/
def product (X : BasedThreeManifold) : BasedCobordism X X where
  bordism := BordismB.cylinder X.toClosedOrientedManifold
  connectedSpace :=
    haveI : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    haveI : ConnectedSpace (BordismB.cylinder X.toClosedOrientedManifold).carrier :=
      inferInstanceAs (ConnectedSpace (Icc (0 : ℝ) 1 × X.carrier))
    inferInstance
  arc :=
    { toFun := fun t => ((t, X.basepoint) : Icc (0 : ℝ) 1 × X.carrier)
      continuous_toFun :=
        show Continuous fun t : Icc (0 : ℝ) 1 => (t, X.basepoint) from
          continuous_id.prodMk continuous_const
      source' :=
        (BordismB.inEnd_cylinder_apply X.toClosedOrientedManifold X.basepoint).symm
      target' :=
        (BordismB.outEnd_cylinder_apply X.toClosedOrientedManifold X.basepoint).symm }

/-- The cobordism `W` is the *two-handle cobordism* of the knot in `Y` framed by the parallel of
its tube `T`, the map `c` placing the cylinder `Y × [0, 1]` in it: `W` is the cylinder with a
two-handle attached to the top along `T`, away from the base point, and the arc of `W` is
homotopic, with ends fixed, to the vertical segment over the base point.

So the incoming end is `Y`, the outgoing end is the result of surgery along the framing, and a
point of the exterior lying at the top of the cylinder is a point of both.

See more: hendricks-manolescu-involutive-heegaard-floer p.25 ; kmos-monopoles-lens-space-surgeries p.5
Convention: as in choice (ii) of the source, the handle is attached away from the base point, which must be a point of both ends: it is off the closed tube, a smaller tube giving the same framing; a knot through the base point has no such cobordism, for the surgery removes the base point and the arc would not end in the outgoing one; the map is `(u, v) ↦ T (t, conj v)`, `u = exp (i t)`: orientation-reversing, as framed spheres are, with the parallel of `T` as framing. -/
def IsTwoHandle {K : Knot.Link (𝓡 3) X.carrier 1} (W : BasedCobordism X X') (T : Knot.Tube K)
    (c : X.carrier × unitInterval → W.bordism.carrier) : Prop :=
  T.PreservesOrientation X.orientation ∧ X.basepoint ∉ T.closedTube ∧
    ∃ (S : Manifold.FramedSphere.Embedding X.orientation 1 2)
      (h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.bordism.carrier)
      (γ : C(unitInterval, W.bordism.carrier)),
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
      S.IsTraceWith X'.orientation W.bordism.orientation
        (Sum.elim W.bordism.inEnd W.bordism.outEnd) c h ∧
      (∀ t, γ t = c (X.basepoint, t)) ∧ γ.HomotopicRel W.arc.toContinuousMap {0, 1}

/-- The tube `T'` in the surgered manifold is that of the *dual knot* of `T` with the framing that
continues the surgery triangle: outside the solid tori, at the radius `r = exp (exp u) > 1`, the
point `T' (t, r exp (iθ))` is the point `T (θ - t, r exp (-it))` carried up by the cylinder `c`.
So the meridian of `T'` is the parallel `λ` of `T` and its parallel is `-(λ + μ)`. -/
def IsDualTube {K : Knot.Link (𝓡 3) X.carrier 1} {K' : Knot.Link (𝓡 3) X'.carrier 1}
    (W : BasedCobordism X X') (T : Knot.Tube K)
    (c : X.carrier × unitInterval → W.bordism.carrier) (T' : Knot.Tube K') : Prop :=
  ∀ t u θ : ℝ,
    W.bordism.outEnd (T' 0 (t, Complex.exp (Complex.exp u + (θ : ℂ) * Complex.I))) =
      c (T 0 (θ - t, Complex.exp (Complex.exp u + ((-t : ℝ) : ℂ) * Complex.I)), 1)

end BasedCobordism

open BasedCobordism

/-- The cobordisms `W₀ : Y → Y₀`, `W₁ : Y₀ → Y₁` and `W₂ : Y₁ → Y` are those of the *surgery
triangle* of the framed knot given by the tube `T` in `Y`, with meridian `μ` and framing `λ`:

* `W₀` is the two-handle cobordism of the framing `λ`, so that `Y₀` is `Y_λ`;
* `W₁` is the two-handle cobordism along the dual knot in `Y₀` framed by `-(λ + μ)`, so that `Y₁`
  is `Y_(λ + μ)`;
* `W₂` is the two-handle cobordism along the dual knot in `Y₁` framed by `μ`, and the
  identification of its outgoing end with `Y` is the identity on the exterior of the knot.

So the three manifolds are fillings of this exterior along `μ`, `λ` and `-(λ + μ)`, any two
successive ones of which meet in `-1` on its boundary.

See more: kmos-monopoles-lens-space-surgeries p.5
See more: ozsvath-szabo-branched-double-covers p.6
Convention: the three manifolds share the exterior and the base point in it; the last clause pins the return to `Y` by the identity there. -/
def IsSurgeryTriangle {X X₀ X₁ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    (T : Knot.Tube K) (W₀ : BasedCobordism X X₀) (W₁ : BasedCobordism X₀ X₁)
    (W₂ : BasedCobordism X₁ X) : Prop :=
  ∃ (K₀ : Knot.Link (𝓡 3) X₀.carrier 1) (T₀ : Knot.Tube K₀)
    (K₁ : Knot.Link (𝓡 3) X₁.carrier 1) (T₁ : Knot.Tube K₁)
    (c₀ : X.carrier × unitInterval → W₀.bordism.carrier)
    (c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier)
    (c₂ : X₁.carrier × unitInterval → W₂.bordism.carrier),
    W₀.IsTwoHandle T c₀ ∧ W₀.IsDualTube T c₀ T₀ ∧
      W₁.IsTwoHandle T₀ c₁ ∧ W₁.IsDualTube T₀ c₁ T₁ ∧
      W₂.IsTwoHandle T₁ c₂ ∧
      ∀ x ∉ T.closedTube, ∀ (x₀ : X₀.carrier) (x₁ : X₁.carrier),
        W₀.bordism.outEnd x₀ = c₀ (x, 1) → W₁.bordism.outEnd x₁ = c₁ (x₀, 1) →
          W₂.bordism.outEnd x = c₂ (x₁, 1)

end FloerAnalysis
