import Canon.AlgebraicTopology.RelativePath
import Canon.FundamentalGroup.FreeLoop
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.SurgeryMap
import Mathlib.Analysis.Complex.Basic

/-!
# Surgery maps of framed links and values of classes on loops

The identification of the result of surgery on a framed link of the 3-sphere with a manifold,
named by a map, and the values of degree-one classes with coefficients in `ℂ/2ℤ` on loops.

## Main definitions

* `Export.IsSurgeryAlong`: a map exhibits an oriented manifold as surgery on a framed link.
* `Export.loopValue`: the value of a class of `H¹(X; G)` on a closed curve.
* `Export.IsNotIntegral`: a class of `H¹(X; ℂ/2ℤ)` is not integral.
-/

universe v u

open AlgebraicTopology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The map `g` of the 3-sphere exhibits the oriented manifold `(M, o)` as the result of surgery
on the framed link `L`, through the tube `Tb`: the parallels of the tube have the framings as
their linking numbers with the components, and `g`, restricted to the complement of `L`, is the
embedding of the exterior that exhibits `(M, o)` as surgery along the tube with the parallels as
new meridians, coefficients `0 / 1`.  The values of `g` on the link play no role.

See more: lyubashenko-invariants-mcg p.52
See more: bcgp-non-semisimple-tqft p.8
Convention: the 3-sphere is oriented as the boundary of the ball; surgery is given by open gluing of the link complement and solid tori, with the map named so that what lies off the link can be carried to `M`. -/
def IsSurgeryAlong
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Tb : Knot.Tube L.toLink) (o : Manifold.Orientation I M)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  (∀ i, (Tb.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o g

/-- The value `w(μ)` of a class `w` of `H¹(X; G)` on a closed curve `μ` of `X`: the value of a
cocycle of the class on the singular simplex that runs once around the curve in its direction,
which does not depend on the cocycle.

See more: bcgp-non-semisimple-tqft p.8
Convention: a closed curve is a continuous map of the unit circle, run counterclockwise from `1`, and cohomology is singular, as in `CGP.IsCompatible`. -/
def loopValue {X : Type u} [TopologicalSpace X] {G : Type v} [AddCommGroup G]
    (w : singularCohomologyB ℤ X G 1) (μ : C(Circle, X)) : G :=
  singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w

/-- The class `w` of `H¹(X; ℂ/2ℤ)` is not integral: it takes a value outside the image `ℤ/2ℤ` of
`ℤ` on some loop of `X`, so that it does not come from `H¹(X; ℤ/2ℤ)`.

See more: bcgp-non-semisimple-tqft p.9
Convention: integrality is tested on all loops at all base points, by the value of a cocycle on the loop. -/
def IsNotIntegral {X : Type u} [TopologicalSpace X]
    (w : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) : Prop :=
  ∃ (y : X) (γ : Path y y), ∀ k : ℤ,
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
      ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

end Export

end
