/-
The exponential shear-bend parameters of a pleated surface along the edges of its pleating locus.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Hyperbolic.PleatedSurface
import Canon.Hyperbolic.ShapeParameter
import Canon.Teichmuller.IdealTriangle

/-!
# Exponential shear-bend parameters

Let `(f, ρ)` be a pleated surface whose pleating locus is an ideal triangulation of a surface
`S`: the map `f`, from the universal cover of `S` to hyperbolic 3-space, sends every lifted face
onto an ideal triangle, and it may bend along the lifted edges.  Two lifted faces that meet along
a lifted edge go to two ideal triangles with a common side.  Their relative position is measured
by one complex number attached to the edge, a cross-ratio of the four points at infinity that are
the vertices of the two triangles: its modulus says how far the second triangle is slid along the
common side, and its argument by which angle the surface is bent there.

In the upper half-space the points at infinity are the points of `ℂ ∪ {∞}`, and the vertices of
the triangles are found as the limits of the map at the missing corners of the lifted faces
(`Hyperbolic.HasIdealVertex`).

## Main definitions

* `Hyperbolic.shearBendRatio zm zp zl zr`: the cross-ratio
  `-(zl - zp) (zr - zm) / ((zl - zm) (zr - zp))` of four points of `ℂ ∪ {∞}`.
* `Hyperbolic.IsShearBendParameter T p x₀' ρ f e x`: along the edge `e` of the triangulation
  `T`, the pair `(f, ρ)` is a pleated surface with exponential shear-bend parameter `x`.
-/

universe u

noncomputable section

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- The cross-ratio `-(zl - zp) (zr - zm) / ((zl - zm) (zr - zp))` of four points of
`ℂ ∪ {∞}`, written with the brackets `Hyperbolic.idealBracket`: the bracket of two points of the
plane is their difference, and the brackets with `∞` are `1` and `-1`, so that a factor with
`∞` is left out, up to sign.  For `zm = 0`, `zp = ∞` and `zl = -1` the value is `zr`.  When
`zl = zm` or `zr = zp` the value is `0`, division by zero giving `0`. -/
def shearBendRatio (zm zp zl zr : OnePoint ℂ) : ℂ :=
  -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp)

/-- The complex number `x` is the *exponential shear-bend parameter*, along the edge `e` of the
ideal triangulation `T` of `S`, of the pleated surface `(f, ρ)` with pleating locus `T` on the
universal cover `p : X → S` (`Hyperbolic.IsPleatedSurface`).

The edge `e` is not a boundary edge: it is the side `k` of a face `φ` and also a second side,
the side `k'` of a face `φ'`.  Let `J` and `J'` be lifts of these two faces to `X`
(`Teichmuller.IsFaceLift`) that meet along a lift of the edge, which means that they agree at
the points of the two sides that are glued in `S`.  The lifted edge is directed as the side `k`
of `J`, from the corner `k` to the corner `k + 1` of the triangle; the lifted face `J` is then
on its left and `J'` on its right.  At the missing corners the map `f ∘ J` tends to points at
infinity (`Hyperbolic.HasIdealVertex`): to `zm` at the corner `k` and to `zp` at the corner
`k + 1`, the backward and the forward end point of the image of the lifted edge, and to `zl` at
the third corner `k + 2`.  The map `f ∘ J'` tends to `zr` at its corner `k' + 2`, the one that
is not on the edge.  The points `zl` and `zr` are different from `zp` and `zm`, and

`x = -(zl - zp) (zr - zm) / ((zl - zm) (zr - zp))`,

the cross-ratio `Hyperbolic.shearBendRatio zm zp zl zr`.  This is required of every pair of
lifts that meet along a lift of `e`, so for both directions of the edge and for all its lifts.

See more: bonahon-liu-quantum-teichmuller-representations p.29
See more: bonahon-wong-representations-II p.10; bonahon-liu-quantum-teichmuller-representations p.29 ; bonahon-wong-representations-II p.10
Convention: a relation, with no value along a boundary edge or unless `(f, ρ)` is a pleated surface; `S` is oriented by `T`, the corners `0, 1, 2` of each face counterclockwise, so a face is on the left of its side `k` directed from corner `k` to `k + 1`. -/
def IsShearBendParameter (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) (e : E) (x : ℂ) : Prop :=
  IsPleatedSurface T p x₀' ρ f ∧ ¬ T.IsBoundaryEdge e ∧
    ∀ (φ φ' : F) (k k' : Fin 3), (φ, k) ≠ (φ', k') → T.side φ k = e → T.side φ' k' = e →
      ∀ J J' : Surface.idealTriangle → X, Teichmuller.IsFaceLift T p φ J →
        Teichmuller.IsFaceLift T p φ' J' →
        (∀ y y' : Surface.idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
          (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap φ y = T.faceMap φ' y' → J y = J' y') →
        ∃ zm zp zl zr : OnePoint ℂ,
          HasIdealVertex (fun y => f (J y)) k zm ∧
          HasIdealVertex (fun y => f (J y)) (k + 1) zp ∧
          HasIdealVertex (fun y => f (J y)) (k + 2) zl ∧
          HasIdealVertex (fun y => f (J' y)) (k' + 2) zr ∧
          zl ≠ zp ∧ zl ≠ zm ∧ zr ≠ zp ∧ zr ≠ zm ∧ x = shearBendRatio zm zp zl zr

end Hyperbolic
