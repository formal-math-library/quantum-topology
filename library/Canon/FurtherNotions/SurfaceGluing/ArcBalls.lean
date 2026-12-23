import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Canon.FurtherNotions.SurfaceGluing.Copairing

/-!
# Balls with one arc directed outwards

When a surface is cut twice along a circle, a sphere with two marked points comes off.  It is filled
by a ball in which two bands run from one coupon to these points.

## Main definitions

* `FurtherNotions.SurfaceGluing.IsOutwardArcBalls k θ sphere e B`: `B` is such a ball for each of the
  spheres of a surface.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Real

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing

/-- A coupon in the plane `y = 0` that is bent around the origin, with an opening on the side of
negative `x`.  Its bottom base lies on the circle of radius `3/16` and its top base on that of
radius `1/4`; both run from below the opening, through positive `x`, to above it. -/
def bentCoupon (q : unitSquare) : ℝ × ℝ × ℝ :=
  let r := (3 + (q : ℝ × ℝ).2) / 16
  let α := 3 * π / 2 * ((q : ℝ × ℝ).1 - 1 / 2)
  (r * Real.cos α, 0, r * Real.sin α)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The filling `B` of a surface `H` that consists of the round spheres `sphere i` is one unit ball
for each of them, with one arc in it.  Such balls fill all round spheres with marked points at the
poles, and the other fillings of this kind are those that are diffeomorphic to them
(`FurtherNotions.SurfaceGluing.exists_isOutwardArcBalls_iff_isDiffeomorphic`).  Every surface that comes
off when a surface is cut twice consists of such spheres
(`FurtherTheory.FRSGluing.TwiceCut.isSpheres`).

Along the `z`-axis of ball `i` a band coloured `U' i` runs up to the north pole and one coloured
`U i` down to the south pole, both framed by the direction of `y`.  They start at the top base of
one coupon, `U i` on the left and `U' i` on the right, which is bent around the centre and has
nothing at its bottom base.  It is coloured by the morphism `λ̄ : 𝟙 ⟶ U i ⊗ U' i` dual to the
pairing `e i`.  The weight is `0`.

See more: ffrs-tft-construction-rcft p.16
See more: frs-tft-construction-rcft p.23
Convention: `B⁻` for `U = U_k`, `U' = U_k̄`, with any colours and number of balls; the bands end at the marked points of `H`, which fixes these; seen along `y`, black side in front as on p.14; the source bends bands, not the coupon; outward normals reverse orientations: `(U, -)` is `positive = true`. -/
def IsOutwardArcBalls (θ : 𝟭 C ≅ 𝟭 C) {H : DecoratedSurface C} {ι : Type}
    (sphere : ι → S2 → H.surface.carrier) {U U' : ι → C} (e : ∀ i, U i ≅ (U' i)ᘁ)
    (B : DecoratedCobordism DecoratedSurface.empty H) : Prop :=
  B.weight = 0 ∧ ∃ Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ),
    (∀ i, IsOpen {x | (Ψ x).1 = i}) ∧ Function.Injective Ψ ∧ range Ψ = univ ×ˢ roundBall ∧
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2) ∧
    B.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2) ∧
    (∀ i u, Ψ (B.toBordismB.outEnd (sphere i u)) = (i, spacePoint u)) ∧
    B.graph.figure.1 =
      {z | ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
        ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = (if b then U' i else U i) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), a * side b) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)} ∧
    B.graph.figure.2 =
      {w | ∃ i, w.2 = Arrow.mk (copairing k θ (e i)) ∧
        IsSameCoupon (fun q => (i, bentCoupon q)) (Ψ ∘ w.1)}

end FurtherNotions.SurfaceGluing

end
