/-
The data for the comparison of the two gluings of a filling.
-/
import Canon.DefectTQFT.Proofs.FRS.GluingMap.LensMap
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar

/-!
# The data of the comparison

A filling of a surface that is cut twice is glued in two ways: with a gluing cobordism of caps, and
with the balls and the two cobordisms back to the old surface.  This is everything that is known
when the first gluing is compared with the second.

## Main definitions

* `FurtherTheory.FRSGluing.IsLensData`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set Filter Topology
open DefectTQFT.FRS
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

/-- The filling `A` glued with a gluing cobordism of the caps `P` is `X`, through the absorption `Q`
of depth `s`; the balls `B` have the coordinates `Ψ`, vertical near the poles; the graph of `A` is
straight up to the depth `ρ` of the collar, of which the part of depth `d` is pushed. -/
structure IsLensData (T : TwiceCut E f ε U U' S H) (P : ArcPairs S) (σ : ι ≃ Fin P.num)
    (glue : S.surface.carrier → E.surface.carrier) (coupon : ∀ i, (U' i)ᘁ ⟶ U i)
    (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H)
    (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) (δ : ℝ)
    (X : DecoratedCobordism DecoratedSurface.empty E)
    (j Q : A.toBordismB.carrier → X.toBordismB.carrier) (D s d ρ : ℝ) : Prop where
  /-- The caps of `P` are the hemispheres of `T`, with the same coupons. -/
  caps : Matches T P σ
  coupons : ∀ i, Arrow.mk (P.coupon (σ i)) = Arrow.mk (coupon i)
  /-- The map `glue` is the identity of what is left of `E`. -/
  glue_rest : ∀ x ∉ equators f, glue (T.rest x) = x
  balls : IsArcReading T.sphere U U' coupon B Ψ δ
  /-- Near the poles the collars of the balls are vertical. -/
  vertical : ∀ i b, ∀ᶠ p in 𝓝 ((halfLineMk 0, ofSpace (pole b)) : EuclideanHalfSpace 1 × S2),
    Ψ (B.toBordismB.outCollar (p.1, T.sphere i p.2)) = (i, (spacePoint p.2).1,
      (spacePoint p.2).2.1, (spacePoint p.2).2.2 -
        side b * (4 * s)⁻¹ * collarProfile (collarProfile (halfLineCoord p.1)))
  absorption : IsAbsorption P glue δ A X j Q D s
  depth_pos : 0 < s
  straight : A.graph.IsStraightBelow A.toBordismB.outCollar true S.marks ρ
  push_pos : 0 < d
  push_lt : d < ρ
  /-- The change of depth is increasing. -/
  push_mono : ∀ h ∈ Icc (0 : ℝ) 1, StrictMono (lensDepth d (4 * s) h) ∧
    ∀ t, ∃ a > (0 : ℝ), HasDerivAt (lensDepth d (4 * s) h) a t

end FurtherTheory.FRSGluing

end
