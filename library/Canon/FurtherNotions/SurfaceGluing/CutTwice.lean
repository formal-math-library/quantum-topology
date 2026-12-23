import Canon.Bordism.SumDiffeomorph
import Canon.FurtherNotions.SurfaceGluing.ArcBalls
import Canon.FurtherNotions.SurfaceGluing.CutAlongCircles

/-!
# Cutting decorated surfaces twice

A decorated surface is cut along circles, and then again along the rims of the lower hemispheres.
This splits off one sphere for each circle.  The cobordisms of the two cuts are composed, and the
spheres are filled, in the source by balls with one arc each: the result is the gluing cobordism,
from what is left of the surface with its new hemispheres back to the surface.

## Main definitions

* `DefectTQFT.FRS.CapPairs S`: a decorated surface cut twice, with `S` left beside the spheres.
* `DefectTQFT.FRS.IsGluingCobordism P B N`: `N` is the gluing cobordism for the filling `B`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.RoundSphere (S2 ofSpace)
open DefectTQFT.RoundSheets (spacePoint)
open FurtherNotions.SurfaceGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing

/-- The half-turn `(x, y, z) ↦ (-x, y, -z)` of the round sphere. -/
def halfTurn (u : S2) : S2 :=
  ofSpace (-(spacePoint u).1, (spacePoint u).2.1, -(spacePoint u).2.2)

end FurtherNotions.SurfaceGluing

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The decorated surface `E` is **cut twice**, and `S` is left beside some spheres.  First `E` is
cut along the circles `circle i`, with hemispheres coloured `U i`; then the result is cut along the
rims of the lower hemispheres, turned by `(x, y, z) ↦ (-x, y, -z)`, with hemispheres coloured
`U' i`.  This gives the disjoint union of `S` and `spheres`, however the two cuts are made
(`DefectTQFT.FRS.CapPairs.exists_diffeomorph_sum`), and determines the maps of the pieces. So `S` is
what is left of `E`, with a pair of caps for each circle, whence the name; the poles carry the
points `(U i, +)` and `(U' i, +)`.  And `spheres` consists of one round sphere for each circle, with
`(U' i, -)` at its north and `(U i, -)` at its south pole.  For finitely many disjoint circles with
collars that avoid the marked points there is such an `S`, and only one up to a diffeomorphism that
matches the pieces: `DefectTQFT.FRS.CapPairs.exists_forall_diffeomorph`.

Convention: any number of disjoint circles at once and any colours, the source's being one circle with `U_k`, `U_k̄`; the canonical isomorphism of p.17 with `S ⊔ H⁻` is built in: the second cut surface is this union, through the maps of its pieces; orientations, arcs and signs as in `CutAlongCircles`.
See more: ffrs-tft-construction-rcft p.13
See more: ffrs-tft-construction-rcft p.17
See more: ffrs-tft-construction-rcft p.16 -/
structure CapPairs {E : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}
    (S : DecoratedSurface C) where
  /-- The maps of the annuli about the circles. -/
  circle : ι → S2 → E.surface.carrier
  /-- The surface after the first cut. -/
  middle : DecoratedSurface C
  /-- The first cut. -/
  first : CutAlongCircles E circle ε U middle
  /-- The spheres. -/
  spheres : DecoratedSurface C
  /-- The second cut. -/
  second : CutAlongCircles middle (fun i u => first.cap i false (halfTurn u)) ε U' (S.sum spheres)
  /-- The map of what is left of `E`. -/
  rest : E.surface.carrier → S.surface.carrier
  /-- The maps of the upper and lower hemispheres of `S`, continued over the annulus. -/
  cap : ι → Bool → S2 → S.surface.carrier
  /-- The maps of the spheres. -/
  sphere : ι → S2 → spheres.surface.carrier
  /-- The lower hemispheres of the first cut are the southern ones of the spheres. -/
  second_south : ∀ i u, height u < 0 →
    second.rest (first.cap i false u) = Sum.inr (sphere i u)
  /-- The lower hemispheres of the second cut are the northern ones. -/
  second_north : ∀ i u, -ε < height u →
    second.cap i false (halfTurn u) = Sum.inr (sphere i u)
  /-- What is left of `E` lies in `S`. -/
  second_rest : ∀ x ∉ equators circle, second.rest (first.rest x) = Sum.inl (rest x)
  /-- So do the upper hemispheres of the first cut. -/
  second_upper : ∀ i, ∀ u ∈ polarCap ε true,
    second.rest (first.cap i true u) = Sum.inl (cap i true u)
  /-- The upper hemispheres of the second cut are the lower ones of `S`. -/
  second_lower : ∀ i, ∀ u ∈ polarCap ε false,
    second.cap i true (halfTurn u) = Sum.inl (cap i false u)

variable {E S : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C} {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (k θ) in
/-- The spheres that come off when a surface is cut twice are **filled** by the balls `B⁻`, with one
arc each.  A pairing `λ` of the colours `U i`, `U' i` is chosen, and the coupon of the arc is the
morphism `λ̄` that is dual to it. There is a filling for every choice of pairings
(`FurtherNotions.SurfaceGluing.exists_filling`), and with it the gluing maps of the source are the
values of the gluing cobordisms (`FurtherNotions.SurfaceGluing.isCircleGluingMap_iff` for a circle,
`FurtherNotions.SurfaceGluing.isIntervalGluingMap_iff` for an interval).

See more: ffrs-tft-construction-rcft p.16
See more: ffrs-tft-construction-rcft p.14
Convention: `λ` is `pairing i`, as `U i ≅ (U' i)ᘁ`; the source fixes an arbitrary one for each `k` and uses it throughout; for simple colours, as in the source, `λ̄` is determined by `λ ∘ λ̄ = 1`; any number of balls and any colours, with `λ̄ = 0` in dimension `0`. -/
structure CapPairs.Filling (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S) where
  /-- The pairing `λ` of the colours of a ball. -/
  pairing i : U i ≅ (U' i)ᘁ
  /-- The balls. -/
  balls : DecoratedCobordism DecoratedSurface.empty P.spheres
  /-- The coupons are `λ̄`. -/
  isOutwardArcBalls : IsOutwardArcBalls k θ P.sphere pairing balls

/-- The cobordism `N`, from `S` to `E`, is the **gluing cobordism** of a surface `E` that is cut
twice, with `S` left beside spheres, for the filling `B` of the spheres: the cobordisms of the two
cuts are composed, from `S` and the spheres to `E`, and `B` is glued to the spheres. So `N` is the
composite of `S ≅ S ⊔ ∅`, the cylinder over `S` beside `B`, and the cobordisms of the two cuts. Its
coupons are those of `B`. Its value is the gluing map
(`FurtherNotions.SurfaceGluing.map_of_isGluingCobordism`).

Convention: for every filling `B`, number of circles and colours.  The source's `M̃`, whose value is the gluing map `G`, is `N` for `B = B⁻`, the ball with `λ̄` on its coupon, for two circles two such balls: `IsOutwardArcBalls`.
See more: ffrs-tft-construction-rcft p.27
See more: ffrs-tft-construction-rcft p.36
See more: ffrs-tft-construction-rcft p.17
See more: ffrs-tft-construction-rcft p.13 -/
def IsGluingCobordism (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S) (B : P.Filling k θ)
    (N : DecoratedCobordism S E) : Prop :=
  ∃ (M : DecoratedCobordism (S.sum P.spheres) E) (I : DecoratedCobordism S S)
    (F : DecoratedCobordism (S.sum .empty) (S.sum P.spheres))
    (L : DecoratedCobordism S (S.sum .empty)) (G : DecoratedCobordism S (S.sum P.spheres)),
    P.second.cobordism.IsGluing P.first.cobordism M ∧
    I.IsMappingCylinder (Diffeomorph.refl _ _ _) ∧ I.IsDisjointUnion B.balls F ∧
    L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm ∧ L.IsGluing F G ∧
    G.IsGluing M N

end DefectTQFT.FRS

end
