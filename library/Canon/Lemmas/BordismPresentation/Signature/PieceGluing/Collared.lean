/-
Gluings of 1-morphisms whose collars are those of the two pieces.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.BordismPresentation.Signature.AngleMap

/-!
# Collared gluings of 1-morphisms

`BordismB.CSig.Hom.IsGluing` says where the boundary of the glued bounding 3-manifold goes, but
not its collar.  A horizontal gluing of 2-morphisms needs the collar too: across the seam over a
surface, the closed-up 3-manifolds are smooth in the collars of the bounding 3-manifolds.  In a
collared gluing the collar of the glued 3-manifold is, near the boundary, the collar of the two
pieces, and along the crease their collars with the corner opened.

## Main definitions

* `BordismB.CSig.Hom.IsCollaredGluing f g h a₁ a₂ k₁ k₂`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open BordismPresentation.Signature (cornerUnfold)

noncomputable section

namespace BordismB.CSig

variable {A B C : Obj}

/-- A gluing `h` of the 1-morphisms `f` and `g` (`BordismB.CSig.Hom.IsGluing`) is **collared**
when, near the boundary, the collar of the bounding 3-manifold of `h` is

* off the bounding surface of `B`, the collar of the bounding 3-manifold of `f` followed by `k₁`,
  and that of `g` followed by `k₂`;
* at height `R` over the point `(s, y)` of the two-sided collar of the 1-manifold of `B` in the
  surface of `h`, for `s ≤ 0` the point of the bounding 3-manifold of `f` at height `d` over the
  point `(-a, y)` of the two-sided collar of that 1-manifold in the closed-up surface of `f`,
  where `(a, d)` is `(-s, R)` unfolded (`BordismPresentation.Signature.cornerUnfold`), and for
  `0 ≤ s` the mirror image of this in `g`. -/
structure Hom.IsCollaredGluing (f : Hom A B) (g : Hom B C) (h : Hom A C)
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) : Prop where
  /-- The underlying gluing. -/
  isGluing : f.IsGluing g h a₁ a₂ k₁ k₂
  /-- Off the shared bounding surface the collar is that of the first piece. -/
  eventually_left : ∀ p, p ∉ range f.inclOut →
    ∀ᶠ z in 𝓝 ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1), p), ∀ q,
      h.boundaryIncl q = k₁ (f.boundaryIncl z.2) →
        h.bounding.targetCollar (z.1, q) = k₁ (f.bounding.targetCollar z)
  /-- Off the shared bounding surface the collar is that of the second piece. -/
  eventually_right : ∀ p, p ∉ range g.inclIn →
    ∀ᶠ z in 𝓝 ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1), p), ∀ q,
      h.boundaryIncl q = k₂ (g.boundaryIncl z.2) →
        h.bounding.targetCollar (z.1, q) = k₂ (g.bounding.targetCollar z)
  /-- At the crease the collar is that of the pieces with the corner opened. -/
  exists_crease : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (s : ℝ) (y : B.manifold.carrier),
    Manifold.halfLineCoord t < ε → |s| < ε →
      (s ≤ 0 → h.bounding.targetCollar (t, h.inclBordism
          (BordismB.bicollar f.bordism g.bordism a₁ a₂ (s, y))) =
        k₁ (f.bounding.targetCollar
          (Manifold.halfLineMk (cornerUnfold (-s, Manifold.halfLineCoord t)).2,
            BordismB.bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut
              (-(cornerUnfold (-s, Manifold.halfLineCoord t)).1, y)))) ∧
      (0 ≤ s → h.bounding.targetCollar (t, h.inclBordism
          (BordismB.bicollar f.bordism g.bordism a₁ a₂ (s, y))) =
        k₂ (g.bounding.targetCollar
          (Manifold.halfLineMk (cornerUnfold (s, Manifold.halfLineCoord t)).2,
            BordismB.bicollar B.bounding g.bordism g.inclIn g.inclBordism
              ((cornerUnfold (s, Manifold.halfLineCoord t)).1, y))))

end BordismB.CSig

end
