import Canon.Export.CGP.SurgeryData
import Canon.Kirby.FullTwist
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surgery presentations of the 3-sphere and their steps

A framed link of the 3-sphere together with an identification of the result of its surgery with
an oriented manifold; for the 3-sphere itself, the two steps between such presentations that respect the identifications:
isotopy and the addition or removal of a circle with framing `±1`.

## Main definitions

* `Export.SurgeryPresentation`: surgery presentations of an oriented manifold.
* `Export.SpherePresentation`: those of the 3-sphere.
* `Export.SpherePresentation.IsIsotopyStep`: an isotopy compatible with the gluings.
* `Export.SpherePresentation.IsUnitCircleStep`: a blow-up or blow-down compatible with the
  gluings.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A surgery presentation of the oriented manifold `(M, o)`: any framed link in the 3-sphere,
with a chosen identification `glue` of the result of surgery on it with `(M, o)`, a map of the
sphere that exhibits `(M, o)` as that surgery through some tube of the link with the given
framings (`Export.IsSurgeryAlong`).  The link may have no component.

See more: lyubashenko-invariants-mcg p.52
Convention: the manifold is given and the identification with it is recorded by the map of the 3-sphere it gives off the link, which preserves orientation; its values on the link play no role. -/
structure SurgeryPresentation (o : Manifold.Orientation I M) where
  /-- The number of components of the link. -/
  components : ℕ
  /-- The framed link. -/
  link : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) components
  /-- The identification of the result of surgery with the manifold. -/
  glue : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M
  exists_isSurgeryAlong : ∃ Tb : Knot.Tube link.toLink, IsSurgeryAlong link Tb o glue

/-- The surgery presentations of the 3-sphere with its orientation as the boundary of the ball:
framed links in the 3-sphere with an identification of the surgered manifold with the sphere.
These are the objects of the reduction to the empty link.

See more: standard textbooks
Convention: `Export.SurgeryPresentation` at `(M, o) = (S³, standard orientation)`, other manifolds being cases of that notion; the identification is recorded by the map of the 3-sphere it gives off the link and preserves orientation; its values on the link play no role. -/
abbrev SpherePresentation : Type :=
  SurgeryPresentation (Manifold.sphereOrientation 3)

namespace SpherePresentation

/-- The presentation `A` passes to the presentation `B` by an isotopy step compatible with the
gluings: an isotopy of the 3-sphere from the identity ends in a diffeomorphism `Φ` that carries
the components of `A` onto those of `B` with the same framings, and the gluing of `B` after `Φ`
is the gluing of `A` off the link of `A`.

See more: standard textbooks
Convention: an isotopy is a smooth family of diffeomorphisms starting at the identity; components are carried as sets, so they may be renumbered, reparametrised and reversed. -/
def IsIsotopyStep (A B : SpherePresentation) : Prop :=
  ∃ (Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : Fin B.components ≃ Fin A.components),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ i, Φ 1 '' range (A.link.toLink (e i)) = range (B.link.toLink i)) ∧
      (∀ i, B.link.framing i = A.link.framing (e i)) ∧
      ∀ x ∈ A.link.toLink.complement, B.glue (Φ 1 x) = A.glue x

/-- The presentation `B` is the presentation `A` with a circle of framing `ε = ±1` blown down,
compatibly with the gluings: an orientation-preserving diffeomorphism `ψ` of the sphere puts the
component `k` on the great circle `(cos t, sin t, 0, 0)`, so that it is unknotted, the other
components moved by `ψ` and then by `-ε` full twists about that circle are those of `B`, with
framings lowered by `ε` times the square of the linking number with the circle, and the gluing of
`B` after these two maps is the gluing of `A` off the link of `A`. -/
def IsBlowDownStep (A B : SpherePresentation) : Prop :=
  ∃ (k : Fin A.components) (ι : Fin B.components ↪ Fin A.components)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    range ι = {k}ᶜ ∧ (A.link.framing k = 1 ∨ A.link.framing k = -1) ∧
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
    (∀ t : ℝ, (ψ (A.link.toLink k t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0]) ∧
    (∀ i : Fin B.components,
      (∀ t : ℝ, (B.link.toLink i t : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-A.link.framing k) (ψ (A.link.toLink (ι i) t))) ∧
      B.link.framing i = A.link.framing (ι i) -
        A.link.framing k * A.link.toLink.sphereLinkingNumber (ι i) k ^ 2) ∧
    ∀ x ∈ A.link.toLink.complement, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (y : EuclideanSpace ℝ (Fin 4)) = Kirby.fullTwist (-A.link.framing k) (ψ x) →
        B.glue y = A.glue x

/-- The presentations `A` and `B` differ by a unit-circle step: one of them is the other with an
unknotted component of framing `ε = ±1` removed, the strands through a disc that it spans
receiving `-ε` full twists and their framings changing accordingly, compatibly with the gluings.
This is a blow-up or a blow-down, a move of Fenn and Rourke: both figures of the second source
page, and the figure of the first.

See more: habiro-unified-wrt p.35
See more: lyubashenko-invariants-mcg p.52
Convention: the move of Fenn and Rourke, so strands may link the removed circle, Kirby's move (1) being the unlinked case; signs as in `Kirby.IsFennRourkeMove`; the gluings agree after the twist, off the link; the twisted link is taken in one position, isotopies being separate steps. -/
def IsUnitCircleStep (A B : SpherePresentation) : Prop :=
  A.IsBlowDownStep B ∨ B.IsBlowDownStep A

end SpherePresentation

end Export

end
