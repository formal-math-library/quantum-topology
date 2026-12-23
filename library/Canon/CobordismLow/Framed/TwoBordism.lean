import Canon.CobordismLow.Framed.Bordism
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Framed 2-bordisms and their equivalence

A framed 2-bordism between framed 1-bordisms `M` and `N` from `X` to `Y` is a framed surface
which is `M` far below, `N` far above, the sheet of `X` before some positive time and the sheet of
`Y` after some time, and which is compact over compact parts of the plane of heights and times.
Two of them are equivalent when a diffeomorphism, equal to the identity outside a compact part of
the plane, carries the framing of one to a framing that is isotopic to that of the other by an
isotopy fixed outside a compact part of the plane.

## Main definitions

* `CobordismLow.FramedTwoBordism M N`: framed 2-bordisms.
* `CobordismLow.FramedTwoBordism.IsEquivalent`: diffeomorphism and isotopy of framings, relative
  to the boundary.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A framed 2-bordism from `M` to `N`: a framed surface that is compact over compact parts of the
plane of heights and times, equals `M` below some height and `N` above some height, equals the
sheet of `X` before some positive time and the sheet of `Y` after some time. Over a large box it
is a compact surface with corners whose framing restricts to those of the two 1-bordisms and to
the constant framings on the two vertical sides, with product collars along the boundary.

See more: pstragowski-dualizable-objects-bicategories p.59
Convention: the compact surface with corners is the part over a large box, and the product collars along its four sides, in which the framing is constant across the collar, replace the halos. -/
@[ext]
structure FramedTwoBordism {X Y : FramedPoints} (M N : FramedBordism X Y) where
  /-- The surface, continued by the products beyond the box. -/
  toSurface : FramedSurface
  isCompact_inter : ∀ K : Set (ℝ × ℝ), IsCompact K →
    IsCompact (toSurface.carrier ∩ heightTime ⁻¹' K)
  exists_bottom : ∃ a, AgreeOn (belowHeight a) toSurface M.toSurface
  exists_top : ∃ b, AgreeOn (aboveHeight b) toSurface N.toSurface
  exists_left : ∃ δ > 0, AgreeOn (beforeTime δ) toSurface X.sheet
  exists_right : ∃ R, AgreeOn (afterTime R) toSurface Y.sheet

/-- The framing of `T` got from the framing of `S` by the differential of a map `f` with inverse
`g`. -/
def FramedSurface.pushFrame (S : FramedSurface) (f g : SurfaceSpace → SurfaceSpace)
    (p : SurfaceSpace) : Fin 2 → SurfaceSpace :=
  fun i ↦ fderivWithin ℝ f S.carrier (g p) (S.frame (g p) i)

/-- `H` is an isotopy of framings of `T` relative to the outside of `K`: a path, continuous in
the parameter and the point together, of smooth framings of `T` which are all equal to the
framing of `T` over the points of the plane outside `K`. -/
def FramedSurface.IsFramingIsotopy (T : FramedSurface) (K : Set (ℝ × ℝ))
    (H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace) : Prop :=
  ContinuousOn (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ T.carrier) ∧
    (∀ τ, ContDiffOn ℝ ∞ (H τ) T.carrier) ∧
    (∀ τ, ∀ p ∈ T.carrier, IsTangentFrame T.carrier p (H τ p)) ∧
    ∀ τ, ∀ p ∈ T.carrier, heightTime p ∉ K → H τ p = T.frame p

/-- A diffeomorphism of framed surfaces up to isotopy, relative to the outside of `K`: mutually
inverse smooth maps of the carriers which fix their points over the outside of `K`, such that the
pushed forward framing is joined to the framing of the target by an isotopy of framings relative
to the outside of `K`. -/
def FramedSurface.IsFramedDiffeo (K : Set (ℝ × ℝ)) (S T : FramedSurface)
    (f g : SurfaceSpace → SurfaceSpace) : Prop :=
  (MapsTo f S.carrier T.carrier ∧ MapsTo g T.carrier S.carrier ∧
      InvOn g f S.carrier T.carrier) ∧
    (ContDiffOn ℝ ∞ f S.carrier ∧ ContDiffOn ℝ ∞ g T.carrier) ∧
    ((∀ p ∈ S.carrier, heightTime p ∉ K → f p = p) ∧
      ∀ p ∈ T.carrier, heightTime p ∉ K → g p = p) ∧
    ∃ H, T.IsFramingIsotopy K H ∧
      (∀ p ∈ T.carrier, H 0 p = S.pushFrame f g p) ∧ ∀ p ∈ T.carrier, H 1 p = T.frame p

/-- Two framed surfaces are isomorphic up to isotopy relative to the outside of a compact part of
the plane of heights and times. -/
def FramedSurface.IsEquivalent (S T : FramedSurface) : Prop :=
  ∃ K, IsCompact K ∧ ∃ f g, IsFramedDiffeo K S T f g

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- Two framed 2-bordisms are isomorphic-isotopic if a diffeomorphism that is the identity near
the boundary carries the framing of one to a framing isotopic to the framing of the other by an
isotopy through framings that all satisfy the boundary conditions.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the boundary is replaced by the outside of a compact part of the plane of heights and times, where both surfaces are the products, so the diffeomorphism and the isotopy respect halos and boundary identifications. -/
def IsEquivalent (S T : FramedTwoBordism M N) : Prop :=
  FramedSurface.IsEquivalent S.toSurface T.toSurface

end FramedTwoBordism

end CobordismLow
