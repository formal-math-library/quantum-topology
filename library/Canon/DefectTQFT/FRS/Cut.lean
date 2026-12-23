import Canon.DefectTQFT.FRS.GluingCobordism
import Canon.DefectTQFT.FRS.WorldSheet

/-!
# Cutting world sheets along circles and intervals

An oriented world sheet is cut along an embedded circle that avoids the insertions, and two
hemispheres with one bulk insertion each are glued to the cuts; or along an embedded interval
between two points of the boundary, and two half-discs with one boundary insertion each are glued
to the cuts.

## Main definitions

* `DefectTQFT.FRS.IsCircleCollar X f ε`: a collar of a circle to cut along.
* `DefectTQFT.FRS.CircleCut X f ε i j i' j' φ φ'`: the world sheets cut along it.
* `DefectTQFT.FRS.IsIntervalCollar X f ε M N`: a collar of an interval to cut along.
* `DefectTQFT.FRS.IntervalCut X f ε M N U U' ψ ψ'`: the world sheets cut along it.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- `1` for `true`, the upper side, and `-1` for `false`. -/
def side (upper : Bool) : ℝ :=
  if upper then 1 else -1

/-- The unit sphere above `z = -ε`, or below `z = ε`. -/
def sphereCap (ε : ℝ) (upper : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ roundSphere | -ε < side upper * p.2.2}

/-- The annulus `|z| < ε` of the unit sphere. -/
def equatorialAnnulus (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ roundSphere | |p.2.2| < ε}

/-- The equator of the unit sphere. -/
def equator : Set (ℝ × ℝ × ℝ) :=
  {p ∈ roundSphere | p.2.2 = 0}

/-- The unit disc of the plane. -/
def unitDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The unit disc above `y = -ε`, or below `y = ε`. -/
def discCap (ε : ℝ) (upper : Bool) : Set (ℝ × ℝ) :=
  {p ∈ unitDisc | -ε < side upper * p.2}

/-- The strip `|y| < ε` of the unit disc. -/
def discStrip (ε : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unitDisc | |p.2| < ε}

/-- The chord `y = 0` of the unit disc. -/
def chord : Set (ℝ × ℝ) :=
  {p ∈ unitDisc | p.2 = 0}

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The map `f` of space embeds the annulus `|z| < ε` of the unit sphere, oriented by the outward
normal, into the inside of the oriented surface `X`, preserving orientation, and the equator goes
to a circle without insertions.

See more: ffrs-tft-construction-rcft p.18
See more: ffrs-tft-construction-rcft p.20
See more: ffrs-tft-construction-rcft p.19
Convention: smooth collars; no insertion lies on the circle that is cut, else cutting has no meaning; the sphere has the outward orientation, as all 2-orientations here are opposite to the source's; only `0 < ε < 1`. -/
structure IsCircleCollar (X : WorldSheet k A) (f : ℝ × ℝ × ℝ → X.carrier) (ε : ℝ) : Prop where
  /-- The width is admissible. -/
  width : 0 < ε ∧ ε < 1
  /-- The map is smooth near the annulus. -/
  contMDiffOn : ∃ O, IsOpen O ∧ equatorialAnnulus ε ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ f O
  /-- It is injective on the annulus. -/
  injOn : InjOn f (equatorialAnnulus ε)
  /-- It preserves orientation. -/
  positive : ∀ p ∈ equatorialAnnulus ε, ∀ v w : ℝ × ℝ × ℝ,
    p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
    p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 → 0 < det3 p v w →
      IsPositivePair X.orientation (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) f p v)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) f p w)
  /-- The annulus is inside. -/
  interior : f '' equatorialAnnulus ε ⊆ (𝓡∂ 2).interior X.carrier
  /-- The circle avoids the insertions. -/
  bulk_notMem : ∀ b, X.bulkPt b ∉ f '' equator

/-- A world sheet cut along the circle `f (equator)`: what is left of `X`, with the upper cap
`z > -ε` of the sphere glued where `f` has `z < 0` and the lower cap where it has `z > 0`.  The
decoration of `X` is kept; the north pole carries the field `φ` with germ `-∂x`, the south pole
`φ'` with germ `∂x`.  Here `f` is a collar of the circle.

See more: ffrs-tft-construction-rcft p.19
See more: ffrs-tft-construction-rcft p.18
See more: ffrs-tft-construction-rcft p.11
Convention: p.11 orients `S²` by the inward normal; all 2-orientations here are reversed (`WorldSheet`), so the caps take the outward one, as the collar does; quotient given by maps of its pieces; germs up to scale; oriented sheets; any labels, `i'`, `j'` being the source's `ī`, `j̄`. -/
structure CircleCut (X : WorldSheet k A) (f : ℝ × ℝ × ℝ → X.carrier) (ε : ℝ) (i j i' j' : C)
    (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') where
  /-- The map that is cut along is a collar of the circle, of width `ε`. -/
  collar : IsCircleCollar X f ε
  /-- The cut world sheet. -/
  sheet : WorldSheet k A
  /-- The map of what is left of `X`. -/
  rest : X.carrier → sheet.carrier
  /-- The maps of the two caps. -/
  cap : Bool → ℝ × ℝ × ℝ → sheet.carrier
  /-- The rest is embedded with its orientation. -/
  rest_smooth : ∀ x ∉ f '' equator, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ rest x ∧
    X.orientation.PreservesAt sheet.orientation rest x ∧
    (rest x ∈ (𝓡∂ 2).boundary sheet.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier)
  /-- The rest is embedded injectively. -/
  rest_injOn : InjOn rest (f '' equator)ᶜ
  /-- The caps are smooth. -/
  cap_smooth : ∀ b, ∃ O, IsOpen O ∧ sphereCap ε b ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (cap b) O
  /-- The caps preserve orientation and lie inside. -/
  cap_positive : ∀ b, ∀ p ∈ sphereCap ε b, cap b p ∈ (𝓡∂ 2).interior sheet.carrier ∧
    ∀ v w : ℝ × ℝ × ℝ, p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
      p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 → 0 < det3 p v w →
        IsPositivePair sheet.orientation (cap b p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (cap b) p v)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (cap b) p w)
  /-- The caps are injective and disjoint from each other. -/
  cap_injective : ∀ b c p q, p ∈ sphereCap ε b → q ∈ sphereCap ε c → cap b p = cap c q →
    b = c ∧ p = q
  /-- A cap meets the rest exactly in its half of the annulus, through `f`. -/
  overlap : ∀ x ∉ f '' equator, ∀ b, ∀ p ∈ sphereCap ε b,
    rest x = cap b p ↔ side b * p.2.2 < 0 ∧ x = f p
  /-- The pieces cover the sheet. -/
  cover : ∀ y, (∃ x ∉ f '' equator, rest x = y) ∨ ∃ b, ∃ p ∈ sphereCap ε b, cap b p = y
  /-- The bulk insertions are the old ones and two new ones. -/
  bulkEquiv : X.Bulk ⊕ Bool ≃ sheet.Bulk
  /-- The boundary insertions are the old ones. -/
  bdryEquiv : X.Bdry ≃ sheet.Bdry
  /-- The old bulk insertions are kept. -/
  bulk_old : ∀ b, sheet.bulkPt (bulkEquiv (Sum.inl b)) = rest (X.bulkPt b) ∧
    (∃ c > (0 : ℝ), tangentCoord (sheet.bulkVec (bulkEquiv (Sum.inl b))) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) rest (X.bulkPt b) (X.bulkVec b))) ∧
    sheet.bulkLeft (bulkEquiv (Sum.inl b)) = X.bulkLeft b ∧
    sheet.bulkRight (bulkEquiv (Sum.inl b)) = X.bulkRight b ∧
    Arrow.mk (sheet.bulkField (bulkEquiv (Sum.inl b))) = Arrow.mk (X.bulkField b)
  /-- The new insertions are at the poles. -/
  bulk_new : ∀ b, sheet.bulkPt (bulkEquiv (Sum.inr b)) = cap b (pole b) ∧
    (∃ c > (0 : ℝ), tangentCoord (sheet.bulkVec (bulkEquiv (Sum.inr b))) =
      c • tangentCoord (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (cap b) (pole b)
        (-side b, (0 : ℝ), (0 : ℝ))))
  /-- The upper pole carries `φ`. -/
  upper_field : sheet.bulkLeft (bulkEquiv (Sum.inr true)) = i ∧
    sheet.bulkRight (bulkEquiv (Sum.inr true)) = j ∧
    Arrow.mk (sheet.bulkField (bulkEquiv (Sum.inr true))) = Arrow.mk φ.1
  /-- The lower pole carries `φ'`. -/
  lower_field : sheet.bulkLeft (bulkEquiv (Sum.inr false)) = i' ∧
    sheet.bulkRight (bulkEquiv (Sum.inr false)) = j' ∧
    Arrow.mk (sheet.bulkField (bulkEquiv (Sum.inr false))) = Arrow.mk φ'.1
  /-- The old boundary insertions are kept. -/
  bdry_old : ∀ b, sheet.bdryPt (bdryEquiv b) = rest (X.bdryPt b) ∧
    (∃ c > (0 : ℝ), tangentCoord (sheet.bdryVec (bdryEquiv b)) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) rest (X.bdryPt b) (X.bdryVec b))) ∧
    sheet.bdryColour (bdryEquiv b) = X.bdryColour b ∧
    sheet.bdrySource (bdryEquiv b) = X.bdrySource b ∧
    sheet.bdryTarget (bdryEquiv b) = X.bdryTarget b ∧
    Arrow.mk (sheet.bdryField (bdryEquiv b)) = Arrow.mk (X.bdryField b)
  /-- The boundary keeps its modules. -/
  segment_old : ∀ x y, rest x.1 = y.1 → sheet.segmentLabel y = X.segmentLabel x

/-- The map `f` of the plane embeds the strip `|y| < ε` of the unit disc, oriented clockwise, into
the oriented surface `X`, preserving orientation and sending exactly the points of the circle to
the boundary, and the chord `y = 0` goes to an interval without insertions whose end at `x = -1`
is on a segment labelled `M` and whose end at `x = 1` is on one labelled `N`.

See more: ffrs-tft-construction-rcft p.15
See more: ffrs-tft-construction-rcft p.14
See more: ffrs-tft-construction-rcft p.16
Convention: smooth collars; no insertion lies on the interval that is cut, else cutting has no meaning; the disc is oriented clockwise, as all 2-orientations here are opposite to the source's; only `0 < ε < 1`. -/
structure IsIntervalCollar (X : WorldSheet k A) (f : ℝ × ℝ → X.carrier) (ε : ℝ)
    (M N : Mod C A) : Prop where
  /-- The width is admissible. -/
  width : 0 < ε ∧ ε < 1
  /-- The map is smooth on the strip. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (discStrip ε)
  /-- It is injective on the strip. -/
  injOn : InjOn f (discStrip ε)
  /-- The clockwise orientation goes to that of the surface. -/
  positive : ∀ p ∈ discStrip ε, ∀ v w : ℝ × ℝ, v.1 * w.2 - v.2 * w.1 < 0 →
    IsPositivePair X.orientation (f p)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip ε) p v)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip ε) p w)
  /-- The points of the circle are those that go to the boundary. -/
  boundary : ∀ p ∈ discStrip ε, f p ∈ (𝓡∂ 2).boundary X.carrier ↔ p.1 ^ 2 + p.2 ^ 2 = 1
  /-- The interval avoids the bulk insertions. -/
  bulk_notMem : ∀ b, X.bulkPt b ∉ f '' chord
  /-- The interval avoids the boundary insertions. -/
  bdry_notMem : ∀ b, X.bdryPt b ∉ f '' chord
  /-- The left end is on a segment labelled `M`. -/
  left_label : ∀ x, x.1 = f (-1, 0) → X.segmentLabel x = M
  /-- The right end is on a segment labelled `N`. -/
  right_label : ∀ x, x.1 = f (1, 0) → X.segmentLabel x = N

/-- A world sheet cut along the interval `f (chord)`: what is left of `X`, with the upper cap
`y > -ε` of the disc glued where `f` has `y < 0` and the lower cap where it has `y > 0`.  The
decoration of `X` is kept; `(0, 1)` carries the field `ψ : M ⊗ U ⟶ N`, `(0, -1)` the field
`ψ' : N ⊗ U' ⟶ M`, both with germs along the boundary orientation.  Here `f` is a collar of the
interval.

See more: ffrs-tft-construction-rcft p.15
See more: ffrs-tft-construction-rcft p.14
Convention: the oriented case, as `WorldSheet`; all 2-orientations are reversed, so the disc is clockwise; quotient given by maps of its pieces; germs up to positive multiples; labels are any objects, the source's `U'` being `k̄` for `U = k`. -/
structure IntervalCut (X : WorldSheet k A) (f : ℝ × ℝ → X.carrier) (ε : ℝ) (M N : Mod C A)
    (U U' : C) (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') where
  /-- The map that is cut along is a collar of the interval, of width `ε`. -/
  collar : IsIntervalCollar X f ε M N
  /-- The cut world sheet. -/
  sheet : WorldSheet k A
  /-- The map of what is left of `X`. -/
  rest : X.carrier → sheet.carrier
  /-- The maps of the two half-discs. -/
  cap : Bool → ℝ × ℝ → sheet.carrier
  /-- The rest is embedded with its orientation. -/
  rest_smooth : ∀ x ∉ f '' chord, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ rest x ∧
    X.orientation.PreservesAt sheet.orientation rest x ∧
    (rest x ∈ (𝓡∂ 2).boundary sheet.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier)
  /-- The rest is embedded injectively. -/
  rest_injOn : InjOn rest (f '' chord)ᶜ
  /-- The half-discs are smooth. -/
  cap_smooth : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (cap b) (discCap ε b)
  /-- The half-discs preserve orientation and send the circle to the boundary. -/
  cap_positive : ∀ b, ∀ p ∈ discCap ε b,
    (cap b p ∈ (𝓡∂ 2).boundary sheet.carrier ↔ p.1 ^ 2 + p.2 ^ 2 = 1) ∧
    ∀ v w : ℝ × ℝ, v.1 * w.2 - v.2 * w.1 < 0 → IsPositivePair sheet.orientation (cap b p)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (cap b) (discCap ε b) p v)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (cap b) (discCap ε b) p w)
  /-- The half-discs are injective and disjoint from each other. -/
  cap_injective : ∀ b c p q, p ∈ discCap ε b → q ∈ discCap ε c → cap b p = cap c q →
    b = c ∧ p = q
  /-- A half-disc meets the rest exactly in its half of the strip, through `f`. -/
  overlap : ∀ x ∉ f '' chord, ∀ b, ∀ p ∈ discCap ε b,
    rest x = cap b p ↔ side b * p.2 < 0 ∧ x = f p
  /-- The pieces cover the sheet. -/
  cover : ∀ y, (∃ x ∉ f '' chord, rest x = y) ∨ ∃ b, ∃ p ∈ discCap ε b, cap b p = y
  /-- The bulk insertions are the old ones. -/
  bulkEquiv : X.Bulk ≃ sheet.Bulk
  /-- The boundary insertions are the old ones and two new ones. -/
  bdryEquiv : X.Bdry ⊕ Bool ≃ sheet.Bdry
  /-- The old bulk insertions are kept. -/
  bulk_old : ∀ b, sheet.bulkPt (bulkEquiv b) = rest (X.bulkPt b) ∧
    (∃ c > (0 : ℝ), tangentCoord (sheet.bulkVec (bulkEquiv b)) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) rest (X.bulkPt b) (X.bulkVec b))) ∧
    sheet.bulkLeft (bulkEquiv b) = X.bulkLeft b ∧
    sheet.bulkRight (bulkEquiv b) = X.bulkRight b ∧
    Arrow.mk (sheet.bulkField (bulkEquiv b)) = Arrow.mk (X.bulkField b)
  /-- The old boundary insertions are kept. -/
  bdry_old : ∀ b, sheet.bdryPt (bdryEquiv (Sum.inl b)) = rest (X.bdryPt b) ∧
    (∃ c > (0 : ℝ), tangentCoord (sheet.bdryVec (bdryEquiv (Sum.inl b))) =
      c • tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) rest (X.bdryPt b) (X.bdryVec b))) ∧
    sheet.bdryColour (bdryEquiv (Sum.inl b)) = X.bdryColour b ∧
    sheet.bdrySource (bdryEquiv (Sum.inl b)) = X.bdrySource b ∧
    sheet.bdryTarget (bdryEquiv (Sum.inl b)) = X.bdryTarget b ∧
    Arrow.mk (sheet.bdryField (bdryEquiv (Sum.inl b))) = Arrow.mk (X.bdryField b)
  /-- The new insertions are at `(0, ±1)`, their germs positive on the boundary. -/
  bdry_new : ∀ b, sheet.bdryPt (bdryEquiv (Sum.inr b)) = cap b (0, side b) ∧
    IsBoundaryPositive sheet.orientation (sheet.bdryPt (bdryEquiv (Sum.inr b)))
      (sheet.bdryVec (bdryEquiv (Sum.inr b)))
  /-- The upper insertion carries `ψ`. -/
  upper_field : sheet.bdryColour (bdryEquiv (Sum.inr true)) = U ∧
    sheet.bdrySource (bdryEquiv (Sum.inr true)) = M ∧
    sheet.bdryTarget (bdryEquiv (Sum.inr true)) = N ∧
    Arrow.mk (sheet.bdryField (bdryEquiv (Sum.inr true))) = Arrow.mk ψ.1
  /-- The lower insertion carries `ψ'`. -/
  lower_field : sheet.bdryColour (bdryEquiv (Sum.inr false)) = U' ∧
    sheet.bdrySource (bdryEquiv (Sum.inr false)) = N ∧
    sheet.bdryTarget (bdryEquiv (Sum.inr false)) = M ∧
    Arrow.mk (sheet.bdryField (bdryEquiv (Sum.inr false))) = Arrow.mk ψ'.1
  /-- The old boundary keeps its modules. -/
  segment_old : ∀ x y, x.1 ∉ f '' chord → rest x.1 = y.1 →
    sheet.segmentLabel y = X.segmentLabel x

end DefectTQFT.FRS

end
