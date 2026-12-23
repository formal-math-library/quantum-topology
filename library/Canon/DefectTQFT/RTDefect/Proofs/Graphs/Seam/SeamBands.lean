/-
Coordinates along the common circles of the pieces of a sheet.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamPieces

/-!
# Bands along the seams of a union

Around every common circle the sheet has coordinates of height and of the point of the circle,
the height positive on the second side, and near the circle the two legs which end there run
along the line over the point `1`.

## Main definitions

* `FieldTheoryResults.RTDefect.SeamBands`: the coordinates.
* `FieldTheoryResults.RTDefect.SeamPieces.legCurve`: the legs in the whole sheet.
-/

open Set DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

/-- The curve of the leg over a common circle in the whole sheet. -/
def SeamPieces.legCurve (S : SeamPieces Y) (l : S.Seam) (s : Bool) (u : ℝ) : Y.carrier :=
  S.union.map _ ((S.net _).strand (S.leg l s) u).1

/-- Regular positive coordinates along the common circles, in which the legs start straight. -/
structure SeamBands (S : SeamPieces Y) where
  /-- The coordinates along a circle. -/
  band : S.Seam → ℝ × Circle → Y.carrier
  /-- The height up to which they are good. -/
  width : ℝ
  /-- It is positive. -/
  width_pos : 0 < width
  /-- They are regular. -/
  regular : ∀ l t z, |t| < width →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (band l) (t, z)
  /-- They are positive. -/
  positive : ∀ l t z, |t| < width →
    (realLine.prod Surface.circleOrientation).PreservesAt Y.orientation (band l) (t, z)
  /-- They are embedded. -/
  injOn : ∀ l, InjOn (band l) (Ioo (-width) width ×ˢ univ)
  /-- At the height `0` they run along the circle. -/
  band_zero : ∀ l s z, band l (0, z) = S.union.map _ (S.union.rim l s z)
  /-- The leg of a side starts along the line over `1` on its side. -/
  leg_line : ∀ l s, ∃ (τ : ℝ → ℝ) (u₃ : ℝ), 0 < u₃ ∧ u₃ ≤ 1 ∧
    ContDiffOn ℝ ∞ τ (Icc 0 u₃) ∧ (∀ u ∈ Icc 0 u₃, 0 < derivWithin τ (Icc 0 u₃) u) ∧
    τ 0 = 0 ∧ τ u₃ < width ∧
    ∀ u ∈ Icc 0 u₃, S.union.map _ ((S.net _).strand (S.leg l s) u).1 =
      band l ((bif s then 1 else -1) * τ u, 1)

end FieldTheoryResults.RTDefect

end
