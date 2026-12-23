/-
Frames at bulk insertions and the standard columns in them.
-/
import Canon.DefectTQFT.FRS.Network
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Frames at bulk insertions

A frame at a bulk insertion is a positive parametrisation of a neighbourhood of the insertion by a
large rectangle, the origin at the insertion and the second axis starting along the germ.  In it
the field is to fill the rectangle `[0, 4] × [1, 2]`, and the two vertical ribbons stand over the
segments from the origin to `(1, 1)` and `(3, 1)`.

## Main definitions

* `DefectTQFT.FRS.BulkFrame X b`: the frames.
* `DefectTQFT.FRS.IsPlainColumn`: vertical ribbons which do not wind, in a frame.
* `DefectTQFT.FRS.BulkFrame.columnStrand`, `DefectTQFT.FRS.BulkFrame.columnFraming`: the standard
  vertical ribbons.
-/

open CategoryTheory Set
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The rectangle of a frame. -/
def frameRect : Set (ℝ × ℝ) :=
  Icc (-10) 12 ×ˢ Icc (-12) 10

/-- The square of the field in a frame. -/
def fieldRect : Set (ℝ × ℝ) :=
  Icc 0 4 ×ˢ Icc 1 2

/-- The place of a vertical ribbon on the bottom base of the field. -/
def columnSlot (above : Bool) : ℝ :=
  if above then 1 else 3

/-- The side of a vertical ribbon. -/
def columnSide (above : Bool) : ℝ :=
  if above then 1 else -1

/-- The sides are `±1`. -/
theorem abs_columnSide (above : Bool) : |columnSide above| = 1 := by
  cases above <;> norm_num [columnSide]

/-- The square of a side is `1`. -/
theorem columnSide_mul_self (above : Bool) : columnSide above * columnSide above = 1 := by
  cases above <;> norm_num [columnSide]

/-- The profile of the standard vertical ribbons: `0` up to `1 / 2`, then increasing to `1`. -/
def columnProfile (s : ℝ) : ℝ :=
  expNegInvGlue (2 * s - 1) / expNegInvGlue 1

/-- The height of the standard vertical ribbons, from `R` down to `0`, below `m` from `1 / 2` on
and touching `0` at `1`. -/
def columnHeight (R m s : ℝ) : ℝ :=
  (R - m) * (1 - Real.smoothTransition (2 * s)) + m * (expNegInvGlue (1 - s) / expNegInvGlue 1)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

/-- A frame at the bulk insertion `b`. -/
structure BulkFrame (X : WorldSheet k A) (b : X.Bulk) where
  /-- The parametrisation. -/
  toFun : ℝ × ℝ → X.carrier
  /-- Its domain. -/
  dom : Set (ℝ × ℝ)
  isOpen_dom : IsOpen dom
  rect_subset : frameRect ⊆ dom
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun dom
  injOn : InjOn toFun dom
  mapsTo_interior : MapsTo toFun dom ((𝓡∂ 2).interior X.carrier)
  positive : ∀ q ∈ dom, IsPositivePair X.orientation (toFun q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun q (0, 1))
  map_zero : toFun (0, 0) = X.bulkPt b
  germ : ∃ a > (0 : ℝ),
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2)) =
      a • (X.bulkVec b : EuclideanSpace ℝ (Fin 2))

variable {X : WorldSheet k A} {b : X.Bulk}

namespace BulkFrame

instance : CoeFun (BulkFrame X b) fun _ => ℝ × ℝ → X.carrier :=
  ⟨BulkFrame.toFun⟩

variable (F : BulkFrame X b)

/-- The differential, in the preferred chart at the image. -/
def diff (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F q

/-- The standard vertical ribbon from the height `R` which runs below the height `m` from the
middle of its parameters on. -/
def columnStrand (R m : ℝ) (above : Bool) (s : ℝ) : X.carrier × ℝ :=
  (F (columnSlot above * columnProfile s, columnProfile s),
    columnSide above * columnHeight R m s)

/-- Its framing, over the direction of slope `a` up to the quarter of its parameters and vertical
from three quarters on. -/
def columnFraming (a : ℝ) (above : Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (F.diff (columnSlot above * columnProfile s, columnProfile s)
    (columnSide above * (1 - Real.smoothTransition (4 * s - 2)) * (1 - s),
      columnSide above * a * (1 - Real.smoothTransition (4 * s - 1)) * (1 - s)), s)

/-- The slope `a` is that of the framings of the marks over the insertion: their vectors lie over
positive and negative multiples of the direction `(1, a)`. -/
def IsMarkSlope (D : Double X) (a : ℝ) : Prop :=
  ∀ m ∈ D.surface.marks, (D.incl m.pt).1 = X.bulkPt b → ∃ c : ℝ, 0 < c * (D.incl m.pt).2 ∧
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec : EuclideanSpace ℝ (Fin 2)) =
      c • F.diff (0, 0) (1, a)

end BulkFrame

/-- The framed curve `f`, `ν` stands in the frame `F` over the segment from the origin to the slot
of the side `above`, rising monotonically from the insertion, inside `t² < h`, and does not wind:
over the insertion the framing leans to the side `σ` of the first axis, elsewhere to that side of
the segment or, if it is along the segment, forwards. -/
structure IsPlainColumn (h : X.carrier → ℝ) (F : BulkFrame X b) (above : Bool)
    (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  start : f 0 = (X.bulkPt b, columnSide above * Real.sqrt (h (X.bulkPt b)))
  side : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < columnSide above * (f s).2 ∧ (f s).2 ^ 2 < h (f s).1
  profile : ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (f s).1 = F (columnSlot above * g s, g s)) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∃ α β γ : ℝ,
      (ν s).1 = F.diff (columnSlot above * g s, g s) (α, β) ∧
      (curveVelocity f s).1 =
        γ • F.diff (columnSlot above * g s, g s) (columnSlot above, 1) ∧
      (g s = 0 → 0 < columnSide above * α) ∧
      (g s ≠ 0 → 0 ≤ columnSide above * (α - columnSlot above * β) ∧
        (α = columnSlot above * β → 0 < γ * (ν s).2 - β * (curveVelocity f s).2))

end DefectTQFT.FRS

end
