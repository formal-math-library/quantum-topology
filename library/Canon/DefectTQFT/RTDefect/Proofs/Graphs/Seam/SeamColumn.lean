/-
The column around the coupon of the flip over a circle.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.FlipChart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Flip
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The column around the coupon of the flip

An affine map shows the band of a circle around the coupon of the flip as a column: the place in
the column is the height in the cylinder, the level is the angle, and the depth is the depth of
the band.  In this column both legs of the flip are straight up to its top, and they stay out
of it afterwards.

## Main definitions

* `FieldTheoryResults.RTDefect.seamHeight`, `FieldTheoryResults.RTDefect.seamAngle`: the two affine coordinates.
* `FieldTheoryResults.RTDefect.seamColumn`: the column over a circle, with domain `seamDomain`.

## Main results

* `FieldTheoryResults.RTDefect.isSpaceChart_seamColumn`.
* `FieldTheoryResults.RTDefect.flipStrand_eq_seamColumn`, `FieldTheoryResults.RTDefect.flipStrand_notMem_seamColumn`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect DGGPR.Spanning
open RibbonGraphB (unitSquare)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The height in the cylinder at a place of the column. -/
def seamHeight (p : ℝ) : ℝ := 19 / 40 + (p - 1 / 6) * (3 / 40)

/-- The angle at a level of the column. -/
def seamAngle (z : ℝ) : ℝ := (z - 2 / 3) * (3 / 10)

/-- The column in the coordinates of a band. -/
def seamBox (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (seamHeight x.2.1, seamAngle x.2.2, x.1 - 1 / 2)

/-- The places and levels which the chart of the column covers. -/
def seamDomain : Set (ℝ × ℝ × ℝ) :=
  {x | seamHeight x.2.1 ∈ Ioo (0 : ℝ) 1 ∧ seamAngle x.2.2 ∈ Ioo (-1 : ℝ) 1}

/-- The domain is open. -/
theorem isOpen_seamDomain : IsOpen seamDomain := by
  unfold seamDomain seamHeight seamAngle
  exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

/-- The heights at the places of the column are around the coupon. -/
theorem seamHeight_mem {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    seamHeight p ∈ Icc (37 / 80 : ℝ) (43 / 80) := by
  obtain ⟨h0, h1⟩ := hp
  constructor <;> simp only [seamHeight] <;> linarith

/-- The angles at the levels of the column. -/
theorem seamAngle_mem {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2) :
    seamAngle z ∈ Icc (-1 / 2 : ℝ) (2 / 5) := by
  obtain ⟨h0, h1⟩ := hz
  constructor <;> simp only [seamAngle] <;> linarith

/-- The column lies in the domain. -/
theorem column_subset_seamDomain : column ⊆ seamDomain := fun x hx => by
  obtain ⟨h0, h1⟩ := seamHeight_mem hx.1.2
  obtain ⟨h2, h3⟩ := seamAngle_mem hx.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The derivative of the coordinates of the column. -/
theorem hasFDerivAt_seamBox (x : ℝ × ℝ × ℝ) : HasFDerivAt seamBox
    (RibbonGraphB.frameMap ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((3 / 40 : ℝ), (0 : ℝ), (0 : ℝ))
      ((0 : ℝ), (3 / 10 : ℝ), (0 : ℝ))) x := by
  set f := RibbonGraphB.frameMap ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((3 / 40 : ℝ), (0 : ℝ), (0 : ℝ))
    ((0 : ℝ), (3 / 10 : ℝ), (0 : ℝ))
  have h : seamBox = fun y => seamBox 0 + f y := funext fun y => by
    simp [seamBox, seamHeight, seamAngle, f, RibbonGraphB.frameMap_apply]
    refine ⟨by ring, by ring, by ring⟩
  rw [h]
  exact f.hasFDerivAt.const_add _

/-- The coordinates of the column are positive. -/
theorem preservesAt_seamBox (x : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) seamBox x := by
  have hdet : 0 < RibbonGraphB.det3 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ((3 / 40 : ℝ), (0 : ℝ), (0 : ℝ))
      ((0 : ℝ), (3 / 10 : ℝ), (0 : ℝ)) := by
    simp [RibbonGraphB.det3]
  have h : seamBox = fun y => seamBox 0 + RibbonGraphB.frameMap ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      ((3 / 40 : ℝ), (0 : ℝ), (0 : ℝ)) ((0 : ℝ), (3 / 10 : ℝ), (0 : ℝ)) y := funext fun y => by
    simp [seamBox, seamHeight, seamAngle, RibbonGraphB.frameMap_apply]
    refine ⟨by ring, by ring, by ring⟩
  rw [h]
  exact RibbonGraphB.preservesAt_add_frameMap _ hdet x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)

/-- The column over a circle. -/
def seamColumn (a : Fin P.count) (x : ℝ × ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  bandPoint P a (seamBox x)

/-- Columns of two circles are apart, and each is embedded. -/
theorem seamColumn_inj {a a' : Fin P.count} {x x' : ℝ × ℝ × ℝ} (hx : x ∈ seamDomain)
    (hx' : x' ∈ seamDomain) (h : seamColumn P a x = seamColumn P a' x') : a = a' ∧ x = x' := by
  obtain ⟨ha, h1, h2, h3⟩ := bandPoint_inj P (Ioo_subset_Icc_self hx.1)
    (Ioo_subset_Icc_self hx'.1) h
  obtain ⟨w0, w1⟩ := hx.2
  obtain ⟨w0', w1'⟩ := hx'.2
  have h4 := eq_of_circleExp_eq (x := seamAngle x.2.2) (y := seamAngle x'.2.2) h2
    (abs_le.2 ⟨by linarith, by linarith⟩)
  simp only [seamBox, seamHeight, seamAngle] at h1 h3 h4
  exact ⟨ha, Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))⟩

/-- **The column over a circle is a chart of space.** -/
theorem isSpaceChart_seamColumn (a : Fin P.count) :
    IsSpaceChart (BordismB.cylinder S.surface).orientation (seamColumn P a) seamDomain where
  isOpen := isOpen_seamDomain
  contMDiffOn x hx := ((contMDiffAt_bandPoint P a (p := seamBox x) hx.1).comp x
    (show ContDiff ℝ ∞ seamBox by
      unfold seamBox seamHeight seamAngle
      fun_prop).contMDiff.contMDiffAt).contMDiffWithinAt
  injOn _ hx _ hx' h := (seamColumn_inj P hx hx' h).2
  preservesAt x hx := Manifold.Orientation.PreservesAt.comp (g := bandPoint P a) (f := seamBox)
    (preservesAt_bandPoint P a (p := seamBox x) hx.1) (preservesAt_seamBox x)
    ((contMDiffAt_bandPoint P a (p := seamBox x) hx.1).mdifferentiableAt (by simp))
    (hasFDerivAt_seamBox x).differentiableAt.mdifferentiableAt

/-- The differential of the column. -/
theorem mfderiv_seamColumn (a : Fin P.count) {x : ℝ × ℝ × ℝ} (hx : x ∈ seamDomain)
    (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) x v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) (seamBox x)
        (((3 / 40 : ℝ) * v.2.1, (3 / 10 : ℝ) * v.2.2, v.1)) := by
  refine (mfderiv_comp_apply x (g := bandPoint P a) (f := seamBox)
    ((contMDiffAt_bandPoint P a (p := seamBox x) hx.1).mdifferentiableAt (by simp))
    (hasFDerivAt_seamBox x).differentiableAt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_seamBox x).fderiv]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (bandPoint P a) (seamBox x)) ?_
  refine (RibbonGraphB.frameMap_apply _ _ _ _).trans ?_
  simp [mul_comm]

/-- In the middle plane the first direction of the column is the framing across the circle. -/
theorem mfderiv_seamColumn_depth (a : Fin P.count) {p z : ℝ}
    (hx : ((1 / 2 : ℝ), p, z) ∈ seamDomain) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (1 / 2, p, z)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      bandFrame P a (seamHeight p) (seamAngle z) := by
  have h : seamBox (1 / 2, p, z) = (seamHeight p, seamAngle z, 0) :=
    Prod.ext rfl (Prod.ext rfl (sub_self _))
  rw [mfderiv_seamColumn P a hx, bandFrame_eq P a hx.1 (seamAngle z), h]
  simp only [mul_zero]
  rfl

/-- The places of the two legs of the flip in the column. -/
def legPlace (side : Bool) : ℝ := if side then 2 / 3 else 1 / 3

/-- The height of a leg at its start is that of its place. -/
theorem flipHeight_eq_seamHeight (side : Bool) {s : ℝ} (h : s ≤ 1 / 2) :
    flipHeight side s = seamHeight (legPlace side) := by
  rw [flipHeight_of_le side h]
  cases side <;> norm_num [seamHeight, legPlace]

/-- **Up to the top of the column a leg of the flip is straight in it.** -/
theorem flipStrand_eq_seamColumn (a : Fin P.count) (side : Bool) {z : ℝ} (hz : z ≤ 2) :
    flipStrand P (a, side) (seamAngle z) = seamColumn P a (1 / 2, legPlace side, z) := by
  have h : seamAngle z ≤ 2 / 5 := by simp only [seamAngle]; linarith
  simp only [flipStrand, seamColumn, seamBox]
  rw [flipHeight_eq_seamHeight side (by linarith), flipTurn_of_le (by linarith)]
  norm_num

/-- **Above the column a leg of the flip stays out of all columns.** -/
theorem flipStrand_notMem_seamColumn (b : Fin P.count × Bool) (a : Fin P.count) {s : ℝ}
    (h : 2 / 5 < s) (hs : s ≤ 1) : flipStrand P b s ∉ seamColumn P a '' column := by
  rintro ⟨x, hx, e⟩
  have hd := column_subset_seamDomain hx
  obtain ⟨-, h1, h2, -⟩ := bandPoint_inj P (Ioo_subset_Icc_self hd.1)
    (flipHeight_mem_Icc b.2 hs) e
  obtain ⟨w0, w1⟩ := flipTurn_mem_Icc (s := s) ⟨by linarith, hs⟩
  obtain ⟨a0, a1⟩ := seamAngle_mem hx.2
  have h3 := eq_of_circleExp_eq (x := seamAngle x.2.2) (y := flipTurn s) h2
    (abs_le.2 ⟨by linarith, by linarith⟩)
  refine flipHeight_notMem_of_flipTurn_le b.2 h hs (by linarith) ?_
  rw [← show seamHeight x.2.1 = flipHeight b.2 s from h1]
  exact seamHeight_mem hx.1.2

end FieldTheoryResults.RTDefect

end
