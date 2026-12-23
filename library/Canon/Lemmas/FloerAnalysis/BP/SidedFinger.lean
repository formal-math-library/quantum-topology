/-
Straight finger discs beside an arc of an upper circle.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc

/-!
# Sided fingers

In a diagram nice for its basepoints a finger runs from the region of a basepoint through squares,
along an arc of an upper circle, and stops in a bigon or in a region with a basepoint.  A sided
finger is a disc on a rectangle in which the lower circles are verticals, the upper circle is the
horizontal of height `-4`, and the cells above it lie in such regions, the unmarked ones in
different regions.

## Main definitions

* `FloerAnalysis.BP.sidedBox`: the rectangle.
* `FloerAnalysis.BP.cellRegion`: the region of a cell.
* `FloerAnalysis.BP.IsSidedFinger`: the sided finger.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isStraightFinger`: it is a straight finger disc.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.BP

/-- The open rectangle on which sided fingers are defined. -/
def sidedBox : Set ℂ :=
  Ioo (-(11 / 5)) 3 ×ℂ Ioo (-5) 3

/-- The region of the point of abscissa `x` above the line in a sided finger. -/
def cellRegion (D : PointedDiagram) (φ : ℂ → D.Surface) (x : ℝ) : Set D.Surface :=
  connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ (φ x)

/-- A sided finger from the region of the basepoint `D.w j`: on the rectangle it misses the
basepoints and `R`, the lower circles are the verticals with real parts in the finite set `C`
between `9 / 10` and `3 / 2` but not `1`, and the upper circles lie on the line of height `-4`,
which they fill when `C` is not empty.  The cell left of `C` is in the region of `D.w j`, those
between two lines of `C` in squares without basepoint, the one to the right in a bigon or in the
region of a basepoint, and cells without basepoints in different regions. -/
structure IsSidedFinger (D : PointedDiagram) (R : Set D.Surface) (φ : ℂ → D.Surface) (C : Finset ℝ)
    (j : Fin D.k) : Prop where
  finite : R.Finite
  isDisc : IsDisc φ sidedBox
  avoids : Disjoint (φ '' sidedBox) (range D.w ∪ R)
  mem_lower : ∀ z ∈ sidedBox, φ z ∈ (⋃ i, range (D.lower i)) ↔ z.re ∈ C
  mem_upper : ∀ z ∈ sidedBox, φ z ∈ (⋃ i, range (D.upper i)) → z.im = -4
  line : C.Nonempty → ∀ z ∈ sidedBox, z.im = -4 → φ z ∈ ⋃ i, range (D.upper i)
  lt : ∀ c ∈ C, 9 / 10 < c
  lt_three_halves : ∀ c ∈ C, c < 3 / 2
  one_notMem : (1 : ℝ) ∉ C
  start : D.w j ∈ cellRegion D φ 0
  square : ∀ x : ℝ, x ∉ C → (∃ c ∈ C, c < x) → (∃ c ∈ C, x < c) →
    Disjoint (cellRegion D φ x) (range D.w) ∧
      Manifold3.IsPolygonRegion univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) 4
        (cellRegion D φ x)
  last : C.Nonempty → Disjoint (cellRegion D φ 2) (range D.w) →
    Manifold3.IsPolygonRegion univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) 2
      (cellRegion D φ 2)
  separated : ∀ x ∈ Ioo (-(11 / 5) : ℝ) 3, ∀ y ∈ Ioo (-(11 / 5) : ℝ) 3, x ∉ C → y ∉ C →
    (∃ c ∈ C, x < c ∧ c < y) → Disjoint (cellRegion D φ x) (range D.w) →
      cellRegion D φ x ≠ cellRegion D φ y

/-- The rectangle of straight finger discs lies in that of sided fingers, above the line. -/
theorem fingerBox_subset : fingerBox ⊆ sidedBox :=
  fun _ hz => ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩

/-- A sided finger is a straight finger disc. -/
theorem IsSidedFinger.isStraightFinger {D : PointedDiagram} {R : Set D.Surface}
    {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k} (h : IsSidedFinger D R φ C j) :
    IsStraightFinger D R φ C where
  finite := h.finite
  isDisc := ⟨isOpen_fingerBox, h.isDisc.contMDiffOn.mono fingerBox_subset,
    h.isDisc.injOn.mono fingerBox_subset, fun z hz => h.isDisc.det_pos z (fingerBox_subset hz)⟩
  avoids := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ((hu | hw) | hR)
    · linarith [h.mem_upper z (fingerBox_subset hz) hu, hz.2.1]
    · exact disjoint_left.1 h.avoids ⟨z, fingerBox_subset hz, rfl⟩ (Or.inl hw)
    · exact disjoint_left.1 h.avoids ⟨z, fingerBox_subset hz, rfl⟩ (Or.inr hR)
  mem_lower z hz := h.mem_lower z (fingerBox_subset hz)
  lt := h.lt
  one_notMem := h.one_notMem
  three_halves_notMem hc := lt_irrefl _ (h.lt_three_halves _ hc)

end FloerAnalysis.BP
