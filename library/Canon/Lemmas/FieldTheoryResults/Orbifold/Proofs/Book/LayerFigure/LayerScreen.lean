/-
The tetrahedra of a layer as linear pictures.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerExponents

/-!
# The screen of a tetrahedron of a layer

In the straight coordinates the model of a tetrahedron of a layer is an affine picture.  It factors
through three coordinates of the model: the depth `D`, the difference `P` of the weights of the
right and the left end, and the weight of the new vertex less a quarter, `W`.  The depth moves the
straight point towards the bottom, `P` across, forwards at a slot and backwards at a gap, and `W`
lowers the height alone.  The coupon of the dual graph has depth zero, and its four legs end at
the left and right of the two weights and straight under and over the middle.

## Main definitions

* `FieldTheoryResults.Orbifold.layerScreen`: the three coordinates.
* `FieldTheoryResults.Orbifold.layerBase`, `layerFrame`: the affine picture.

## Main results

* `FieldTheoryResults.Orbifold.layerCoord_chart_screen`: a chart of a layer in the straight coordinates.
* `FieldTheoryResults.Orbifold.layerFrame_orientation`: the sign of the picture.
* `FieldTheoryResults.Orbifold.layerScreen_square`, `layerScreen_leg_middle`, `layerScreen_leg_end`: the
  piece of the dual graph in the three coordinates.
-/

open Set Function RibbonGraphB DefectTQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position mid peak slitDir Vertex)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-! ### The three coordinates -/

/-- **The screen of the model**: depth, difference of the weights of the ends, and weight of the
new vertex less a quarter, for a pole above (`b`) or below. -/
def layerScreen (b : Bool) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 - p.2.1, (outward b * (p.1 + p.2.1) - p.2.2) / 2,
        (p.1 + p.2.1 + outward b * (p.2.2 - (p.1 - p.2.1))) / 4)
      invFun := fun q => (q.2.2 + outward b * q.2.1 / 2 + (2 + outward b) * q.1 / 4,
        q.2.2 + outward b * q.2.1 / 2 + (outward b - 2) * q.1 / 4,
        2 * outward b * q.2.2 - q.2.1 + q.1 / 2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun t p => by ext <;> simp <;> ring
      left_inv := fun p => by cases b <;> ext <;> simp [outward] <;> ring
      right_inv := fun q => by cases b <;> ext <;> simp [outward] <;> ring }

/-- The values of the screen. -/
theorem layerScreen_apply (b : Bool) (p : ℝ × ℝ × ℝ) :
    layerScreen b p = (p.1 - p.2.1, (outward b * (p.1 + p.2.1) - p.2.2) / 2,
      (p.1 + p.2.1 + outward b * (p.2.2 - (p.1 - p.2.1))) / 4) :=
  rfl

/-- The screen keeps the orientation. -/
theorem det3_layerScreen (b : Bool) :
    det3 (layerScreen b (1, 0, 0)) (layerScreen b (0, 1, 0)) (layerScreen b (0, 0, 1)) = 1 / 2 := by
  cases b <;> norm_num [det3, layerScreen_apply, outward]

/-! ### The affine picture -/

/-- The middle across of the two ends of a triangle of a region. -/
def layerMiddle (x : RegionIndex g) : ℝ :=
  ((leftGap x : ℕ) + 1 + (rightGap x : ℕ)) / 2

/-- Half the step across from the left end to the right end. -/
def layerAcross (x : RegionIndex g) : ℝ :=
  ((rightGap x : ℕ) - ((leftGap x : ℕ) + 1)) / 2 + slitDir.re / 20

/-- The centre of a tetrahedron of a layer in the straight coordinates. -/
def layerBase (x : RegionIndex g) : ℝ × ℝ × ℝ :=
  ((layerMiddle x + mid (g + 2)) / 2, outward (regionAbove x) * peak (g + 2) / 2, 7 / 8)

/-- **The picture of the screen** in the straight coordinates. -/
def layerFrame (x : RegionIndex g) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight
      (outward (regionAbove x) * (layerMiddle x - mid (g + 2)) / 2, -(peak (g + 2) / 2), 0) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (layerAcross x, slitDir.im / 20, 0) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      (0, 0, -(1 / 2))

/-- The values of the picture. -/
theorem layerFrame_apply (x : RegionIndex g) (q : ℝ × ℝ × ℝ) :
    layerFrame x q =
      (q.1 * (outward (regionAbove x) * (layerMiddle x - mid (g + 2)) / 2) +
          q.2.1 * layerAcross x,
        -(q.1 * (peak (g + 2) / 2)) + q.2.1 * (slitDir.im / 20), -(q.2.2 / 2)) := by
  ext <;> (simp [layerFrame]; try ring)

/-- **The combination of the vertices of a tetrahedron of a layer is the picture of the
screen.** -/
theorem sum_bary_layerVertex (x : RegionIndex g) (p : ℝ × ℝ × ℝ) :
    ∑ a, DualModel.bary p a •
        layerVertex x (!regionAbove x) (poleIdx (regionAbove x)) a =
      layerBase x + layerFrame x (layerScreen (regionAbove x) p) := by
  simp only [layerVertex, sum_smul_toSpace, Fin.sum_univ_four, layerFrame_apply, layerBase,
    layerMiddle, layerAcross, layerScreen_apply, regionCorner, predAbove_apply]
  cases regionAbove x <;>
    simp [endCorners, poleIdx, freshPosition, position, slots, DualModel.bary, outward,
      Cell.toSpace, Complex.real_smul] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Forwards across at a slot and backwards at a gap. -/
theorem layerAcross_sign (x : RegionIndex g) : 0 < outward x.isLeft * layerAcross x := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;>
    norm_num [layerAcross, leftGap, rightGap, outward, slitDir]

/-- **The sign of the picture**: against a slot, with a gap. -/
theorem layerFrame_orientation (x : RegionIndex g) :
    outward x.isLeft * det3 (layerFrame x (1, 0, 0)) (layerFrame x (0, 1, 0))
      (layerFrame x (0, 0, 1)) < 0 := by
  simp only [det3, layerFrame_apply, layerAcross, layerMiddle, mid, peak, slitDir]
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · have hk : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    cases b <;> simp [regionAbove, leftGap, rightGap, outward] <;> linarith
  · have hk : ((k : ℕ) : ℝ) ≤ g := by exact_mod_cast Fin.is_le k
    have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    cases b <;> simp [regionAbove, leftGap, rightGap, outward] <;> linarith

/-- The sign of a tetrahedron of a layer is that of its picture, turned over on the lower
sheet. -/
theorem layerPositive_orientation (x : RegionIndex g) (c : Bool) :
    0 < outward c * outward (layerPositive x c) * det3 (layerFrame x (1, 0, 0))
      (layerFrame x (0, 1, 0)) (layerFrame x (0, 0, 1)) := by
  have h := layerFrame_orientation x
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases c <;> simp [layerPositive, outward] at h ⊢ <;>
    linarith

section Chart

variable {N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((modelWithCornersEuclideanHalfSpace (2 + 1)).boundary
      (BordismB.cylinder (atomSurface g).surface).carrier)}
  {t : Fin T.card} {x : RegionIndex g} {c : Bool}
  (hcell : ∀ y, T.cell t y = (doublePattern hδ hK).layerPoint (!regionAbove x)
    (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
include hN hcell

/-- **A tetrahedron of a layer is shown by its screen.** -/
theorem layerCoord_chart_screen {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    layerCoord g N (T.chart t p) =
      layerBase x + layerFrame x (layerScreen (regionAbove x) p) :=
  (layerCoord_chart hδ hK hN hcell hp).trans (sum_bary_layerVertex x p)

end Chart

/-! ### The piece of the dual graph on the screen -/

/-- **The coupon has depth zero.** -/
theorem layerScreen_square (b : Bool) (q : ℝ × ℝ) :
    layerScreen b (DualModel.square q) =
      (0, (outward b * (3 * Real.sqrt 2 / 5 * (q.1 - 1 / 2)) - (q.2 - 1 / 2) / 10) / 2,
        (3 * Real.sqrt 2 / 5 * (q.1 - 1 / 2) + outward b * ((q.2 - 1 / 2) / 10)) / 4) := by
  cases b <;> ext <;> simp [layerScreen_apply, DualModel.square, outward] <;> ring

/-- Near the coupon the legs have depth zero. -/
theorem layerScreen_leg_middle (b : Bool) {j : Fin 4} {t : ℝ}
    (ht : |DualModel.height j t| ≤ 1 / 10) :
    layerScreen b (DualModel.leg j t) =
      (0, (outward b * (DualModel.side j * Real.sqrt 2 / 10) - DualModel.height j t) / 2,
        (DualModel.side j * Real.sqrt 2 / 10 + outward b * DualModel.height j t) / 4) := by
  rw [DualModel.leg, DualModel.turn, DualModel.angle_eq_middle ht,
    DualModel.radius_eq_tenth (ht.trans (by norm_num))]
  cases b <;> ext <;> simp [layerScreen_apply, outward] <;> ring

/-- **The ends of the legs**: at the face without the new vertex below the middle, without the
old one over it, without the left end to the right and without the right end to the left. -/
theorem layerScreen_leg_end (b : Bool) :
    layerScreen b (DualModel.leg (freshPosition (!b) (poleIdx b)) 1) =
        (outward b / 3, 0, -(1 / 4)) ∧
      layerScreen b (DualModel.leg (oldPosition (!b) (poleIdx b)) 1) =
        (outward b / 3, 0, 1 / 12) ∧
      layerScreen b (DualModel.leg (liftPosition (poleIdx b) (leftIdx b)) 1) =
        (-(outward b / 3), 1 / 3, 1 / 12) ∧
      layerScreen b (DualModel.leg (liftPosition (poleIdx b) (rightIdx b)) 1) =
        (-(outward b / 3), -(1 / 3), 1 / 12) := by
  have h : ∀ j, DualModel.leg j 1 =
      ![(0, 1 / 3, -(1 / 3)), (-(1 / 3), 0, 1 / 3), (0, -(1 / 3), -(1 / 3)),
        (1 / 3, 0, 1 / 3)] j := by
    intro j
    rw [DualModel.leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
    fin_cases j <;> simp [DualModel.vertex]
  have hi : ∀ b : Bool, freshPosition (!b) (poleIdx b) = (bif b then 2 else 1) ∧
      oldPosition (!b) (poleIdx b) = (bif b then 3 else 0) ∧
      liftPosition (poleIdx b) (leftIdx b) = (bif b then 0 else 2) ∧
      liftPosition (poleIdx b) (rightIdx b) = (bif b then 1 else 3) := by decide
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hi b
  rw [e₁, e₂, e₃, e₄]
  cases b <;> simp [h, layerScreen_apply, outward] <;> norm_num

end FieldTheoryResults.Orbifold

end
