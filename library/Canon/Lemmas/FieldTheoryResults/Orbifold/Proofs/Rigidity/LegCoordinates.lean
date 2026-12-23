/-
The model tetrahedron in coordinates adapted to one leg of its dual graph.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs

/-!
# Coordinates along a leg of the model

In the model tetrahedron the coupon runs rightwards with `x + y` and upwards with the height and
its front is that of growing `x - y`.  For the leg to the face opposite a vertex `j` let `a` and
`b` be `x + y` and the height, both counted positively on the side of the leg, and `τ` the
barycentric coordinate of `j`, which falls to `0` along the leg.  In `(a, b, τ)` all four legs look
alike: the part of the open tetrahedron in the quarter of the leg is given by the inequalities
`0 < τ` and `max a b < 1 - 2 τ` among positive `a`, `b`, and the barycentre of the face is
`(1/3, 1/3, 0)`.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.legPoint j`: the point with given `(a, b, τ)`, a linear motion.
* `FieldTheoryResults.Orbifold.Rigidity.legCoord j`: its inverse.
* `FieldTheoryResults.Orbifold.Rigidity.sheet j`, `FieldTheoryResults.Orbifold.Rigidity.faceFraming j`: the direction
  of the middle sheet and the framing at the face, in these coordinates.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.legPoint_mem_openTetrahedron_iff`: the tetrahedron in coordinates.
* `FieldTheoryResults.Orbifold.Rigidity.legPoint_injective`: the quarters are disjoint.
* `FieldTheoryResults.Orbifold.Rigidity.det3_sheet_faceFraming`, `FieldTheoryResults.Orbifold.Rigidity.det3_sheet_front`:
  the sign with which the framing at the face and the front frame a leg.
-/

open Set RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The side of the front on which the leg to the face opposite a vertex ends. -/
def faceSide : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

/-- The point of the model with the coordinates `w = (a, b, τ)` along the leg `j`. -/
def legPoint (j : Fin 4) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((side j * w.1 + faceSide j * (4 * w.2.2 - 1 + w.1 + w.2.1)) / 2,
    (side j * w.1 - faceSide j * (4 * w.2.2 - 1 + w.1 + w.2.1)) / 2,
    outward (isUpper j) * w.2.1)

/-- The coordinates `(a, b, τ)` of a point of the model along the leg `j`. -/
def legCoord (j : Fin 4) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (side j * (p.1 + p.2.1), outward (isUpper j) * p.2.2, bary p j)

theorem legCoord_legPoint (j : Fin 4) (w : ℝ × ℝ × ℝ) : legCoord j (legPoint j w) = w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [legCoord, legPoint, bary, side, faceSide, isUpper, outward] <;> ring

theorem legPoint_legCoord (j : Fin 4) (p : ℝ × ℝ × ℝ) : legPoint j (legCoord j p) = p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [legCoord, legPoint, bary, side, faceSide, isUpper, outward] <;> ring

theorem bary_legPoint (j : Fin 4) (w : ℝ × ℝ × ℝ) : bary (legPoint j w) j = w.2.2 :=
  congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (legCoord_legPoint j w)

theorem legPoint_right (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    (legPoint j w).1 + (legPoint j w).2.1 = side j * w.1 := by
  simp [legPoint]
  ring

theorem legPoint_height (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    (legPoint j w).2.2 = outward (isUpper j) * w.2.1 :=
  rfl

theorem contDiff_legPoint (j : Fin 4) : ContDiff ℝ ∞ (legPoint j) := by
  unfold legPoint
  fun_prop

theorem contDiff_legCoord (j : Fin 4) : ContDiff ℝ ∞ (legCoord j) := by
  have h : ContDiff ℝ ∞ fun p => bary p j := by fin_cases j <;> simp [bary] <;> fun_prop
  unfold legCoord
  fun_prop

/-- In the quarter of a leg the open tetrahedron is `0 < τ`, `max a b < 1 - 2 τ`. -/
theorem legPoint_mem_openTetrahedron_iff (j : Fin 4) {w : ℝ × ℝ × ℝ} (ha : 0 < w.1)
    (hb : 0 < w.2.1) :
    legPoint j w ∈ openTetrahedron ↔ 0 < w.2.2 ∧ w.1 < 1 - 2 * w.2.2 ∧ w.2.1 < 1 - 2 * w.2.2 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    fin_cases j <;> simp [legPoint, bary, side, faceSide, isUpper, outward] at h0 h1 h2 h3 ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h, h', h''⟩ i
    fin_cases j <;> fin_cases i <;>
      simp [legPoint, bary, side, faceSide, isUpper, outward] <;> linarith

/-- The quarters of different legs are disjoint, and the coordinates along one leg are unique. -/
theorem legPoint_injective {j j' : Fin 4} {w w' : ℝ × ℝ × ℝ} (ha : 0 < w.1) (hb : 0 < w.2.1)
    (ha' : 0 < w'.1) (hb' : 0 < w'.2.1) (h : legPoint j w = legPoint j' w') :
    j = j' ∧ w = w' := by
  suffices hj : j = j' by
    refine ⟨hj, ?_⟩
    rw [← legCoord_legPoint j w, h, hj, legCoord_legPoint]
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1) h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [legPoint_right, legPoint_height] at h1 h2
  fin_cases j <;> fin_cases j' <;> simp [side, isUpper, outward] at h1 h2 ⊢ <;> linarith

/-- The leg of the model ends at the barycentre `(1/3, 1/3, 0)` of its face. -/
theorem legPoint_barycentre (j : Fin 4) : legPoint j (1 / 3, 1 / 3, 0) = leg j 1 := by
  rw [leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_four]
  fin_cases j <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [legPoint, side, faceSide, isUpper, outward, vertex] <;> norm_num)

/-- The direction of the middle sheet at the leg `j`. -/
def sheet : Fin 4 → ℝ × ℝ × ℝ :=
  ![(-2, 4, 0), (4, -2, 0), (4, -2, 0), (-2, 4, 0)]

/-- The framing of the leg `j` at its face. -/
def faceFraming : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (0, 1, 0), (0, -1, 0), (-1, 0, 0)]

/-- Half the difference of the first and the last vertex of a face is the framing at the face. -/
theorem fderiv_legPoint_faceFraming (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    legPoint j (w + faceFraming j) - legPoint j w =
      (2 : ℝ)⁻¹ • (vertex (firstVertex j) - vertex (lastVertex j)) := by
  fin_cases j <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [legPoint, faceFraming, side, faceSide, isUpper, outward, vertex, firstVertex,
      lastVertex] <;> ring)

/-- Along a leg that approaches its face the framing at the face frames it by the sheets. -/
theorem det3_sheet_faceFraming (j : Fin 4) {δ : ℝ × ℝ × ℝ} (h : δ.2.2 < 0) :
    outward (isUpper j) * det3 δ (sheet j) (faceFraming j) < 0 := by
  fin_cases j <;> simp [det3, sheet, faceFraming, isUpper, outward] <;> linarith

/-- The front, as a vector in the coordinates along the leg `j`. -/
theorem legPoint_front (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    legPoint j (w + (0, 0, faceSide j / 4)) - legPoint j w = (1 / 2, -(1 / 2), 0) := by
  fin_cases j <;> (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [legPoint, side, faceSide, isUpper, outward] <;> ring)

/-- The front frames a leg by the sheets when the leg moves away from the middle with
`2 δ_a + δ_b` or `δ_a + 2 δ_b` positive, as its side says. -/
theorem det3_sheet_front (j : Fin 4) (δ : ℝ × ℝ × ℝ) :
    outward (isUpper j) * det3 δ (sheet j) (0, 0, faceSide j / 4) < 0 ↔
      0 < (if side j = 1 then 2 * δ.1 + δ.2.1 else δ.1 + 2 * δ.2.1) := by
  fin_cases j <;> simp [det3, sheet, faceSide, side, isUpper, outward] <;> norm_num <;>
    constructor <;> intro h <;> linarith

end FieldTheoryResults.Orbifold.Rigidity

end
