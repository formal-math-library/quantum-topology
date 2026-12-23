import Canon.HigherFusion.Ribbon.Proofs.ReadingTransfer
import Canon.HigherFusion.Ribbon.Proofs.RescaledEnds

/-!
# Reading a family in a part of the rectangle

A path whose rectangle is the part over `[a, a + r]` of that of another path in the first
direction reads a family squeezed into that part: the sets agree there, the framings up to
tangents and the tangent fields up to positive factors, which are the factor of the part at rests.

## Main definitions

* `HigherFusion.Ribbon.PathChart.part`: the path in a part.
* `HigherFusion.Ribbon.inPart`: the point squeezed into a part.
* `HigherFusion.Ribbon.AgreesInPart`: two families with the same curves and rows in a part.

## Main results

* `HigherFusion.Ribbon.AgreesInPart.fields`: the fields in the part.
* `HigherFusion.Ribbon.AgreesInPart.isAlong`: configurations in the part.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' : Fin 3 → ℕ} {l : ℕ}

/-- The path in the part over `[a, a + r]` of the rectangle in the first direction. -/
def PathChart.part (D : PathChart l) (a r : ℝ) : PathChart l where
  level := D.level
  speed := D.speed
  point := D.point
  left j z := if j = 0 then D.left 0 z + a * D.width 0 z else D.left j z
  width j z := if j = 0 then r * D.width 0 z else D.width j z

/-- The point squeezed into the part over `[a, a + r]`. -/
def inPart (a r : ℝ) (x : EuclideanThree) : EuclideanThree :=
  boxScale r 1 x + toBox.symm (a, 0, 0)

/-- The coordinates of a squeezed point. -/
theorem toBox_inPart (a r : ℝ) (x : EuclideanThree) :
    toBox (inPart a r x) = (a + r * (toBox x).1, (toBox x).2.1, height x) := by
  rw [inPart, map_add, toBox_boxScale, toBox.apply_symm_apply]
  simp [toBox_snd_snd]
  ring

/-- Squeezing keeps heights. -/
theorem height_inPart (a r : ℝ) (x : EuclideanThree) : height (inPart a r x) = height x := by
  rw [← toBox_snd_snd, toBox_inPart]

/-- Scaling the first coordinate is scaling by the vector `(r, 1, 1)`. -/
theorem scaleCoords_part (r : ℝ) (x : EuclideanThree) :
    scaleCoords ![r, 1, 1] x = boxScale r 1 x := by
  refine toBox.injective ?_
  rw [toBox_boxScale]
  have e : ∀ y : EuclideanThree, toBox y = (y 0, y 1, y 2) := fun _ => rfl
  simp [e, scaleCoords_apply]

/-- The coordinates and factors in a part. -/
theorem part_coords (D : PathChart l) (a r : ℝ) (x : EuclideanThree) (u : ℝ) :
    boxTotal (D.part a r) (x, u) = boxTotal D (inPart a r x, u) ∧
      ∀ i, pathFactor (D.part a r) (x, u) i = ![r, 1, 1] i * pathFactor D (inPart a r x, u) i := by
  have e : ∀ y : EuclideanThree, toBox y = (y 0, y 1, y 2) := fun _ => rfl
  obtain ⟨e0, e1, e2⟩ : inPart a r x 0 = a + r * x 0 ∧ inPart a r x 1 = x 1 ∧
      inPart a r x 2 = x 2 := by
    have h := toBox_inPart a r x
    rw [e, e, ← toBox_snd_snd, e] at h
    simpa [Prod.ext_iff] using h
  have hp : paramHeight (inPart a r x, u) = paramHeight (x, u) := by
    simp [paramHeight_apply, e2]
  refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_), fun i => ?_⟩
  · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [boxTotal, boxCoord, PathChart.part, hp, e0, e1]
    ring
  · simp [boxTotal, PathChart.part, hp]
  · obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [pathFactor, PathChart.part, hp]

/-- Where the height waits the framing is horizontal. -/
theorem height_readFraming {σ : OrientedTangSimplex k l} {D : PathChart l}
    {y : EuclideanThree × ℝ} (h : D.speed (paramHeight y) = 0) :
    height (readFraming σ D y) = 0 := by
  have h2 : ∀ j, chartRow D (tangleRows σ) y j 2 = 0 := fun j => by simp [chartRow, pathFactor, h]
  show (rowFraming D (tangleRows σ) y) 2 = 0
  simp [rowFraming, cross_apply, h2]

/-- The families `σ` and `τ` have the same curves, with the same rows, in the part over
`(a, a + r)`, and `τ` can be read along the part. -/
structure AgreesInPart (σ : OrientedTangSimplex k l) (τ : OrientedTangSimplex k' l)
    (D : PathChart l) (a r : ℝ) : Prop where
  pos : 0 < r
  chart : IsPathChart σ.I D
  chart' : IsPathChart τ.I D
  part : IsPathChart τ.I (D.part a r)
  mem : ∀ w : EuclideanThree × ℝ, (toBox w.1).1 ∈ Ioo a (a + r) →
    (w ∈ chartFamily D τ.M ↔ w ∈ chartFamily D σ.M)
  rows : ∀ w ∈ chartFamily D σ.M, (toBox w.1).1 ∈ Ioo a (a + r) →
    chartRow D (tangleRows τ) w = chartRow D (tangleRows σ) w

namespace AgreesInPart

variable {σ : OrientedTangSimplex k l} {τ : OrientedTangSimplex k' l} {D : PathChart l}
  {a r : ℝ} (h : AgreesInPart σ τ D a r)
include h

/-- The curves in the part. -/
theorem mem_iff (x : EuclideanThree) (u : ℝ) :
    (x, u) ∈ chartFamily (D.part a r) τ.M ↔
      (inPart a r x, u) ∈ chartFamily D σ.M ∧ (toBox x).1 ∈ Ioo (0 : ℝ) 1 := by
  have hin : (toBox x).1 ∈ Ioo (0 : ℝ) 1 ↔ (toBox (inPart a r x)).1 ∈ Ioo a (a + r) := by
    rw [toBox_inPart]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [h.pos]
  have hτ : (x, u) ∈ chartFamily (D.part a r) τ.M ↔ (inPart a r x, u) ∈ chartFamily D τ.M := by
    simp only [chartFamily, mem_ofPred_eq, (part_coords D a r x u).1, height_inPart]
  constructor
  · intro hx
    have hb := (h.part.inside rfl hx).1
    exact ⟨(h.mem _ (hin.1 hb)).1 (hτ.1 hx), hb⟩
  · rintro ⟨hx, hb⟩
    exact hτ.2 ((h.mem _ (hin.1 hb)).2 hx)

/-- **The fields in the part**: the tangents agree up to positive factors, the factor of the part
at vertical tangents where the height waits, and the framings up to tangents. -/
theorem fields {x : EuclideanThree} {u : ℝ} (hx : (x, u) ∈ chartFamily (D.part a r) τ.M) :
    (∃ c : ℝ, 0 < c ∧ readTangent σ D (inPart a r x, u) =
        c • boxScale r 1 (readTangent τ (D.part a r) (x, u))) ∧
      (∃ s : ℝ, readFraming σ D (inPart a r x, u) =
        boxScale r 1 (readFraming τ (D.part a r) (x, u)) +
          s • boxScale r 1 (readTangent τ (D.part a r) (x, u))) ∧
      ∀ t : ℝ, readTangent τ (D.part a r) (x, u) = t • toBox.symm (0, 0, 1) →
        readTangent σ D (inPart a r x, u) = r • t • toBox.symm (0, 0, 1) := by
  obtain ⟨hz, hb⟩ := (h.mem_iff x u).1 hx
  set z : EuclideanThree × ℝ := (inPart a r x, u)
  have hU : (toBox z.1).1 ∈ Ioo a (a + r) := by
    simp only [z, toBox_inPart]
    constructor <;> nlinarith [h.pos, hb.1, hb.2]
  have hzτ : z ∈ chartFamily D τ.M := (h.mem z hU).2 hz
  have hr := isNormalRows_tangleRows σ
  have hr' := isNormalRows_tangleRows τ
  have hrow := h.rows z hz hU
  have hcov : rowCovector D (tangleRows τ) z = rowCovector D (tangleRows σ) z := by
    simp only [rowCovector, hrow]
  obtain ⟨ht, h1⟩ := (h.chart'.isCurveFamily rfl).unitTangent_spec
    (hr'.orientsFibres h.chart' rfl) hzτ
  have hopen : IsOpen {w : EuclideanThree × ℝ | (toBox w.1).1 ∈ Ioo a (a + r)} :=
    isOpen_Ioo.preimage (continuous_fst.comp (toBox.continuous.comp continuous_fst))
  have ev : readTangent τ D z = readTangent σ D z :=
    (h.chart.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres h.chart rfl) hz
      (fun c F hF => ht c F (hF.congr_inter hopen hU (Set.ext fun w =>
        and_congr_left fun hw => (h.mem w hw).symm))) (hcov ▸ h1)
  have eν : readFraming τ D z = readFraming σ D z := by
    simp only [readFraming, rowFraming, hrow]
  have ha : ∀ i, 0 < (![r, 1, 1] : Fin 3 → ℝ) i := fun i => by
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
      simp [h.pos]
  have hT : ∀ (y : EuclideanThree) (w : ℝ), height y ∈ (univ : Set ℝ) →
      boxTotal (D.part a r) (y, w) =
        boxTotal D (scaleCoords ![r, 1, 1] y + toBox.symm (a, 0, 0), id w) := fun y w _ => by
    rw [scaleCoords_part]
    exact (part_coords D a r y w).1
  have hF : ∀ (y : EuclideanThree) (w : ℝ), height y ∈ (univ : Set ℝ) → ∀ i,
      pathFactor (D.part a r) (y, w) i = (![r, 1, 1] : Fin 3 → ℝ) i *
        pathFactor D (scaleCoords ![r, 1, 1] y + toBox.symm (a, 0, 0), id w) i := fun y w _ => by
    rw [scaleCoords_part]
    exact (part_coords D a r y w).2
  obtain ⟨⟨c, hc, hv⟩, s, hs⟩ := hr'.exists_change h.chart' h.part rfl ha
    (toBox.symm (a, 0, 0)) isOpen_univ hT hF (mem_univ (height x)) hx
    (by rw [scaleCoords_part]; exact hzτ)
  simp only [scaleCoords_part, id_eq] at hv hs
  rw [show boxScale r 1 x + toBox.symm (a, 0, 0) = inPart a r x from rfl] at hv hs
  change _ = c • readTangent τ D z at hv
  change _ = readFraming τ D z + s • readTangent τ D z at hs
  rw [ev] at hv hs
  rw [eν] at hs
  have hvz : readTangent σ D z = c⁻¹ • boxScale r 1 (readTangent τ (D.part a r) (x, u)) := by
    rw [show boxScale r 1 (readTangent τ (D.part a r) (x, u)) = _ from hv, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨⟨c⁻¹, inv_pos.2 hc, hvz⟩, ⟨-(s * c⁻¹), ?_⟩, fun t e => ?_⟩
  · rw [show boxScale r 1 (readFraming τ (D.part a r) (x, u)) = _ from hs,
      show boxScale r 1 (readTangent τ (D.part a r) (x, u)) = _ from hv, smul_smul,
      neg_mul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    module
  · have hpos' := ((h.part.isCurveFamily rfl).unitTangent_spec
      (hr'.orientsFibres h.part rfl) hx).2
    have hσ := ((h.chart.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres h.chart rfl) hz).2
    change rowCovector (D.part a r) (tangleRows τ) (x, u) (readTangent τ (D.part a r) (x, u)) = 1
      at hpos'
    change rowCovector D (tangleRows σ) z (readTangent σ D z) = 1 at hσ
    have hscale : boxScale r 1 (toBox.symm (0, 0, 1)) = toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
      toBox.injective (by simp [toBox_boxScale])
    rw [e, map_smul, hscale] at hvz
    rw [hvz, map_smul, map_smul] at hσ
    rw [e, map_smul] at hpos'
    have hC : rowCovector (D.part a r) (tangleRows τ) (x, u) (toBox.symm (0, 0, 1)) =
        r * rowCovector D (tangleRows σ) z (toBox.symm (0, 0, 1)) := by
      rw [← hcov]
      have hrow' : ∀ j i, chartRow (D.part a r) (tangleRows τ) (x, u) j i =
          (![r, 1, 1] : Fin 3 → ℝ) i * chartRow D (tangleRows τ) z j i := fun j i => by
        simp only [chartRow, (part_coords D a r x u).1, (part_coords D a r x u).2 i]
        ring
      simp only [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, cross_apply, hrow']
      simp [toBox]
      ring
    simp only [smul_eq_mul] at hσ hpos'
    rw [hC] at hpos'
    have hne : t * rowCovector D (tangleRows σ) z (toBox.symm (0, 0, 1)) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hσ
      exact zero_ne_one hσ
    have hcr : c⁻¹ = r := mul_right_cancel₀ hne (by linear_combination hσ - hpos')
    rw [hvz, hcr]

/-- **Configurations in the part**: where the height waits and the part has vertical lines over
`P`, so has the family over the squeezed points, with the first coordinate of the framings and
the speeds multiplied by the factor of the part. -/
theorem isAlong {m : ℕ} {P : PointConfig m} {J : Set ℝ}
    (hP : P.IsAlong J (chartFamily (D.part a r) τ.M) (readTangent τ (D.part a r))
      (readFraming τ (D.part a r))) {x : EuclideanThree} {u : ℝ} (hh : height x ∈ J) :
    ((inPart a r x, u) ∈ chartFamily D σ.M ∧ (toBox x).1 ∈ Ioo (0 : ℝ) 1 ↔
      ∃ i, x = P.above i (height x)) ∧
    (D.speed (u, height x) = 0 → ∀ i, x = P.above i (height x) →
      readTangent σ D (inPart a r x, u) = (r * P.speed i) • toBox.symm (0, 0, 1) ∧
        readFraming σ D (inPart a r x, u) = toBox.symm (r * (P.frame i).1, (P.frame i).2, 0)) := by
  refine ⟨(h.mem_iff x u).symm.trans (hP.1 (x, u) hh), fun h0 i hi => ?_⟩
  have hx : (x, u) ∈ chartFamily (D.part a r) τ.M := (hP.1 (x, u) hh).2 ⟨i, hi⟩
  obtain ⟨e1, e2⟩ := hP.2 (x, u) hx hh i hi
  obtain ⟨-, ⟨s, hs⟩, ht⟩ := h.fields hx
  have ev := ht _ e1
  rw [smul_smul] at ev
  refine ⟨ev, ?_⟩
  have hb : boxScale r 1 (toBox.symm ((P.frame i).1, (P.frame i).2, (0 : ℝ))) =
      toBox.symm (r * (P.frame i).1, (P.frame i).2, 0) :=
    toBox.injective (by simp [toBox_boxScale])
  have hb' : boxScale r 1 (toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
      toBox.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    toBox.injective (by simp [toBox_boxScale])
  rw [e1, e2, map_smul, hb, hb', smul_smul] at hs
  have hwait := height_readFraming (σ := σ) (D := D) (y := (inPart a r x, u)) (by
    show D.speed (u, height (inPart a r x)) = 0
    rw [height_inPart]
    exact h0)
  rw [show s * P.speed i = 0 from ?_, zero_smul, add_zero] at hs
  · exact hs
  · have := congrArg height hs
    rw [hwait, map_add, map_smul, ← toBox_snd_snd, ← toBox_snd_snd, toBox.apply_symm_apply,
      toBox.apply_symm_apply] at this
    simpa using this.symm

end AgreesInPart

end HigherFusion.Ribbon

end
