/-
The complex structure in the frame of a representative on the triangle.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fold
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting

/-!
# The complex structure in a frame on the triangle

For a representative on the triangle in a complex manifold the structure `i` read in the frame is
a smooth field of square roots of minus one, conjugate in each chart to `i`.  For a family that
is `i` on the triangle the representative read at the middle corner is smooth, and near each of
the three ends the map stays in the chart of the corner.

## Main results

* `FarFloer.Signs.contDiffOn_triangleStructure`: smoothness.
* `FarFloer.Signs.exists_isOver_corner`: the folded middle corner.
* `FarFloer.Signs.exists_triangle_charts`: the charts at the three ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerDerivative
  cornerRep IsOverTriangle scaleBy halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {p : ℝ × ℝ}

/-- The family is the complex structure `i` at all points of the triangle. -/
def IsComplexFamily (K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ p ∈ triangleStrip, ∀ (q : X) (w : Fin d → ℂ),
    (show Fin d → ℂ from K (stripPoint p) q w) = Complex.I • w

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- For such a family the structure in the frame is that of `i`. -/
theorem IsComplexFamily.frameStructure_eq (hK : IsComplexFamily K) (hp : p ∈ triangleStrip) :
    ContactIndependence.frameStructure r K p = frameStructure r p := by
  ext w : 1
  show r.coframe p (K (stripPoint p) (r.map p) (r.frame p w)) = _
  rw [frameStructure_apply]
  exact congrArg _ (hK p hp _ _)

/-- The frame carries it to `i`. -/
theorem frame_triangleStructure (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip)
    (w : Fin d → ℂ) : r.frame p (frameStructure r p w) = Complex.I • r.frame p w := by
  simpa using DFunLike.congr_fun (hr.2.1 p hp).1 (Complex.I • r.frame p w)

/-- It squares to minus one. -/
theorem triangleStructure_mul_self (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) :
    frameStructure r p * frameStructure r p = -1 := by
  ext w : 1
  show r.coframe p (Complex.I • r.frame p (frameStructure r p w)) = -w
  rw [frame_triangleStructure hr hp, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (hr.2.1 p hp).2 w)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- It is the chart's frame conjugate of `i`. -/
theorem triangleStructure_eq (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) {z : X}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameStructure r p = Ring.inverse (r.frameInChart z p) * FloerAnalysis.Gauge.mulI d *
      r.frameInChart z p := by
  obtain ⟨Tδ, w, ι, φ, hι, hev, -⟩ := exists_window hr hp
  have e : ι p = p := hev.self_of_nhds
  have h := frameStructure_eq (p := p) hι hp.1 (z := z)
    (show r.map (ι p) ∈ _ by rw [e]; exact hz)
  change frameStructure r (ι p) = _ * _ * (chartDeriv z (r.map (ι p)) ∘L r.frame (ι p)) at h
  rw [show (reparam r ι).frameInChart z p = chartDeriv z (r.map (ι p)) ∘L r.frame (ι p) from rfl,
    e] at h
  exact h

/-- A complex linear map moved by the inverse of the chart's frame intertwines `i` with it. -/
theorem triangleStructure_mul_inverse (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) {z : X}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hC : Commute C (FloerAnalysis.Gauge.mulI d)) :
    frameStructure r p * (Ring.inverse (r.frameInChart z p) * C) =
      Ring.inverse (r.frameInChart z p) * C * FloerAnalysis.Gauge.mulI d := by
  have hu := frameInChart_inverse (hr.2.1 p hp) hz
  rw [triangleStructure_eq hr hp hz, mul_assoc _ (r.frameInChart z p),
    ← mul_assoc (r.frameInChart z p), Ring.mul_inverse_cancel _ hu, one_mul, mul_assoc,
    mul_assoc, hC.eq]

/-- An intertwiner read in the chart is complex linear. -/
theorem commute_frameInChart_triangle (hr : IsOverTriangle r K ψ) (hp : p ∈ triangleStrip) {z : X}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : frameStructure r p * A = A * FloerAnalysis.Gauge.mulI d) :
    Commute (r.frameInChart z p * A) (FloerAnalysis.Gauge.mulI d) := by
  have hu := frameInChart_inverse (hr.2.1 p hp) hz
  show r.frameInChart z p * A * FloerAnalysis.Gauge.mulI d =
    FloerAnalysis.Gauge.mulI d * (r.frameInChart z p * A)
  rw [mul_assoc, ← hA, triangleStructure_eq hr hp hz]
  simp only [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- It is smooth on the triangle. -/
theorem contDiffOn_triangleStructure (hr : IsOverTriangle r K ψ) :
    ContDiffOn ℝ ∞ (frameStructure r) triangleStrip := by
  intro p hp
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).source := mem_extChartAt_source _
  obtain ⟨hf, hev⟩ := contDiffWithinAt_triangleFrameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q))
      triangleStrip p :=
    ((hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
      (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p hf)
  refine ((hi.clm_comp contDiffWithinAt_const).clm_comp hf).congr_of_eventuallyEq ?_
    (triangleStructure_eq hr hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact triangleStructure_eq hr hqs hq

/-- For a complex family the fold of the middle corner lies over a class of disks. -/
theorem exists_isOver_corner (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) :
    ∃ φ : WhitneyClass Tβ Tγ y y, (reparam (cornerRep r K) cornerFold).IsOver φ := by
  refine exists_isOver_cornerFold hr ?_
  set D : Set (ℝ × ℝ) := strip ∩ {q | q.2 < 0}
  have hm : MapsTo cornerPoint D triangleStrip := fun q hq => (cornerPoint_mem hq.1 hq.2).1
  have hcp : ContDiffOn ℝ ∞ cornerPoint D := contDiffOn_cornerPoint.mono inter_subset_right
  have hc : ContDiffOn ℝ ∞ (fun q => starRingEnd ℂ (cornerDerivative q)) D :=
    Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.mono inter_subset_right)
  refine (((((Complex.reCLM.contDiff.comp_contDiffOn hc).smul
    (contDiffOn_const (c := ContinuousLinearMap.id ℝ (Fin d → ℂ)))).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hc).smul
      ((contDiffOn_triangleStructure hr).comp hcp hm)))).clm_comp
        (hr.2.2.2.1.comp hcp hm)).congr fun q hq => ?_
  show (scaleBy _ (ContactIndependence.frameStructure r K (cornerPoint q))).comp _ = _
  rw [hK.frameStructure_eq (hm hq)]
  rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Near each of the three ends the map stays in the chart of the corner. -/
theorem exists_triangle_charts (hr : IsOverTriangle r K ψ) :
    ∃ (T ε : ℝ), 0 < T ∧ 0 < ε ∧ ε < 1 / 2 ∧
      (∀ p ∈ triangleStrip, p.2 ≤ -T → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) ∧
      (∀ p ∈ triangleStrip, T ≤ p.2 → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) v).source) ∧
      ∀ p ∈ triangleStrip, ‖p‖ < ε → r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) y).source := by
  obtain ⟨R₁, h₁⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.1
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) x)
  obtain ⟨R₂, h₂⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.1
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) v)
  obtain ⟨R₃, h₃⟩ := exists_map_mem_of_hasEnd hr.2.2.2.2.2.2.2
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) y)
  obtain ⟨ε, hε, hε2, hεc⟩ := exists_cornerCoordinate_lt R₃
  refine ⟨max (max R₁ R₂) 1, ε, lt_max_of_lt_right one_pos, hε, hε2,
    fun p hp ht => h₁ p hp.1 ?_, fun p hp ht => h₂ p hp.1 ?_, fun p hp hn => ?_⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 1]
  · simp only [Units.val_one, Int.cast_one, one_mul]
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 1]
  · have hs : p.1 < 1 / 2 :=
      ((le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)).trans hε2
    have h := h₃ (cornerCoordinate p) (cornerCoordinate_mem hp hs).1 (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith [hεc p hp hn])
    simpa [cornerRep, StripRep.map, cornerPoint_cornerCoordinate hp hs] using h

end FarFloer.Signs
