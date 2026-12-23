/-
The change between the gauges of two framings of the tori along one representative.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ConstantFrames

/-!
# Changes between gauges

Along a representative the gauges of two framings of the tori differ by a change of frame that is
real on the edges.  Where two systems of signs agree through it, the orientations of the operator
for the complex structure that they give in the two gauges are equal.

## Main definitions

* `FarFloer.Signs.gaugeChange`: the change between two gauges.
* `FarFloer.Signs.crossingChange`: the change of the frames at a crossing.

## Main results

* `FarFloer.Signs.isRealChange_gaugeChange`: it is a change of frame with limits at the ends.
* `FarFloer.Signs.gaugeSign_eq_of_hasChangeSign`: equality of the orientations.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {F F' : FramedTori (d := d) Tα Tβ}
  {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y} {k k' : ℤ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The change between two gauges. -/
def gaugeChange (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G p) * G' p

/-- At a crossing, the frame of `F'` read in the frame of `F`. -/
def crossingChange (F F' : FramedTori (d := d) Tα Tβ) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse ((F.frameβ x).restrictScalars ℝ) * (F'.frameβ x).restrictScalars ℝ

/-- The frames are invertible. -/
theorem isUnit_frameβ (hx : x ∈ Tβ) : IsUnit ((F.frameβ x).restrictScalars ℝ) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hx)

/-- The change at a crossing is invertible. -/
theorem isUnit_crossingChange (hx : x ∈ Tβ) : IsUnit (crossingChange F F' x) :=
  (isUnit_frameβ hx).ringInverse.mul (isUnit_frameβ hx)

/-- The change at a crossing is complex linear. -/
theorem commute_crossingChange (hx : x ∈ Tβ) :
    Commute (crossingChange F F' x) (Gauge.mulI d) := by
  have h : ∀ A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      A.restrictScalars ℝ * Gauge.mulI d = Gauge.mulI d * A.restrictScalars ℝ := fun A => by
    ext v : 1
    exact A.map_smul Complex.I v
  exact IndexBridge.commute_ringInverse_mul (isUnit_frameβ hx) (h _) (h _)

variable (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hG' : IsGauge F' r x y k' G')
include hr hG hG'

omit hr in
/-- The change on the edges. -/
theorem gaugeChange_edge (t : ℝ) (v : Fin d → ℂ) :
    F.frameβ (r.map (0, t)) (gaugeChange G G' (0, t) v) = F'.frameβ (r.map (0, t)) v ∧
      F.frameα (r.map (1, t)) (gaugeChange G G' (1, t) v) = F'.frameα (r.map (1, t)) v := by
  have h : ∀ p ∈ strip, G p (gaugeChange G G' p v) = G' p v := fun p hp =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel_left _ _ (hG.isUnit hp)) v
  exact ⟨by rw [← hG.edge_zero, h _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, hG'.edge_zero],
    by rw [← hG.edge_one, h _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, hG'.edge_one]⟩

/-- The limit of the change at an end. -/
theorem endLimit_gaugeChange {z : X} (hz : z ∈ Tβ) {σ : ℤˣ} (he : r.HasEnd z σ) {θ θ' : Fin d → ℝ}
    (h : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ)
    (h' : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G' p))
      (fun s => ((F'.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ' s)) σ) :
    EndLimit (gaugeChange G G') (turnedChange θ θ' (crossingChange F F' z)) σ := by
  have hs : ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (φ : Fin d → ℝ), ContDiffOn ℝ ∞
      (fun s => B.comp (TR.endRotation φ s)) (Icc 0 1) := fun B φ =>
    contDiffOn_const.mul (contDiffOn_rotation φ)
  have hB := isUnit_frameβ (F := F) hz
  obtain ⟨R, l, hR, -⟩ := exists_rep_end hr he
  refine ((((IsGauge.endLimit_frameInChart_mul hr hG he (hs _ θ) h).inverse fun s _ =>
    hB.mul (isUnit_endRotation θ s)).mul
      (IsGauge.endLimit_frameInChart_mul hr hG' he (hs _ θ') h')).congr (T₀ := R)
        fun p hp hT => ?_).congr_limit fun s _ => ?_
  · have hf := frameInChart_inverse (hr.2.1 p hp) (hR p hp hT)
    have e : r.frameInChart z p * G' p = r.frameInChart z p * G p * gaugeChange G G' p := by
      rw [gaugeChange, mul_assoc _ (G p), Ring.mul_inverse_cancel_left _ _ (hG.isUnit hp)]
    rw [e, Ring.inverse_mul_cancel_left _ _ (hf.mul (hG.isUnit hp))]
  · have hu := hB.mul (isUnit_endRotation θ s)
    have e : (F'.frameβ z).restrictScalars ℝ * TR.endRotation θ' s =
        (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s *
          turnedChange θ θ' (crossingChange F F' z) s := by
      have h1 : TR.endRotation θ s * TR.endRotation (-θ) s = 1 := by
        rw [← endRotation_add]
        ext v j
        simp
      rw [turnedChange, crossingChange]
      simp only [mul_assoc]
      rw [← mul_assoc (TR.endRotation θ s), h1, one_mul, Ring.mul_inverse_cancel_left _ _ hB]
    exact ((congrArg _ e).trans (Ring.inverse_mul_cancel_left _ _ hu)).symm

/-- **The change between two gauges** is a change of frame. -/
theorem isRealChange_gaugeChange :
    IsRealChange (gaugeChange G G') (turnedChange (F.angle x) (F'.angle x) (crossingChange F F' x))
      (turnedChange (shiftEnd k (F.angle y)) (shiftEnd k' (F'.angle y))
        (crossingChange F F' y)) := by
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  have hu : ∀ {z : X} (_ : z ∈ Tβ) (θ θ' : Fin d → ℝ) (s : ℝ),
      IsUnit (turnedChange θ θ' (crossingChange F F' z) s) := fun hz θ θ' s =>
    ((isUnit_endRotation _ s).mul (isUnit_crossingChange hz)).mul (isUnit_endRotation _ s)
  refine ⟨(contDiffOn_inverse hG.contDiffOn fun p hp => hG.isUnit hp).mul hG'.contDiffOn,
    fun p hp => (hG.isUnit hp).ringInverse.mul (hG'.isUnit hp), fun p hp =>
    IndexBridge.commute_ringInverse_mul (hG.isUnit hp) (hG.frameStructure_mul hr hp).symm
      (hG'.frameStructure_mul hr hp).symm, ?_,
    endLimit_gaugeChange hr hG hG' hx.2 hr.2.2.2.2.2.1 hG.left hG'.left,
    endLimit_gaugeChange hr hG hG' hy.2 hr.2.2.2.2.2.2 hG.right hG'.right,
    fun s _ => hu hx.2 _ _ s, fun s _ => hu hy.2 _ _ s⟩
  rintro ⟨s, t⟩ hp (rfl | rfl) v hv
  · obtain ⟨w, hw, e⟩ : F'.frameβ (r.map (0, t)) v ∈ F.frameβ (r.map (0, t)) '' realVectors d := by
      rw [F.image_β _ (map_edge_mem hr t).2, ← F'.image_β _ (map_edge_mem hr t).2]
      exact mem_image_of_mem _ hv
    rwa [(F.bijective_β _ (map_edge_mem hr t).2).injective
      ((gaugeChange_edge hG hG' t v).1.trans e.symm)]
  · obtain ⟨w, hw, e⟩ : F'.frameα (r.map (1, t)) v ∈ F.frameα (r.map (1, t)) '' realVectors d := by
      rw [F.image_α _ (map_edge_mem hr t).1, ← F'.image_α _ (map_edge_mem hr t).1]
      exact mem_image_of_mem _ hv
    rwa [(F.bijective_α _ (map_edge_mem hr t).1).injective
      ((gaugeChange_edge hG hG' t v).2.trans e.symm)]

/-- The change carries the one normal form to the other. -/
theorem intertwines_gaugeChange :
    Intertwines (gaugePotential r G') (gaugePotential r G) (gaugeChange G G') := by
  have h := isRealChange_gaugeChange hr hG hG'
  exact intertwines_gaugePotential hG.contDiffOn (fun p hp => hG.isUnit hp)
    (fun p hp => hG.frameStructure_mul hr hp) h.contDiffOn h.isUnit h.commute fun p hp =>
      (Ring.mul_inverse_cancel_left _ _ (hG.isUnit hp)).symm

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hI : IsTamedPath Tα Tβ (complexPath d X))
  (hF : F.ExtendsLocally) {f : StripBorder d}
  (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
    (stripForms d))
include hI hF hf

/-- **Equal orientations.**  Where two systems of signs agree through the change between two gauges,
the signs of a framing read in them are equal. -/
theorem gaugeSign_eq_of_hasChangeSign {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : HasChangeSign (F.angle x) (shiftEnd k (F.angle y)) (F'.angle x)
      (shiftEnd k' (F'.angle y)) (gaugeChange G G') (sgn (F.angle x) (shiftEnd k (F.angle y)))
        (sgn' (F'.angle x) (shiftEnd k' (F'.angle y))) 1) :
    gaugeSign sgn' F' r x y k' G' f = gaugeSign sgn F r x y k G f := by
  have e := h _ _ _ (hG.isPotential hr) (hG'.isPotential hr) (intertwines_gaugeChange hr hG hG')
    (hG.isModelFraming hI hF hr hf)
  rw [one_mul] at e
  rw [gaugeSign, gaugeSign, ← e]
  congr 1
  rw [changeBorder, changeBorder, changeBorder, transport_transport]
  refine changeBorder_congr (G := fun p => G p * gaugeChange G G' p)
    (H := fun p => Ring.inverse (gaugeChange G G' p) * Ring.inverse (G p)) hf.1 hf.2.1
    (fun p hp => (Ring.mul_inverse_cancel_left _ _ (hG.isUnit hp)).symm) fun p hp => ?_
  obtain ⟨u, hu⟩ := hG.isUnit hp
  obtain ⟨v, hv⟩ := hG'.isUnit hp
  beta_reduce
  rw [gaugeChange, ← hu, ← hv, Ring.inverse_unit u, Ring.inverse_unit v, ← Units.val_mul,
    Ring.inverse_unit, ← Units.val_mul]
  congr 1
  group

end FarFloer.Signs

end
