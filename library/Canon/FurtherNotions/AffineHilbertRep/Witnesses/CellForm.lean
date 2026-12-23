import Canon.FurtherNotions.AffineHilbertRep.Witnesses.Rotation

/-!
# Positive forms on cell modules above loop value two

The oriented model with turns maps the cell modules `W_{t,z}`, `t ≥ 1` and `‖z‖ = 1`, to Hilbert
spaces, and so gives them a positive semidefinite invariant form at each loop value `δ ≥ 2`.

## Main results

* `FurtherNotions.carriesPositiveCellForm_of_two_le`.
-/

namespace FurtherNotions

open AnnularTL AnnularTL.Oriented

variable {n p t : ℕ} {r : ℝ} {z : ℂˣ}

/-- The image of the orientation with all curves running outwards. -/
noncomputable def cellVector (r : ℝ) (z : ℂˣ) (D : Diagram t n) : EuclideanSpace ℂ (Flux t n) :=
  turnedMap r z t D (EuclideanSpace.single default 1)

/-- The operator of a diagram on such an image. -/
theorem turnedMap_cellVector (hr : 0 < r) (ht : 0 < t) (a : Diagram n p) (D : Diagram t n) :
    turnedMap r z t a (cellVector r z D) =
      (loopValue r : ℂ) ^ a.circles D • cellVector r z (a.comp D) :=
  congr($(turnedMap_comp hr ht a D) _)

/-- Turning the inner circle by one point multiplies the image by `z`. -/
theorem cellVector_comp_rotation (hr : 0 < r) (ht : 0 < t) (D : Diagram t n) :
    cellVector r z (D.comp (Diagram.rotation t 1)) = (z : ℂ) • cellVector r z D := by
  have h := turnedMap_cellVector (z := z) hr ht D (Diagram.rotation t 1)
  rw [(Diagram.comp_rotation D 1).2, pow_zero, one_smul] at h
  rw [← h, cellVector, turnedMap_rotation_one ht, map_smul]
  rfl

/-- The image under a diagram in which some curve returns to the inner circle is zero. -/
theorem cellVector_eq_zero {D : Diagram t n} (h : D.throughCount ≠ t) : cellVector r z D = 0 := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  have hM : turnedMatrix r z t D = 0 := by
    ext g f
    have hf := flux_eq_true f
    have h0 : op r D g.1 f.1 = 0 := by
      by_contra hne
      have := (consistent_of_op_ne_zero hne).inward_arc (Sum.inl u)
      rw [hu, hf] at this
      simp [inward] at this
    simp [turnedMatrix, h0]
  show Matrix.toEuclideanLin (turnedMatrix r z t D) _ = 0
  rw [hM, map_zero, LinearMap.zero_apply]

/-- The map from a cell module to the orientations of flux `t`. -/
noncomputable def cellMap (hr : 0 < r) (ht : 0 < t) (z : ℂˣ) (n : ℕ) :
    CellModule t z n →ₗ[ℂ] EuclideanSpace ℂ (Flux t n) :=
  (cellRelations t z n).liftQ
    (Finsupp.linearCombination ℂ fun D : CellDiagram t n => cellVector r z D.diagram) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨-, D, D', hD, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul, hD, cellVector_comp_rotation hr ht, sub_self])

/-- The map on the value of a diagram. -/
theorem cellMap_value (hr : 0 < r) (ht : 0 < t) (D : Diagram t n) :
    cellMap hr ht z n (CellModule.value z D) = cellVector r z D := by
  have hclass : ∀ D : CellDiagram t n,
      cellMap hr ht z n (CellModule.classOf z D) = cellVector r z D.diagram := fun D =>
    (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)
  by_cases h : D.throughCount = t
  · have hl : D.loops = 0 :=
      D.loops_eq_zero ((0 : ℤ), ⟨0, ht⟩) (D.throughCount_eq_iff.1 h _)
    exact (congrArg _ (CellModule.value_coe (z := z) ⟨D, h, hl⟩)).trans (hclass _)
  · rw [CellModule.value, dif_neg h, map_zero, cellVector_eq_zero h]

/-- The map carries the operators of diagrams to those of the model. -/
theorem cellMap_act (hr : 0 < r) (ht : 0 < t) (a : Diagram n p) (v : CellModule t z n) :
    cellMap hr ht z p (CellModule.act (loopValue r) z a v) =
      turnedMap r z t a (cellMap hr ht z n v) := by
  have h : (cellMap hr ht z p).comp (CellModule.act (loopValue r) z a) =
      (turnedMap r z t a).toLinearMap.comp (cellMap hr ht z n) :=
    CellModule.hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← CellModule.value_coe, CellModule.act_value,
        map_smul, cellMap_value, cellMap_value]
      exact (turnedMap_cellVector hr ht a D.diagram).symm
  exact congr($h v)

/-- At every loop value `δ ≥ 2` the cell modules `W_{t,z}` with `t ≥ 1` and `‖z‖ = 1` carry a
positive form. -/
theorem carriesPositiveCellForm_of_two_le {δ : ℝ} (hδ : 2 ≤ δ) (ht : 0 < t) (hz : ‖(z : ℂ)‖ = 1) :
    CarriesPositiveCellForm t z δ := by
  obtain ⟨r, hr, rfl⟩ := exists_loopValue_eq_of_two_le hδ
  refine ⟨fun n => ((innerₛₗ ℂ).comp (cellMap hr ht z n)).compl₂ (cellMap hr ht z n),
    fun n p a v w => ?_, fun n v => ?_, ?_⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, cellMap_act]
    exact inner_turnedMap hz a _ _
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, cellMap_value,
      cellVector, turnedMap_id, ContinuousLinearMap.id_apply]
    simp

end FurtherNotions
