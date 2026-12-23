import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt

/-!
# Shears of framed bordisms with walls along the height

A multiple of the vector before the last one may be added to each of the others and the vector
itself rescaled.  When nothing is added to the last vector this keeps framed bordisms with walls,
and it is invertible.

## Main definitions

* `CobordismProgram.Walls.heightShearVec γ c w`: the sheared frame.
* `CobordismProgram.Walls.heightShear γ c`: the shear of framed bordisms with walls.

## Main results

* `CobordismProgram.Walls.isIso_heightShear`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ} (γ : Fin (k + 1 + 1) → ℝ) (c : ℝ)

/-- Multiples of the vector before the last one added to the others, that one rescaled. -/
def heightShearVec (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) (i : Fin (k + 1 + 1)) :
    Ambient (k + 1 + 1) :=
  if i = heightIndex k then c • w (heightIndex k) else w i + γ i • w (heightIndex k)

/-- The rescaled vector. -/
theorem heightShearVec_height (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) :
    heightShearVec γ c w (heightIndex k) = c • w (heightIndex k) :=
  if_pos rfl

/-- The other vectors. -/
theorem heightShearVec_of_ne (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) {i : Fin (k + 1 + 1)}
    (h : i ≠ heightIndex k) : heightShearVec γ c w i = w i + γ i • w (heightIndex k) :=
  if_neg h

/-- Shears compose. -/
theorem heightShearVec_heightShearVec (γ' : Fin (k + 1 + 1) → ℝ) (c' : ℝ) (hcc : c' * c = 1)
    (hγ : ∀ i, γ i + γ' i * c = 0) (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) :
    heightShearVec γ' c' (heightShearVec γ c w) = w := by
  funext i
  rcases eq_or_ne i (heightIndex k) with rfl | h
  · rw [heightShearVec_height, heightShearVec_height, smul_smul, hcc, one_smul]
  · rw [heightShearVec_of_ne _ _ _ h, heightShearVec_of_ne _ _ _ h, heightShearVec_height,
      smul_smul, add_assoc (w i), ← add_smul, hγ, zero_smul, add_zero]

/-- The shear by the other multiples undoes a shear. -/
theorem heightShearVec_inv (hc : c ≠ 0) (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) :
    heightShearVec (fun i ↦ -γ i * c⁻¹) c⁻¹ (heightShearVec γ c w) = w :=
  heightShearVec_heightShearVec _ _ _ _ (inv_mul_cancel₀ hc)
    (fun i ↦ by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel]) w

/-- The shear as a map of places and values of framed bordisms with walls. -/
def heightShearMap :
    C({z : Ambient (k + 1 + 1) × (frameType (k + 1 + 1) (k + 1 + 1)).Value // framePlace z},
      (frameType (k + 1 + 1) (k + 1 + 1)).Value) :=
  ⟨fun z ↦ heightShearVec γ c z.1.2, by
    have hw : ∀ i, Continuous fun z :
        {z : Ambient (k + 1 + 1) × (frameType (k + 1 + 1) (k + 1 + 1)).Value // framePlace z} ↦
          z.1.2 i :=
      fun i ↦ (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    refine continuous_pi fun i ↦ ?_
    simp only [heightShearVec]
    split_ifs with h
    · exact (hw _).const_smul c
    · exact (hw i).add ((hw _).const_smul (γ i))⟩

variable (hc : c ≠ 0)

include hc in
/-- Sheared frames are frames. -/
theorem isPlaceMap_heightShearMap : IsPlaceMap (heightShearMap γ c) := by
  intro W z _ hd hz
  let w : Fin (k + 1 + 1) → Ambient (k + 1 + 1) := z.1.2
  have hmem : ∀ i, heightShearVec γ c w i ∈ W := fun i ↦ by
    rcases eq_or_ne i (heightIndex k) with rfl | h
    · rw [heightShearVec_height]
      exact W.smul_mem _ (hz.2 _)
    · rw [heightShearVec_of_ne _ _ _ h]
      exact W.add_mem (hz.2 _) (W.smul_mem _ (hz.2 _))
  change LinearIndependent ℝ (heightShearVec γ c w) ∧ ∀ i, heightShearVec γ c w i ∈ W
  refine ⟨linearIndependent_iff_card_eq_finrank_span.2 ?_, hmem⟩
  have hle : Submodule.span ℝ (range w) ≤
      Submodule.span ℝ (range (heightShearVec γ c w)) := by
    refine Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ?_)
    rw [← congrFun (heightShearVec_inv γ c hc w) i]
    rcases eq_or_ne i (heightIndex k) with rfl | h
    · rw [heightShearVec_height]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
    · rw [heightShearVec_of_ne _ _ _ h]
      exact Submodule.add_mem _ (Submodule.subset_span (mem_range_self i))
        (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))
  have hge : Submodule.span ℝ (range (heightShearVec γ c w)) ≤ W :=
    Submodule.span_le.2 (range_subset_iff.2 hmem)
  have hW := CobordismGeneral.Values.span_eq_of_frame hd hz
  rw [Set.finrank, le_antisymm hge (hW.ge.trans hle), hd, Fintype.card_fin]

variable (hγ : γ (Fin.last (k + 1)) = 0)

include hγ in
/-- The last vector stays. -/
theorem framePlace_heightShearMap
    (z : {z : Ambient (k + 1 + 1) × (frameType (k + 1 + 1) (k + 1 + 1)).Value // framePlace z}) :
    framePlace (withPlace (heightShearMap γ c) z) := fun h0 ↦ by
  refine (z.2 h0).trans_eq ?_
  let w : Fin (k + 1 + 1) → Ambient (k + 1 + 1) := z.1.2
  have e : heightShearVec γ c w (Fin.last (k + 1)) = w (Fin.last (k + 1)) := by
    rw [heightShearVec_of_ne _ _ _ (Fin.castSucc_ne_last _).symm, hγ, zero_smul, add_zero]
  exact (congrArg (fun v : Ambient (k + 1 + 1) ↦ v.1 0) e).symm

/-- **The shear of framed bordisms with walls.** -/
def heightShear : (wallFrames (k + 1)).toDiagram ⟶ (wallFrames (k + 1)).toDiagram :=
  placeMap isShapeProperty_isTransverse (heightShearMap γ c) (isPlaceMap_heightShearMap γ c hc)
    (framePlace_heightShearMap γ c hγ)

/-- Shears undo each other. -/
theorem heightShear_comp (γ' : Fin (k + 1 + 1) → ℝ) (c' : ℝ) (hc' : c' ≠ 0)
    (hγ' : γ' (Fin.last (k + 1)) = 0) (hcc : c' * c = 1) (h : ∀ i, γ i + γ' i * c = 0) :
    heightShear γ c hc hγ ≫ heightShear γ' c' hc' hγ' = 𝟙 _ := by
  ext d L z
  refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
  · rfl
  exact heightShearVec_heightShearVec γ c γ' c' hcc h _

/-- **A shear is invertible.** -/
theorem isIso_heightShear : IsIso (heightShear γ c hc hγ) :=
  ⟨heightShear (fun i ↦ -γ i * c⁻¹) c⁻¹ (inv_ne_zero hc) (by simp [hγ]),
    heightShear_comp γ c hc hγ _ _ _ _ (inv_mul_cancel₀ hc) fun i ↦ by
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel],
    heightShear_comp _ _ _ _ _ _ _ _ (mul_inv_cancel₀ hc) fun i ↦ by ring⟩

end CobordismProgram.Walls
