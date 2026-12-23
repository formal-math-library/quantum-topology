import Canon.Lemmas.CobordismLow.Pullback.Surface

/-!
# Framed 1-bordisms run backwards

A framed 1-bordism which is a sheet near its ends, run backwards in time, is a framed 1-bordism in
the other direction, once its framing is turned by half a turn. The half turn goes either way
around, and after one of them the other one leads back to the 1-bordism.

## Main definitions

* `CobordismLow.FramedBordism.backwards`: the 1-bordism run backwards.
* `CobordismLow.FramedBordism.rightDual`, `CobordismLow.FramedBordism.leftDual`: with its framing
  turned backwards and forwards.

## Main results

* `CobordismLow.FramedBordism.rightDual_leftDual`: each is undone by the other.
* `CobordismLow.FramedBordism.exists_isCollared`: a 1-bordism of positive length is a sheet near
  its ends, up to a common distance.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ ℓ θ : ℝ}

/-- The slope of the time run backwards. -/
theorem planeSlope_sub_snd (ℓ : ℝ) (x : ℝ × ℝ) :
    planeSlope (fun x ↦ ℓ - x.2) x = -Complex.I := by
  have h : HasFDerivAt (fun x : ℝ × ℝ ↦ ℓ - x.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd.const_sub ℓ
  rw [planeSlope, h.fderiv]
  apply Complex.ext <;> simp

/-- The time run backwards is a regular function. -/
theorem isRegular_sub_snd : IsRegular δ ℓ fun x ↦ ℓ - x.2 where
  contDiff := contDiff_const.sub contDiff_snd
  slope_mem x _ := by
    rw [planeSlope_sub_snd]
    exact Or.inr (by simp)

/-- The field of bases of the plane which is standard near the ends of the interval and turned by
the angle `θ` away from them. -/
def turnFrame (δ ℓ θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  turn (↑(θ * plateau δ (2 * δ) (ℓ - 2 * δ) (ℓ - δ) (ℓ - x.2)) * Complex.I)

/-- For half a turn the field fits to the time run backwards. -/
theorem isPlaneFraming_turnFrame (hδ : 0 < δ) (hθ : Real.cos θ = -1) :
    IsPlaneFraming δ ℓ (fun x ↦ ℓ - x.2) (turnFrame δ ℓ θ) where
  contDiff := contDiff_const.sub contDiff_snd
  contDiff_frame := contDiff_turn.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_plateau.comp (contDiff_const.sub contDiff_snd)))).mul contDiff_const)
  injective _ := injective_turn _
  fderiv_eq x hx v := by
    have h : HasFDerivAt (fun x : ℝ × ℝ ↦ ℓ - x.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      hasFDerivAt_snd.const_sub ℓ
    have hs : Real.sin θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hθ] at this
      nlinarith
    rw [h.fderiv, turnFrame, plateau_eq_one (by linarith) (by linarith) hx, turn_apply]
    simp [hs, hθ]

/-- The field is standard near the ends of the interval. -/
theorem turnFrame_eq_id (hδ : 0 < δ) {x : ℝ × ℝ} (hx : ℓ - x.2 ∉ Ioo δ (ℓ - δ)) :
    turnFrame δ ℓ θ x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [turnFrame, plateau_eq_zero (by linarith) (by linarith) hx]
  simp

/-- Opposite turns, one of them read at the time run backwards, cancel. -/
theorem turnFrame_turnFrame (δ ℓ θ s t : ℝ) (v : ℝ × ℝ) :
    turnFrame δ ℓ (-θ) (s, t) (turnFrame δ ℓ θ (s, ℓ - t) v) = v := by
  have h : plateau δ (2 * δ) (ℓ - 2 * δ) (ℓ - δ) (ℓ - (ℓ - t)) =
      plateau δ (2 * δ) (ℓ - 2 * δ) (ℓ - δ) (ℓ - t) := by
    rw [plateau, plateau, mul_comm]
    congr 2 <;> ring
  rw [turnFrame, turnFrame, h]
  convert turn_turn_neg (-θ * plateau δ (2 * δ) (ℓ - 2 * δ) (ℓ - δ) (ℓ - t)) v using 5
  push_cast
  ring

namespace FramedBordism

/-- Run backwards, a 1-bordism begins with the sheet of its target. -/
theorem agreeOn_pull_turnFrame_before (hM : M.IsCollared δ) (hθ : Real.cos θ = -1) :
    AgreeOn (beforeTime δ) (M.pull hM (isPlaneFraming_turnFrame hM.pos hθ))
      Y.sheet := fun q hq ↦ by
  have hq' : q.2.1 < δ := hq
  have h := hM.agreeOn_after (overValue (fun x ↦ M.length - x.2) q)
    (show M.length - δ < M.length - q.2.1 by linarith)
  refine ⟨h.1, funext fun i ↦ ?_⟩
  change planeLinear (turnFrame δ M.length θ (heightTime q)) _ = _
  rw [turnFrame_eq_id hM.pos (show M.length - q.2.1 ∉ _ from fun h' ↦ by linarith [h'.2]),
    planeLinear_id, h.2]
  rfl

/-- Run backwards, a 1-bordism ends with the sheet of its source. -/
theorem agreeOn_pull_turnFrame_after (hM : M.IsCollared δ) (hθ : Real.cos θ = -1) :
    AgreeOn (afterTime (M.length - δ)) (M.pull hM (isPlaneFraming_turnFrame hM.pos hθ))
      X.sheet := fun q hq ↦ by
  have hq' : M.length - δ < q.2.1 := hq
  have h := hM.agreeOn_before (overValue (fun x ↦ M.length - x.2) q)
    (show M.length - q.2.1 < δ by linarith)
  refine ⟨h.1, funext fun i ↦ ?_⟩
  change planeLinear (turnFrame δ M.length θ (heightTime q)) _ = _
  rw [turnFrame_eq_id hM.pos (show M.length - q.2.1 ∉ _ from fun h' ↦ by linarith [h'.1]),
    planeLinear_id, h.2]
  rfl

/-- The 1-bordism run backwards, with its framing turned by half a turn. -/
def backwards (M : FramedBordism X Y) (hM : M.IsCollared δ) (hθ : Real.cos θ = -1) :
    FramedBordism Y X where
  length := M.length
  toSurface := M.pull hM (isPlaneFraming_turnFrame hM.pos hθ)
  length_nonneg := M.length_nonneg
  isHeightInvariant a := by
    refine FramedSurface.ext (Set.ext fun q ↦ ?_) (funext fun q ↦ funext fun i ↦ ?_)
    · change overValue _ (q - (a, (0, 0))) ∈ M.toSurface.carrier ↔
        overValue _ q ∈ M.toSurface.carrier
      simp [overValue, heightTime]
    · change planeLinear (turnFrame _ _ _ (heightTime (q - (a, (0, 0)))))
        (M.toSurface.frame (overValue _ (q - (a, (0, 0)))) i) = planeLinear _ _
      simp [overValue, heightTime, turnFrame]
  isCompact_slab := isCompact_pull_inter hM _ (isCompact_singleton.prod isCompact_Icc)
  exists_collar := ⟨δ, hM.pos, agreeOn_pull_turnFrame_before hM hθ,
    agreeOn_pull_turnFrame_after hM hθ⟩

/-- The 1-bordism run backwards is a sheet near its ends as well. -/
theorem IsCollared.backwards (hM : M.IsCollared δ) (hθ : Real.cos θ = -1) :
    (M.backwards hM hθ).IsCollared δ where
  pos := hM.pos
  le_length := hM.le_length
  agreeOn_before := agreeOn_pull_turnFrame_before hM hθ
  agreeOn_after := agreeOn_pull_turnFrame_after hM hθ
  mem_before q (hq : q.2.1 < 3 * δ) := hM.mem_after (overValue (fun x ↦ M.length - x.2) q)
    (show M.length - 3 * δ < M.length - q.2.1 by linarith)
  mem_after q (hq : M.length - 3 * δ < q.2.1) :=
    hM.mem_before (overValue (fun x ↦ M.length - x.2) q)
      (show M.length - q.2.1 < 3 * δ by linarith)

/-- Turned half a turn one way and then the other way around, run backwards twice, a 1-bordism is
what it was. -/
theorem backwards_backwards (hM : M.IsCollared δ) (hθ : Real.cos θ = -1)
    (hθ' : Real.cos (-θ) = -1) (h : (M.backwards hM hθ).IsCollared δ) :
    (M.backwards hM hθ).backwards h hθ' = M := by
  have hv : ∀ q : SurfaceSpace, overValue (fun x ↦ M.length - x.2)
      (overValue (fun x ↦ M.length - x.2) q) = (0, q.2) := fun q ↦
    Prod.ext rfl (Prod.ext (sub_sub_cancel _ _) rfl)
  refine FramedBordism.ext rfl (FramedSurface.ext (Set.ext fun q ↦ ?_)
    (funext fun q ↦ funext fun i ↦ ?_))
  · rw [M.mem_carrier_iff_zero, ← hv]
    rfl
  · rw [M.isHeightInvariant.frame_eq 0 q, ← hv]
    have h := turnFrame_turnFrame δ M.length θ q.1 q.2.1 (heightTime (M.toSurface.frame
      (overValue (fun x ↦ M.length - x.2) (overValue (fun x ↦ M.length - x.2) q)) i))
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)

/-- The slope of the time run backwards turns the framing backwards by half a turn. -/
theorem along_sub_snd (hM : M.IsCollared δ) : M.along hM isRegular_sub_snd =
    (M.backwards hM (θ := -Real.pi) (by simp)).toSurface := by
  refine FramedSurface.ext rfl (funext fun q ↦ funext fun i ↦ ?_)
  have h : slopeFrame δ M.length (fun x ↦ M.length - x.2) (heightTime q) =
      turnFrame δ M.length (-Real.pi) (heightTime q) := by
    rw [slopeFrame, slopeTurn, turnFrame, planeSlope_sub_snd, Complex.log_neg_I, Complex.log_I]
    congr 1
    push_cast
    ring
  exact congrArg (fun L ↦ planeLinear L (M.toSurface.frame _ i)) h

/-- The 1-bordism turned around, with its framing turned backwards by half a turn. -/
def rightDual (M : FramedBordism X Y) (hM : M.IsCollared δ) : FramedBordism Y X where
  length := M.length
  toSurface := M.along hM isRegular_sub_snd
  length_nonneg := M.length_nonneg
  isHeightInvariant := along_sub_snd hM ▸ isHeightInvariant _
  isCompact_slab := isCompact_pull_inter hM _ (isCompact_singleton.prod isCompact_Icc)
  exists_collar := along_sub_snd hM ▸ exists_collar _

/-- The 1-bordism turned around is the one run backwards. -/
theorem rightDual_eq (hM : M.IsCollared δ) :
    M.rightDual hM = M.backwards hM (θ := -Real.pi) (by simp) :=
  FramedBordism.ext rfl (along_sub_snd hM)

/-- The 1-bordism turned around, with its framing turned forwards by half a turn. -/
def leftDual (M : FramedBordism X Y) (hM : M.IsCollared δ) : FramedBordism Y X :=
  M.backwards hM Real.cos_pi

/-- The right dual of the left dual of a 1-bordism is the 1-bordism. -/
theorem rightDual_leftDual (hM : M.IsCollared δ) (h : (M.leftDual hM).IsCollared δ) :
    (M.leftDual hM).rightDual h = M :=
  (rightDual_eq h).trans (backwards_backwards hM _ _ h)

/-- A 1-bordism of positive length is a sheet near its ends, up to a common distance. -/
theorem exists_isCollared (h : 0 < M.length) : ∃ δ, M.IsCollared δ := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  refine ⟨min (δ / 3) (M.length / 8), lt_min (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · linarith [min_le_right (δ / 3) (M.length / 8)]
  · exact hX.mono fun q (hq : q.2.1 < _) ↦ show q.2.1 < δ by
      linarith [min_le_left (δ / 3) (M.length / 8)]
  · exact hY.mono fun q (hq : M.length - _ < q.2.1) ↦ show M.length - δ < q.2.1 by
      linarith [min_le_left (δ / 3) (M.length / 8)]
  · exact fun q (hq : q.2.1 < _) ↦ (hX q (show q.2.1 < δ by
      linarith [min_le_left (δ / 3) (M.length / 8)])).1
  · exact fun q (hq : M.length - _ < q.2.1) ↦ (hY q (show M.length - δ < q.2.1 by
      linarith [min_le_left (δ / 3) (M.length / 8)])).1

end FramedBordism

end CobordismLow
