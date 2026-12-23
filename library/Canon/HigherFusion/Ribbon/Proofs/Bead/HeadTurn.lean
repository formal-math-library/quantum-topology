import Canon.HigherFusion.Ribbon.Proofs.Bead.Flattening
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Point
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Turning the heads of labels

A label has a path of upward unit vectors, those of its shifts along its own path.  The head turn
of length `k` of a label shifts the path by `k` and turns it back so that it starts where it
started: followed by the rotation from the first upward vector to that at time `k`, taken back
along the times, it is the shift of the label.  Shifts keep uprightness and shifts by one are
upright.

## Main definitions

* `HigherFusion.Bead.turnTo u v`: the rotation carrying a unit vector to another.
* `HigherFusion.Bead.upwardUnit`: the upward unit vectors.
* `HigherFusion.Bead.shiftLabel g z`: the label shifted along its path.
* `HigherFusion.Bead.headTurn k z h`: the head turn.

## Main results

* `HigherFusion.Bead.upwardUnit_headTurn`: it keeps the upward vector.
* `HigherFusion.Bead.pushLabel_headTurn`: turned forward it is the shift.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral (pushPlane)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- The half turn about a vector followed by that about its sum with another. -/
def turnTo (u v : TimeSpace) : TimeSpace ≃ₗᵢ[ℝ] TimeSpace :=
  (ℝ ∙ u).reflection.trans (ℝ ∙ (u + v)).reflection

/-- It carries the first unit vector to the second. -/
theorem turnTo_apply_self {u v : TimeSpace} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u + v ≠ 0) :
    turnTo u v u = v := by
  have h₁ : (ℝ ∙ u).reflection u = u :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)
  change (ℝ ∙ (u + v)).reflection ((ℝ ∙ u).reflection u) = v
  rw [h₁, Submodule.reflection_singleton_apply]
  have hn : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have hi : ⟪u + v, u⟫ = ‖u + v‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm u v, hu, hv]
    ring
  rw [hi, RCLike.ofReal_real_eq_id, id, div_div, mul_comm (2 : ℝ), ← div_div, div_self hn,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The turn from a vector to itself is trivial. -/
theorem turnTo_self (u x : TimeSpace) : turnTo u u x = x := by
  have h : (ℝ ∙ (u + u)) = ℝ ∙ u := by
    rw [← two_smul ℝ]
    exact Submodule.span_singleton_smul_eq (by norm_num) _
  change (ℝ ∙ (u + u)).reflection ((ℝ ∙ u).reflection x) = x
  simp only [h, Submodule.reflection_reflection]

/-- Reflections in lines depend continuously on the vector and the point. -/
theorem continuous_reflection_line {Y : Type*} [TopologicalSpace Y] {u x : Y → TimeSpace}
    (hu : Continuous u) (hx : Continuous x) (h0 : ∀ y, u y ≠ 0) :
    Continuous fun y ↦ (ℝ ∙ u y).reflection (x y) := by
  simp only [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id]
  exact ((((hu.inner hx).div (hu.norm.pow 2) fun y ↦
    pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y))).smul hu).const_smul 2).sub hx

variable {Y : Type*} [TopologicalSpace Y] {u v : Y → TimeSpace}

/-- Turns depend continuously on the vectors while these are not opposite. -/
theorem continuous_turnTo (hu : Continuous u) (hv : Continuous v) (hu0 : ∀ y, u y ≠ 0)
    (h : ∀ y, u y + v y ≠ 0) :
    Continuous fun y ↦ (turnTo (u y) (v y)).toContinuousLinearEquiv.toContinuousLinearMap :=
  continuous_clm_apply.2 fun w ↦ (continuous_reflection_line (hu.add hv)
    (continuous_reflection_line hu (x := fun _ ↦ w) continuous_const hu0) h).congr fun _ ↦ rfl

/-- So do the turns back. -/
theorem continuous_turnTo_symm (hu : Continuous u) (hv : Continuous v) (hu0 : ∀ y, u y ≠ 0)
    (h : ∀ y, u y + v y ≠ 0) :
    Continuous fun y ↦
      (turnTo (u y) (v y)).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  continuous_clm_apply.2 fun w ↦ (continuous_reflection_line hu
    (continuous_reflection_line (hu.add hv) (x := fun _ ↦ w) continuous_const h) hu0).congr
      fun _ ↦ by
      simp [turnTo, Submodule.reflection_symm]

variable {S : Type} [TopologicalSpace S]

/-- The upward unit vectors of labels. -/
def upwardUnit : C(PathSpace (beadPlane S), TimeSpace) :=
  (exists_continuous_upward S).choose

/-- They are upward. -/
theorem isUpwardVector_upwardUnit (z : PathSpace (beadPlane S)) :
    IsUpwardVector z.1.2 (upwardUnit z) :=
  ((exists_continuous_upward S).choose_spec z).1

/-- They are unit vectors. -/
theorem norm_upwardUnit (z : PathSpace (beadPlane S)) : ‖upwardUnit z‖ = 1 :=
  ((exists_continuous_upward S).choose_spec z).2

/-- They do not vanish. -/
theorem upwardUnit_ne_zero (z : PathSpace (beadPlane S)) : upwardUnit z ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_upwardUnit z).trans_ne one_ne_zero)

/-- They are the only ones of length one. -/
theorem upwardUnit_eq {z : PathSpace (beadPlane S)} {w : TimeSpace}
    (h : IsUpwardVector z.1.2 w) (hw : ‖w‖ = 1) : upwardUnit z = w := by
  obtain ⟨a, ha, hav⟩ := (isUpwardVector_upwardUnit z).exists_pos_smul h
  rw [← hav, norm_smul, norm_upwardUnit, mul_one, Real.norm_of_nonneg ha.le] at hw
  rw [← hav, hw, one_smul]

/-- The time `g` later, at most one. -/
def shiftTime (g τ : I) : I :=
  projIcc 0 1 zero_le_one ((g : ℝ) + τ)

/-- It depends continuously on both. -/
theorem continuous_shiftTime : Continuous fun p : I × I ↦ shiftTime p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

/-- No shift. -/
theorem shiftTime_zero (τ : I) : shiftTime 0 τ = τ := by
  simp [shiftTime]

/-- The end stays. -/
theorem shiftTime_one_right (g : I) : shiftTime g 1 = 1 :=
  projIcc_of_right_le _ (le_add_of_nonneg_left g.2.1)

/-- A shift by one goes to the end. -/
theorem shiftTime_one (τ : I) : shiftTime 1 τ = 1 :=
  projIcc_of_right_le _ (le_add_of_nonneg_right τ.2.1)

/-- Shifts compose. -/
theorem shiftTime_shiftTime (g h τ : I) :
    shiftTime g (shiftTime h τ) = shiftTime (shiftTime g h) τ := by
  have hval : ∀ a b : I, (shiftTime a b : ℝ) = min ((a : ℝ) + b) 1 := fun a b ↦ by
    rw [shiftTime, coe_projIcc, min_comm,
      max_eq_right (le_min (add_nonneg a.2.1 b.2.1) zero_le_one)]
  refine Subtype.ext ?_
  simp only [hval, ← min_add_add_left, ← min_add_add_right, min_assoc]
  rw [min_eq_right (show (1 : ℝ) ≤ (g : ℝ) + 1 from le_add_of_nonneg_left g.2.1),
    min_eq_right (show (1 : ℝ) ≤ 1 + τ from le_add_of_nonneg_right τ.2.1), add_assoc]

/-- The label with its path shifted. -/
def shiftLabel (g : I) (z : PathSpace (beadPlane S)) : PathSpace (beadPlane S) :=
  ⟨(z.1.1, z.1.2.comp ⟨shiftTime g, continuous_shiftTime.comp (Continuous.prodMk_right g)⟩), by
    change z.1.2 (shiftTime g 1) = _
    rw [shiftTime_one_right]
    exact z.2⟩

/-- The shifted path. -/
theorem shiftLabel_apply (g : I) (z : PathSpace (beadPlane S)) (τ : I) :
    (shiftLabel g z).1.2 τ = z.1.2 (shiftTime g τ) :=
  rfl

/-- No shift. -/
theorem shiftLabel_zero (z : PathSpace (beadPlane S)) : shiftLabel 0 z = z :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun τ ↦ congrArg z.1.2 (shiftTime_zero τ)))

/-- Shifts compose. -/
theorem shiftLabel_shiftLabel (g h : I) (z : PathSpace (beadPlane S)) :
    shiftLabel h (shiftLabel g z) = shiftLabel (shiftTime g h) z :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun τ ↦
    congrArg z.1.2 (shiftTime_shiftTime g h τ)))

/-- Shifts are jointly continuous. -/
theorem continuous_shiftLabel :
    Continuous fun p : I × PathSpace (beadPlane S) ↦ shiftLabel p.1 p.2 := by
  refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)).subtype_mk _
  exact continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
    (continuous_snd.comp continuous_fst)).prodMk
      (continuous_shiftTime.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

/-- Shifts keep uprightness. -/
theorem IsUpright.shiftLabel {z : PathSpace (beadPlane S)} (h : IsUpright z) (g : I) :
    IsUpright (shiftLabel g z) :=
  fun τ ↦ h (shiftTime g τ)

/-- Shifts by one are upright. -/
theorem isUpright_shiftLabel_one (z : PathSpace (beadPlane S)) : IsUpright (shiftLabel 1 z) :=
  fun τ ↦ by
    rw [shiftLabel_apply, shiftTime_one, show z.1.2 1 = basePoint 0 2 1 from z.2,
      basePoint_apply_verticalVector]
    exact verticalVector_ne_zero.symm

/-- The label may be turned at lengths up to `k`: no upward vector of its shifts up to `k` is
opposite to its own. -/
def CanTurn (k : I) (z : PathSpace (beadPlane S)) : Prop :=
  ∀ r : I, r ≤ k → upwardUnit z + upwardUnit (shiftLabel r z) ≠ 0

/-- Every label may be turned at length zero. -/
theorem canTurn_zero (z : PathSpace (beadPlane S)) : CanTurn 0 z := fun r hr ↦ by
  rw [le_antisymm hr unitInterval.nonneg', shiftLabel_zero, ← two_smul ℝ]
  exact smul_ne_zero two_ne_zero (upwardUnit_ne_zero z)

/-- The vector at time `r` of the turn of length `k`. -/
def headVector (k : I) (z : PathSpace (beadPlane S)) (r : I) : TimeSpace :=
  upwardUnit (shiftLabel (k * unitInterval.symm r) z)

/-- The turns back along the times. -/
def headMaps (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) :
    C(I, TimeSpace →L[ℝ] TimeSpace) :=
  ⟨fun τ ↦ (turnTo (upwardUnit z) (headVector k z τ)).symm.toContinuousLinearEquiv,
    continuous_turnTo_symm continuous_const
      (upwardUnit.continuous.comp (continuous_shiftLabel.comp
        ((continuous_const.mul unitInterval.continuous_symm).prodMk continuous_const)))
      (fun _ ↦ upwardUnit_ne_zero z) fun _ ↦ h _ unitInterval.mul_le_left⟩

/-- They are injective. -/
theorem headMaps_injective (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) (τ : I)
    (x : TimeSpace) (hx : headMaps k z h τ x = 0) : x = 0 :=
  (turnTo (upwardUnit z) (headVector k z τ)).symm.map_eq_zero_iff.1 hx

/-- They end at the identity. -/
theorem headMaps_one (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) :
    headMaps k z h 1 = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (turnTo (upwardUnit z) (headVector k z 1)).symm x = x
  rw [headVector, unitInterval.symm_one, mul_zero, shiftLabel_zero,
    LinearIsometryEquiv.symm_apply_eq, turnTo_self]

/-- **The head turn**: the shift, turned back. -/
def headTurn (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) : PathSpace (beadPlane S) :=
  pushLabel (headMaps k z h) (headMaps_injective k z h) (headMaps_one k z h) (shiftLabel k z)

/-- The upward vector stays. -/
theorem upwardUnit_headTurn (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) :
    upwardUnit (headTurn k z h) = upwardUnit z := by
  refine upwardUnit_eq ?_ (norm_upwardUnit z)
  have hv : headMaps k z h 0 (upwardUnit (shiftLabel k z)) = upwardUnit z := by
    change (turnTo (upwardUnit z) (headVector k z 0)).symm _ = _
    rw [LinearIsometryEquiv.symm_apply_eq, headVector, unitInterval.symm_zero, mul_one,
      turnTo_apply_self (norm_upwardUnit z) (norm_upwardUnit _) (h k le_rfl)]
  rw [← hv]
  exact (isUpwardVector_upwardUnit _).push (headMaps_one k z h)

/-- So does the first plane. -/
theorem headTurn_apply_zero (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z) :
    (headTurn k z h).1.2 0 = z.1.2 0 :=
  plane_eq_of_apply_eq_zero (upwardUnit_ne_zero z)
    (upwardUnit_headTurn k z h ▸ (isUpwardVector_upwardUnit _).ne_zero.2)
    (isUpwardVector_upwardUnit z).ne_zero.2

/-- The head turn of length zero is nothing. -/
theorem headTurn_zero (z : PathSpace (beadPlane S)) (h : CanTurn 0 z) : headTurn 0 z h = z := by
  refine (pushLabel_of_fixed (fun τ ↦ ContinuousLinearMap.ext fun x ↦ ?_) _).trans
    (shiftLabel_zero z)
  change (turnTo (upwardUnit z) (headVector 0 z τ)).symm x = x
  rw [headVector, zero_mul, shiftLabel_zero, LinearIsometryEquiv.symm_apply_eq, turnTo_self]

/-- **Turned forward the head turn is the shift.** -/
theorem pushLabel_headTurn (k : I) (z : PathSpace (beadPlane S)) (h : CanTurn k z)
    (A : C(I, TimeSpace →L[ℝ] TimeSpace)) (hA : ∀ τ x, A τ x = 0 → x = 0) (h₁ : A 1 = 1)
    (hAz : ∀ τ x, A τ x = turnTo (upwardUnit z) (headVector k z τ) x) :
    pushLabel A hA h₁ (headTurn k z h) = shiftLabel k z := by
  refine Subtype.ext (Prod.ext rfl ?_)
  refine Eq.trans ?_ (pushPath_pushPath_eq_self (headMaps_injective k z h) hA
    (fun τ ↦ ContinuousLinearMap.ext fun x ↦ ?_) (shiftLabel k z).1.2)
  · rfl
  change A τ ((turnTo (upwardUnit z) (headVector k z τ)).symm x) = x
  rw [hAz, LinearIsometryEquiv.apply_symm_apply]

/-- Head turns are jointly continuous. -/
theorem continuous_headTurn {k : Y → I} {z : Y → PathSpace (beadPlane S)} (hk : Continuous k)
    (hz : Continuous z) (h : ∀ y, CanTurn (k y) (z y)) :
    Continuous fun y ↦ headTurn (k y) (z y) (h y) := by
  refine continuous_pushLabel (continuous_shiftLabel.comp (hk.prodMk hz)) ?_
    (fun y ↦ headMaps_injective _ _ (h y)) fun y ↦ headMaps_one _ _ (h y)
  exact continuous_turnTo_symm (upwardUnit.continuous.comp (hz.comp continuous_fst))
    (upwardUnit.continuous.comp (continuous_shiftLabel.comp
      (((hk.comp continuous_fst).mul
        (unitInterval.continuous_symm.comp continuous_snd)).prodMk (hz.comp continuous_fst))))
    (fun _ ↦ upwardUnit_ne_zero _) fun p ↦ h p.1 _ unitInterval.mul_le_left

end HigherFusion.Bead

end
