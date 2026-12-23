import Canon.HigherFusion.Ribbon.Proofs.Bead.HeadTurn
import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies

/-!
# Families with turned heads

Turning the heads of the labels of a family by continuous lengths keeps it a family and keeps the
passing upwards, as the first planes and the upward vectors stay.  Short turns are near the
identity, uniformly in the vectors.

## Main definitions

* `HigherFusion.Bead.turnLabel k z`: the head turn where it is allowed.
* `HigherFusion.Bead.turnLabels k μ`: the member with turned labels.

## Main results

* `HigherFusion.Bead.exists_turn_radius`: short turns are near the identity.
* `HigherFusion.Bead.isTangFamily_turnLabels`, `HigherFusion.Bead.IsPassingUp.turnLabels`.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion.Bead

/-- **Short turns are near the identity.** -/
theorem exists_turn_radius {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ u v : TimeSpace, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ < ρ →
      ‖(turnTo u v).toContinuousLinearEquiv.toContinuousLinearMap - 1‖ ≤ η := by
  let Ω : Set (TimeSpace × TimeSpace) := {p | p.1 ≠ 0 ∧ p.1 + p.2 ≠ 0}
  let f : TimeSpace × TimeSpace → TimeSpace →L[ℝ] TimeSpace := fun p ↦
    (turnTo p.1 p.2).toContinuousLinearEquiv.toContinuousLinearMap
  have hΩ : IsOpen Ω := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const)
  have hf : ContinuousOn f Ω := continuousOn_iff_continuous_domRestrict.2
    (continuous_turnTo (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp continuous_subtype_val) (fun p ↦ p.2.1) fun p ↦ p.2.2)
  have hself : ∀ u, f (u, u) = 1 := fun u ↦ ContinuousLinearMap.ext fun x ↦ turnTo_self u x
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_sphere (0 : TimeSpace) 1).eventually_forall_of_forall_eventually
      (x₀ := (0 : TimeSpace)) (P := fun d u ↦ ‖f (u, u + d) - 1‖ ≤ η) fun u hu ↦ by
        have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hu]; norm_num)
        have hmem : (u, u + 0) ∈ Ω := ⟨h0, by
          rw [add_zero, ← two_smul ℝ]
          exact smul_ne_zero two_ne_zero h0⟩
        have hg : Continuous fun p : TimeSpace × TimeSpace ↦ (p.2, p.2 + p.1) := by fun_prop
        have hc : ContinuousAt (fun p : TimeSpace × TimeSpace ↦ ‖f (p.2, p.2 + p.1) - 1‖)
            (0, u) :=
          (((hf.continuousAt (hΩ.mem_nhds hmem)).comp_of_eq hg.continuousAt rfl).sub
            continuousAt_const).norm
        have hη' : ‖f (((0 : TimeSpace), u).2, ((0 : TimeSpace), u).2 + ((0 : TimeSpace), u).1)
            - 1‖ < η := by simpa [hself] using hη
        exact (hc.eventually (Iio_mem_nhds hη')).mono fun p hp ↦ hp.le)
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun u v hu _ hd ↦ ?_⟩
  have h := hball (y := v - u) (by rw [dist_zero_right]; exact hd.trans_le (min_le_left _ _)) u
    (mem_sphere_zero_iff_norm.2 hu)
  rwa [add_sub_cancel] at h

/-- Near vectors are not opposite. -/
theorem canTurn_of_near {S : Type} [TopologicalSpace S] {θ : I} {z : PathSpace (beadPlane S)}
    (h : ∀ r ≤ θ, ‖upwardUnit (shiftLabel r z) - upwardUnit z‖ < 1) : CanTurn θ z := by
  intro r hr h0
  have := h r hr
  rw [eq_neg_of_add_eq_zero_right h0, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
    norm_upwardUnit] at this
  norm_num at this

/-- Shorter turns are allowed. -/
theorem CanTurn.mono {S : Type} [TopologicalSpace S] {k k' : I} {z : PathSpace (beadPlane S)}
    (h : CanTurn k z) (hk : k' ≤ k) : CanTurn k' z :=
  fun r hr ↦ h r (hr.trans hk)

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c : ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

open scoped Classical in
/-- The head turn where it is allowed. -/
def turnLabel (k : I) (z : PathSpace (beadPlane S)) : PathSpace (beadPlane S) :=
  if h : CanTurn k z then headTurn k z h else z

/-- The colour and height stay. -/
theorem turnLabel_fst (k : I) (z : PathSpace (beadPlane S)) :
    (turnLabel k z).1.1 = z.1.1 := by
  unfold turnLabel
  split_ifs <;> rfl

/-- The upward vector stays. -/
theorem upwardUnit_turnLabel (k : I) (z : PathSpace (beadPlane S)) :
    upwardUnit (turnLabel k z) = upwardUnit z := by
  unfold turnLabel
  split_ifs with h
  · exact upwardUnit_headTurn k z h
  · rfl

/-- A turn of length zero is nothing. -/
theorem turnLabel_zero (z : PathSpace (beadPlane S)) : turnLabel 0 z = z := by
  rw [turnLabel, dif_pos (canTurn_zero z), headTurn_zero]

/-- The member with turned labels. -/
def turnLabels (k : Canon.Bordism.Ambient (2 + 1) → I) (μ : TangMember (beadPlane S) K) :
    TangMember (beadPlane S) K :=
  ⟨μ.base, fun e ↦ (μ.label e).map (turnLabel (k e))⟩

/-- Turned labels keep the passing upwards. -/
theorem IsPassingUp.turnLabels {μ : TangMember (beadPlane S) K} (h : IsPassingUp c μ)
    (k : Canon.Bordism.Ambient (2 + 1) → I) : IsPassingUp c (turnLabels k μ) := by
  intro e z hz hm w hw
  obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨a, ha, haw⟩ := (isUpwardVector_upwardUnit _).exists_pos_smul hw
  rw [upwardUnit_turnLabel] at haw
  rw [turnLabel_fst] at hm
  filter_upwards [h e z₀ hz₀ hm w (haw ▸ (isUpwardVector_upwardUnit z₀).smul ha)]
    with e' he' z' hz'
  obtain ⟨z₀', hz₀', rfl⟩ := Option.map_eq_some_iff.1 hz'
  rw [turnLabel_fst, turnLabel_fst]
  exact he' z₀' hz₀'

/-- **Families with turned labels are families.** -/
theorem isTangFamily_turnLabels (hv : IsTangFamily v)
    (k : P → Canon.Bordism.Ambient (2 + 1) → I)
    (hk : Continuous fun x : totalSet fun s ↦ (v s).base ↦ k x.1.2 x.1.1)
    (h : ∀ s e z, (v s).label e = some z → CanTurn (k s e) z) :
    IsTangFamily fun s ↦ turnLabels (k s) (v s) where
  isMemberFamily := hv.isMemberFamily
  fst_eq_zero := hv.fst_eq_zero
  label_eq_none s e he := by
    change ((v s).label e).map _ = none
    rw [hv.label_eq_none s e he]
    rfl
  exists_label := by
    obtain ⟨z, hz, hzv⟩ := hv.exists_label
    have hcan := fun x : totalSet fun s ↦ (v s).base ↦ h x.1.2 x.1.1 (z x) (hzv x).1
    refine ⟨fun x ↦ headTurn (k x.1.2 x.1.1) (z x) (hcan x), continuous_headTurn hk hz hcan,
      fun x ↦ ⟨?_, ?_⟩⟩
    · change ((v x.1.2).label x.1.1).map _ = some _
      rw [(hzv x).1, Option.map_some, turnLabel, dif_pos (hcan x)]
    · have hadm := (hzv x).2
      change ((headTurn _ (z x) (hcan x)).1.2 0).toSubmodule = _
      rw [headTurn_apply_zero]
      exact hadm

end HigherFusion.Bead

end
