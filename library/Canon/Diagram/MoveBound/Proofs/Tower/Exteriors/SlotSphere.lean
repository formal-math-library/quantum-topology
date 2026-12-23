/-
An exterior in a pyramid is an exterior in the sphere.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.Slot
import Canon.Lemmas.LowDimensionalTopology.Tower.SphereExterior

/-!
# An exterior in a pyramid is an exterior in the sphere

Solid tori are seen in slot coordinates by a homeomorphism `A`.  The part of space over the
exterior in the pyramid is carried onto the complement of the open solid tori in the sphere, every
solid torus being kept in itself.

## Main results

* `LowDimensionalTopology.Tower.Exteriors.exists_isSphereExterior`.
-/

open Set OnePoint

noncomputable section

namespace LowDimensionalTopology.Tower.Exteriors

variable {k : ℕ} {τ : SolidTori k} {R : ℝ}

/-- A point of the open set moved by the push lies in the slot, and so does its image. -/
theorem IsSlotted.exists_slot_of_ne {O : Set ((ℝ × ℝ) × ℝ)} (hO : IsSlotted R O)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ O) (h : slotPush R hO.pos x ≠ x) :
    ‖x‖ ≤ 1 ∧ ∃ z : (ℝ × ℝ) × ℝ, slotPush R hO.pos x = ↑z ∧ z ∈ O ∧ ‖z‖ ≤ 1 := by
  have hp : x ≠ 0 ∧ (‖x‖ ^ 2)⁻¹ • x ∈ pushedSet R := by
    by_contra hp
    exact h (slotPush_eq_self hO.pos (or_iff_not_imp_left.2 fun h0 h1 => hp ⟨h0, h1⟩))
  refine ⟨(hO.eq_self_or_norm_le hO.pos (subset_closure hx)).resolve_left h, ?_⟩
  obtain ⟨z, hz, hzO⟩ : ∃ z : (ℝ × ℝ) × ℝ, slotPush R hO.pos x = ↑z ∧ z ∈ O := by
    obtain ⟨z, hz, hzx⟩ := (slotPush_mem_iff hO hO.pos ↑x).2 (Or.inl ⟨x, Or.inl hx, rfl⟩)
    exact ⟨z, hzx.symm, hz⟩
  refine ⟨z, hz, hzO, ?_⟩
  have h1 : 1 < (slotColumns R hO.pos ((‖x‖ ^ 2)⁻¹ • x)).2 :=
    (one_lt_columnMap_iff hO.pos (slotFloor_le_one _ _) _).2
      ((hO.removed_iff_of_pushed hp.1 hp.2).1 (Or.inl hx))
  obtain ⟨w, hw, -, -, hn⟩ := exists_coe_of_one_lt h1
  rw [slotPush_coe hO.pos hp.1, hw] at hz
  exact OnePoint.coe_injective hz ▸ hn.le

/-- The half of the box on the side of the open set is preconnected. -/
theorem isPreconnected_slotSide :
    IsPreconnected {x : (ℝ × ℝ) × ℝ | ‖x‖ < 2 ∧ x.2 < 1} := by
  have h := (convex_ball (0 : (ℝ × ℝ) × ℝ) 2).inter
    ((convex_Iio (1 : ℝ)).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ))
  have he : {x : (ℝ × ℝ) × ℝ | ‖x‖ < 2 ∧ x.2 < 1} =
      Metric.ball 0 2 ∩ (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' Iio 1 := by
    ext x
    simp
  exact he ▸ h.isPreconnected

/-- **An exterior in a pyramid is an exterior in the sphere.** -/
theorem exists_isSphereExterior (A : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ)
    (hO : IsSlotted R (A '' τ.openSet)) :
    ∃ e, IsSphereExterior τ (A ⁻¹' slotExterior R (A '' τ.openSet)) e := by
  set γ := slotPush R hO.pos
  set e := A.onePointCongr.trans (γ.trans A.symm.onePointCongr)
  have hcoe : ∀ (p : OnePoint ((ℝ × ℝ) × ℝ)) (S : Set (EuclideanSpace ℝ (Fin 3))),
      A.symm.onePointCongr p ∈ OnePoint.some '' S ↔ p ∈ OnePoint.some '' (A '' S) := by
    intro p S
    induction p using OnePoint.rec with
    | infty => exact iff_of_false OnePoint.infty_notMem_image_coe OnePoint.infty_notMem_image_coe
    | coe x =>
      rw [show A.symm.onePointCongr ↑x = ↑(A.symm x) from rfl,
        OnePoint.coe_injective.mem_set_image, OnePoint.coe_injective.mem_set_image,
        A.image_eq_preimage_symm]
      rfl
  refine ⟨e, ⟨fun x => ?_, ?_, fun i x hx => ?_⟩⟩
  · show A x ∈ slotExterior R (A '' τ.openSet) ↔
      A.symm.onePointCongr (γ ↑(A x)) ∉ OnePoint.some '' τ.openSet
    rw [hcoe, slotPush_mem_iff hO, union_singleton, mem_insert_iff,
      or_iff_right (OnePoint.coe_ne_infty _), OnePoint.coe_injective.mem_set_image]
    rfl
  · show A.symm.onePointCongr (γ ∞) ∈ _
    exact (hcoe _ _).2 ((slotPush_mem_iff hO hO.pos ∞).2 (Or.inr rfl))
  · show A.symm.onePointCongr (γ ↑(A x)) ∈ _
    rw [hcoe]
    by_cases h : γ ↑(A x) = ↑(A x)
    · rw [h]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    have hxO : A x ∈ A '' τ.openSet := mem_image_of_mem _ (mem_iUnion.2 ⟨i, hx⟩)
    obtain ⟨hn, z, hz, hzO, hzn⟩ := hO.exists_slot_of_ne hxO h
    rw [hz]
    rw [OnePoint.coe_injective.mem_set_image]
    have hW := isPreconnected_slotSide.image A.symm A.symm.continuous.continuousOn
    have hmem : ∀ w, w ∈ A '' τ.openSet → ‖w‖ ≤ 1 →
        A.symm w ∈ A.symm '' {x : (ℝ × ℝ) × ℝ | ‖x‖ < 2 ∧ x.2 < 1} := fun w hw hwn =>
      mem_image_of_mem _ ⟨by linarith, (hO.mem_iff w (by linarith)).1 hw⟩
    have hsub : A.symm '' {x : (ℝ × ℝ) × ℝ | ‖x‖ < 2 ∧ x.2 < 1} ⊆
        τ.openPart i ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin k)), τ.openPart j := by
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      obtain ⟨u, hu, hwu⟩ := (hO.mem_iff w hw1.le).2 hw2
      obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      rw [← hwu, A.symm_apply_apply]
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj)
    rcases hW.subset_or_subset (τ.isOpen_openPart i)
        (isOpen_biUnion fun j _ => τ.isOpen_openPart j)
        (disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 fun w h1 h2 =>
          (show j ≠ i from hj) (τ.eq_of_mem_openPart h2 h1)) hsub with h' | h'
    · exact ⟨A.symm z, h' (hmem z hzO hzn), A.apply_symm_apply z⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h' (hmem (A x) hxO hn))
      rw [A.symm_apply_apply] at hxj
      exact absurd (τ.eq_of_mem_openPart hxj hx) hj

end LowDimensionalTopology.Tower.Exteriors
