/-
Exteriors in a pyramid carried into each other.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.SlotMap

/-!
# Exteriors in a pyramid

An open set meets a slot as a half space, and a rod leads from the slot out of a pyramid.  The
pyramid without the rod and the open set is a copy of the complement of the open set in the sphere.
A homeomorphism of space between two such open sets that is the identity on their side of the slot
gives a homeomorphism of space between the two exteriors that fixes the rod and the outside of the
pyramid and has the same values on the open sets' frontiers.

## Main results

* `LowDimensionalTopology.Tower.Exteriors.exists_slot_homeomorph`.
* `LowDimensionalTopology.Tower.Exteriors.isCompact_slotExterior`.
-/

open Set OnePoint Bornology

noncomputable section

namespace LowDimensionalTopology.Tower.Exteriors

variable {R : ℝ} {O O' : Set ((ℝ × ℝ) × ℝ)}

theorem IsSlotted.pos (hO : IsSlotted R O) : 0 < R := by linarith [hO.le_radius]

/-- Points outside the pyramid are removed. -/
theorem mem_slotRemoved_of_lt {x : (ℝ × ℝ) × ℝ} (hx : R < ‖x‖) : x ∈ slotRemoved R :=
  Or.inr (hx.trans_le (norm_le_pyramidGauge x))

/-- Near the slot the closure of the open set is below height one. -/
theorem IsSlotted.snd_le_one (hO : IsSlotted R O) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ closure O)
    (hn : ‖x‖ < 2) : x.2 ≤ 1 := by
  by_contra! h
  obtain ⟨w, ⟨h₁, h₂⟩, hw⟩ := mem_closure_iff.1 hx ({w | ‖w‖ < 2} ∩ {w | 1 < w.2})
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)) ⟨hn, h⟩
  exact absurd ((hO.mem_iff w (le_of_lt h₁)).1 hw) (not_lt.2 (le_of_lt h₂))

/-- What is removed, with infinity, is open. -/
theorem isOpen_removed (hO : IsSlotted R O) : IsOpen (O ∪ slotRemoved R) := by
  have h : O ∪ slotRemoved R = OnePoint.some ⁻¹' (slotPush R hO.pos ⁻¹' (OnePoint.some '' O)) :=
    Set.ext fun x => by
      rw [mem_preimage, mem_preimage, slotPush_mem_iff hO, union_singleton, mem_insert_iff,
        or_iff_right (OnePoint.coe_ne_infty x), OnePoint.coe_injective.mem_set_image]
  rw [h]
  exact ((OnePoint.isOpen_image_coe.2 hO.isOpen).preimage (slotPush R hO.pos).continuous).preimage
    OnePoint.continuous_coe

/-- The exterior in the pyramid is compact. -/
theorem isCompact_slotExterior (hO : IsSlotted R O) : IsCompact (slotExterior R O) :=
  (ProperSpace.isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) R).of_isClosed_subset
    (isOpen_removed hO).isClosed_compl fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun h => hx (Or.inr (mem_slotRemoved_of_lt h))

/-- **Exteriors in a pyramid.**  `Φ` carries one open set to the other and is the identity on
their side of the slot.  Then a homeomorphism of space with bounded support carries one exterior
to the other; it fixes the removed rod and outside, and equals `Φ` on the frontier of the first
open set. -/
theorem exists_slot_homeomorph (hO : IsSlotted R O) (hO' : IsSlotted R O')
    (Φ : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) (hΦ : Φ '' O = O')
    (hfix : ∀ x, ‖x‖ ≤ 2 → x.2 ≤ 1 → Φ x = x) :
    ∃ H₁ : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ), IsBounded {x | H₁ x ≠ x} ∧
      H₁ '' slotExterior R O = slotExterior R O' ∧ EqOn H₁ id (closure (slotRemoved R)) ∧
      EqOn H₁ Φ (closure O ∩ slotExterior R O) := by
  have hR := hO.pos
  set γ := slotPush R hR with hγ
  set H := γ.trans (Φ.onePointCongr.trans γ.symm) with hH
  have happ : ∀ p, H p = γ.symm (Φ.onePointCongr (γ p)) := fun p => rfl
  have hrem : ∀ x ∈ slotRemoved R, H ↑x = ↑x := by
    intro x hx
    obtain ⟨y, hy, hn⟩ := slotPush_removed hO hR hx
    have hyO : y ∈ O := by
      have := (slotPush_mem_iff hO hR ↑x).2 (Or.inl ⟨x, Or.inr hx, rfl⟩)
      rwa [hy, OnePoint.coe_injective.mem_set_image] at this
    have hy1 : Φ y = y := hfix y (by linarith) ((hO.mem_iff y (by linarith)).1 hyO).le
    rw [happ, hy, show Φ.onePointCongr ↑y = ↑(Φ y) from rfl, hy1, ← hy, Homeomorph.symm_apply_apply]
  have hinf : H ∞ = ∞ := by
    have hmem : γ ∞ ∈ OnePoint.some '' O := (slotPush_mem_iff hO hR ∞).2 (Or.inr rfl)
    obtain ⟨y, hyO, hy⟩ := hmem
    obtain ⟨z, hz, -, -, hn⟩ := exists_coe_of_one_lt
      (show 1 < (slotColumns R hR 0).2 from (one_lt_columnMap_iff hR (slotFloor_le_one _ _) _).2
        (by simpa using slotFloor_zero hO.le_radius))
    have hyz : y = z := OnePoint.coe_injective (hy.trans hz)
    subst hyz
    have hy1 : Φ y = y := hfix y (by linarith) ((hO.mem_iff y (by linarith)).1 hyO).le
    rw [happ, ← hy, show Φ.onePointCongr ↑y = ↑(Φ y) from rfl, hy1, hy,
      Homeomorph.symm_apply_apply]
  have hrange : ∀ p, p ∈ range (OnePoint.some : (ℝ × ℝ) × ℝ → _) ↔
      H p ∈ range (OnePoint.some : (ℝ × ℝ) × ℝ → _) := fun p => by
    rw [← not_iff_not, OnePoint.notMem_range_coe_iff, OnePoint.notMem_range_coe_iff]
    exact ⟨fun h => h ▸ hinf, fun h => H.injective (h.trans hinf.symm)⟩
  set H₁ : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
    ((Topology.IsEmbedding.toHomeomorph OnePoint.isOpenEmbedding_coe.isEmbedding).trans
      (H.subtype hrange)).trans
      (Topology.IsEmbedding.toHomeomorph OnePoint.isOpenEmbedding_coe.isEmbedding).symm
    with hH₁
  have hcoe : ∀ x, (↑(H₁ x) : OnePoint ((ℝ × ℝ) × ℝ)) = H ↑x := fun x => by
    rw [hH₁]
    simp only [Homeomorph.trans_apply]
    exact congrArg Subtype.val ((Topology.IsEmbedding.toHomeomorph
      OnePoint.isOpenEmbedding_coe.isEmbedding).apply_symm_apply _)
  have hfixed : EqOn H₁ id (slotRemoved R) := fun x hx =>
    OnePoint.coe_injective ((hcoe x).trans (hrem x hx))
  refine ⟨H₁, ?_, ?_, hfixed.closure H₁.continuous continuous_id, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ)) (r := R)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun h => hx (hfixed (mem_slotRemoved_of_lt h))
  · have h₁ : ∀ x : (ℝ × ℝ) × ℝ, (↑x : OnePoint ((ℝ × ℝ) × ℝ)) ∈ OnePoint.some '' O ↔
        Φ.onePointCongr ↑x ∈ OnePoint.some '' O' := fun x => by
      rw [show Φ.onePointCongr ↑x = ↑(Φ x) from rfl, OnePoint.coe_injective.mem_set_image,
        OnePoint.coe_injective.mem_set_image, ← hΦ, Φ.injective.mem_set_image]
    have h₂ : ∀ p, p ∈ OnePoint.some '' O ↔ Φ.onePointCongr p ∈ OnePoint.some '' O' := fun p => by
      induction p using OnePoint.rec with
      | infty => exact iff_of_false OnePoint.infty_notMem_image_coe OnePoint.infty_notMem_image_coe
      | coe x => exact h₁ x
    have key : ∀ x, x ∈ O ∪ slotRemoved R ↔ H₁ x ∈ O' ∪ slotRemoved R := fun x => by
      have e : ∀ (S : Set ((ℝ × ℝ) × ℝ)) (y : (ℝ × ℝ) × ℝ),
          y ∈ S ↔ (↑y : OnePoint ((ℝ × ℝ) × ℝ)) ∈ OnePoint.some '' S ∪ {∞} := fun S y => by
        rw [union_singleton, mem_insert_iff, or_iff_right (OnePoint.coe_ne_infty y),
          OnePoint.coe_injective.mem_set_image]
      rw [e (O ∪ slotRemoved R), e (O' ∪ slotRemoved R), hcoe, ← slotPush_mem_iff hO hR,
        ← slotPush_mem_iff hO' hR, happ, Homeomorph.apply_symm_apply]
      exact h₂ _
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => hx ((key x).2 h)
    · intro hy
      obtain ⟨x, rfl⟩ := H₁.surjective y
      exact mem_image_of_mem _ fun h => hy ((key x).1 h)
  · rintro x ⟨hxO, hxM⟩
    refine OnePoint.coe_injective ((hcoe x).trans ?_)
    rw [happ, hO.eq_self_of_mem_exterior hR hxO hxM, show Φ.onePointCongr ↑x = ↑(Φ x) from rfl,
      Homeomorph.symm_apply_eq]
    have hΦx : Φ x ∈ closure O' := by
      rw [← hΦ, ← Φ.image_closure]; exact mem_image_of_mem _ hxO
    rcases hO'.eq_self_or_norm_le hR hΦx with h | hn
    · exact h.symm
    · rw [Φ.injective (hfix _ (by linarith) (hO'.snd_le_one hΦx (by linarith)))]
      exact (hO.eq_self_of_mem_exterior hR hxO hxM).symm

end LowDimensionalTopology.Tower.Exteriors
