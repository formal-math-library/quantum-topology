/-
Closed disoriented one-manifolds are homeomorphic if and only if their types are isomorphic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.TypeOfHomeomorphism

/-!
# Closed disoriented one-manifolds are determined by their types

Two closed disoriented one-manifolds are homeomorphic, with marks, orientations and fringes, if and
only if their types are isomorphic.

## Main result

* `ClarkMorrisonWalker.DisorientedCurve.HasType.homeomorphic_iff`.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable {X X' : DisorientedCurve} {S S' : DisorientedSmoothing}

namespace Parametrisation

variable (P : X.Parametrisation S) (P' : X'.Parametrisation S') (σ : SmoothingIso S S')

/-- The bijection of the points of two closed disoriented one-manifolds for an isomorphism of their
types. -/
def transfer : X.carrier ≃ X'.carrier :=
  P.point.symm.trans <| (σ.mark.sumCongr <| (σ.circle.prodCongr (Equiv.refl _)).sumCongr <|
    (σ.source.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).trans P'.point

/-- The bijection carries sources to sources and sinks to sinks. -/
theorem transfer_mark (m : S.Mark) : P.transfer P' σ (P.mark m) = P'.mark (σ.mark m) := by
  have h : P.point.symm (P.mark m) = inl m := P.point.symm_apply_eq.2 rfl
  simp only [transfer, Equiv.trans_apply, h]
  rfl

/-- The bijection carries circles to circles. -/
theorem transfer_circle (c : S.Circle) (w : Circle) :
    P.transfer P' σ (P.circle c w) = P'.circle (σ.circle c) w := by
  have h : P.point.symm (P.circle c w) = inr (inl (c, w)) := P.point.symm_apply_eq.2 rfl
  simp only [transfer, Equiv.trans_apply, h]
  rfl

/-- The bijection carries intervals to intervals. -/
theorem transfer_interval (i : S.Source × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.transfer P' σ (P.interval i t) = P'.interval (σ.source i.1, i.2) t := by
  obtain h0 | h0 := ht.1.eq_or_lt
  · rw [← h0, P.interval_zero, P'.interval_zero, transfer_mark]
    rfl
  obtain h1 | h1 := ht.2.eq_or_lt
  · rw [h1, P.interval_one, P'.interval_one, transfer_mark, σ.interval_source]
    rfl
  · have h : P.point.symm (P.interval i t) = inr (inr (i, ⟨t, h0, h1⟩)) :=
      P.point.symm_apply_eq.2 rfl
    simp only [transfer, Equiv.trans_apply, h]
    rfl

/-- The bijection is continuous. -/
theorem continuous_transfer : Continuous (P.transfer P' σ) := by
  refine P.isQuotientMap_cover.continuous_iff.2 ?_
  refine continuous_sum_dom.2 ⟨continuous_sigma fun c => ?_, continuous_sigma fun i => ?_⟩
  · exact (P'.contMDiff_circle (σ.circle c)).continuous.congr fun w =>
      (P.transfer_circle P' σ c w).symm
  · exact (continuousOn_iff_continuous_domRestrict.1
      (P'.contMDiffOn_interval (σ.source i.1, i.2)).continuousOn).congr fun t =>
      (P.transfer_interval P' σ i t.2).symm

/-- The bijection carries marks to marks. -/
theorem transfer_mem_mark (x : X.carrier) : P.transfer P' σ x ∈ X'.mark ↔ x ∈ X.mark := by
  obtain ⟨m | ⟨c, w⟩ | ⟨i, t⟩, rfl⟩ := P.point.surjective x
  · exact iff_of_true (P.transfer_mark P' σ m ▸ P'.mark_mem _) (P.mark_mem m)
  · exact iff_of_false (P.transfer_circle P' σ c w ▸ P'.circle_notMem _ w) (P.circle_notMem c w)
  · exact iff_of_false
      (P.transfer_interval P' σ i (Ioo_subset_Icc_self t.2) ▸ P'.interval_notMem _ t.2)
      (P.interval_notMem i t.2)

include P P' σ in
/-- Closed disoriented one-manifolds of isomorphic types are homeomorphic. -/
theorem homeomorphic : X.Homeomorphic X' := by
  refine ⟨(P.continuous_transfer P' σ).homeoOfEquivCompactToT2, P.transfer_mem_mark P' σ,
    fun x φ ψ hφ hψ => ?_⟩
  change X'.IsCoordinate ψ (P.transfer P' σ x) at hψ
  change ∀ᶠ y in 𝓝 x, 0 < ψ (P.transfer P' σ y) ↔ 0 < φ y
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ P.cover ⁻¹' {y}, 0 < ψ (P.transfer P' σ (P.cover z)) ↔
      0 < φ (P.cover z) := by
    refine P.continuous_cover.isClosedMap.eventually_nhds_fiber x ?_
    rintro (⟨c, w⟩ | ⟨i, t⟩) rfl
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      change X.IsCoordinate φ (P.circle c (Circle.exp t)) at hφ
      change X'.IsCoordinate ψ (P.transfer P' σ (P.circle c (Circle.exp t))) at hψ
      rw [transfer_circle] at hψ
      rw [nhds_inl, Sigma.nhds_mk, ← isLocalHomeomorph_circleExp.map_nhds_eq]
      simp only [Filter.eventually_map]
      filter_upwards [P.eventually_circle hφ, P'.eventually_circle hψ] with u h1 h2
      change 0 < ψ (P.transfer P' σ (P.circle c (Circle.exp u))) ↔ 0 < φ (P.circle c (Circle.exp u))
      rw [transfer_circle, h1, h2]
    · obtain ⟨t, ht⟩ := t
      change X.IsCoordinate φ (P.interval i t) at hφ
      change X'.IsCoordinate ψ (P.transfer P' σ (P.interval i t)) at hψ
      rw [P.transfer_interval P' σ i ht] at hψ
      have h : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, 0 < ψ (P'.interval (σ.source i.1, i.2) u) ↔
          0 < φ (P.interval i u) := by
        obtain rfl | h0 := ht.1.eq_or_lt
        · filter_upwards [P.eventually_interval_zero hφ, P'.eventually_interval_zero hψ]
            with u h1 h2
          exact h2.trans h1.symm
        obtain rfl | h1 := ht.2.eq_or_lt
        · filter_upwards [P.eventually_interval_one hφ, P'.eventually_interval_one hψ] with u h1 h2
          rw [h1, h2, σ.interval_source]
          rfl
        · filter_upwards [P.eventually_interval ⟨h0, h1⟩ hφ, P'.eventually_interval ⟨h0, h1⟩ hψ]
            with u h1 h2
          exact h2.trans h1.symm
      rw [nhds_inr, Sigma.nhds_mk]
      simp only [Filter.eventually_map]
      filter_upwards [(eventually_nhds_subtype_iff _ ⟨t, ht⟩ _).2 h] with u hu
      change 0 < ψ (P.transfer P' σ (P.interval i u)) ↔ 0 < φ (P.interval i u)
      rw [P.transfer_interval P' σ i u.2]
      exact hu
  filter_upwards [h] with y hy
  obtain ⟨z, rfl⟩ := P.surjective_cover y
  exact hy z rfl

end Parametrisation

/-- Closed disoriented one-manifolds are homeomorphic if and only if their types are isomorphic. -/
theorem HasType.homeomorphic_iff (h : X.HasType S) (h' : X'.HasType S') :
    X.Homeomorphic X' ↔ Nonempty (SmoothingIso S S') := by
  obtain ⟨P⟩ := h
  obtain ⟨P'⟩ := h'
  exact ⟨P.nonempty_smoothingIso P', fun ⟨σ⟩ => P.homeomorphic P' σ⟩

end ClarkMorrisonWalker.DisorientedCurve
