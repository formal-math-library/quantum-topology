/-
Sets with null projections do not disconnect convex open sets.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sets with null projections do not disconnect

If the linear projections of a set along every direction are null, almost every segment of a given
direction misses it.  So two points of a convex open set off a relatively closed such set are
joined by two balls and a segment off it.

## Main results

* `Goldman.CompactErgodicity.isPreconnected_convex_sdiff_of_measure_image_eq_zero`
-/

open Set Metric MeasureTheory Module

namespace Goldman.CompactErgodicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Null projections do not disconnect**: a convex open set stays preconnected without a
relatively closed set whose images under linear maps to a space of dimension one less are null. -/
theorem isPreconnected_convex_sdiff_of_measure_image_eq_zero {B S : Set X} (hB : Convex ℝ B)
    (hBS : IsOpen (B \ S)) {k : ℕ} (hk : finrank ℝ X = k + 1)
    (hS : ∀ L : X →L[ℝ] (Fin k → ℝ), volume (L '' (S ∩ B)) = 0) : IsPreconnected (B \ S) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨{p}, singleton_subset_iff.2 hp, rfl, rfl, isPreconnected_singleton⟩
  set v := q - p
  have hv : v ≠ 0 := sub_ne_zero.2 hpq.symm
  -- a projection along `v`
  have hK : finrank ℝ (X ⧸ (ℝ ∙ v)) = k := by
    have h := (ℝ ∙ v).finrank_quotient_add_finrank
    rw [finrank_span_singleton hv, hk] at h
    omega
  let e : (X ⧸ (ℝ ∙ v)) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hK.trans (finrank_fin_fun ℝ).symm)
  let L : X →ₗ[ℝ] (Fin k → ℝ) := e.toLinearMap ∘ₗ (ℝ ∙ v).mkQ
  have hLv : L v = 0 := by simp [L, Submodule.mem_span_singleton_self]
  have hLs : Function.Surjective L := e.surjective.comp (ℝ ∙ v).mkQ_surjective
  obtain ⟨r, hr, hrp⟩ := isOpen_iff.1 hBS p hp
  obtain ⟨r', hr', hrq⟩ := isOpen_iff.1 hBS q hq
  have hpos : 0 < volume (L '' ball p (min r r')) :=
    (L.isOpenMap_of_finiteDimensional hLs _ isOpen_ball).measure_pos _
      ((nonempty_ball.2 (lt_min hr hr')).image _)
  obtain ⟨_, ⟨p', hp', rfl⟩, hout⟩ := nonempty_of_measure_ne_zero
    (μ := volume) (s := L '' ball p (min r r') \ L.toContinuousLinearMap '' (S ∩ B))
    (by rw [measure_sdiff_null (hS _)]; exact hpos.ne')
  have h1 : p' ∈ ball p r := ball_subset_ball (min_le_left r r') hp'
  have h2 : p' + v ∈ ball q r' := by
    rw [mem_ball, dist_eq_norm, show p' + v - q = p' - p by simp [v]; abel, ← dist_eq_norm]
    exact mem_ball.1 (ball_subset_ball (min_le_right r r') hp')
  have hseg : segment ℝ p' (p' + v) ⊆ B \ S := fun x hx => by
    refine ⟨hB.segment_subset (hrp h1).1 (hrq h2).1 hx, fun hxS => hout ⟨x, ⟨hxS,
      hB.segment_subset (hrp h1).1 (hrq h2).1 hx⟩, ?_⟩⟩
    rw [segment_eq_image'] at hx
    obtain ⟨t, -, rfl⟩ := hx
    simp [hLv]
  exact ⟨ball p r ∪ segment ℝ p' (p' + v) ∪ ball q r', union_subset (union_subset hrp hseg) hrq,
    Or.inl (Or.inl (mem_ball_self hr)), Or.inr (mem_ball_self hr'),
    ((convex_ball p r).isPreconnected.union p' h1 (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected).union (p' + v)
      (Or.inr (right_mem_segment ℝ _ _)) h2 (convex_ball q r').isPreconnected⟩

end Goldman.CompactErgodicity
