import Canon.CobordismSingularities.Proofs.Excision.OperatorSmoothing

/-!
# Components of segments of smoothing operators

A smoothing operator in the parameter sees a linear component of a map only through the values of
that component at the reparametrised points: where these agree for two points over the same time
and parameter so do the components of the segments, and where they do not move the component of
the segment is that of the map.

## Main results

* `CobordismSingularities.Excision.ParamOperator.map_segment_congr`, `map_segment_const`
-/

open Set Filter Canon.Bordism HigherBord
open scoped unitInterval

namespace CobordismSingularities.Excision

variable {E F G T V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℝ V] {Bx : Set (T × V)}
  (A : ParamOperator Bx) {τ : E →L[ℝ] T} {g : E × V → F} {L L' : F →L[ℝ] G}

/-- Where components of a map agree at the reparametrised points so do those of its image. -/
theorem ParamOperator.map_apply_congr {q q' : E × V} (hτ : τ q.1 = τ q'.1) (hs : q.2 = q'.2)
    (hq : (τ q.1, q.2) ∈ Bx)
    (h : ∀ a i, A.weight a (τ q.1, q.2) ≠ 0 →
      L (g (q.1, A.shift a i q.2)) = L' (g (q'.1, A.shift a i q'.2))) :
    L (A.apply τ g q) = L' (A.apply τ g q') := by
  refine (A.apply_comp (τ := τ) (τ' := τ) (ContinuousLinearMap.id ℝ E) (fun _ ↦ rfl) L g
    hq).symm.trans (Eq.trans ?_ (A.apply_comp (τ := τ) (τ' := τ) (ContinuousLinearMap.id ℝ E)
      (fun _ ↦ rfl) L' g (by rwa [← hτ, ← hs])))
  refine finsum_congr fun a ↦ ?_
  rw [← hτ, ← hs]
  by_cases ha : A.weight a (τ q.1, q.2) = 0
  · simp [ha]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
    simpa [← hs] using h a i ha

/-- Where components of a map agree at two points and at their reparametrised points so do those
of the segments. -/
theorem ParamOperator.map_segment_congr {z z' : E × (V × I)} (hτ : τ z.1 = τ z'.1)
    (hz : z.2 = z'.2) (hq : (τ z.1, z.2.1) ∈ Bx)
    (h₀ : L (g (z.1, z.2.1)) = L' (g (z'.1, z'.2.1)))
    (h : ∀ a i, A.weight a (τ z.1, z.2.1) ≠ 0 →
      L (g (z.1, A.shift a i z.2.1)) = L' (g (z'.1, A.shift a i z'.2.1))) :
    L (A.segment τ g z) = L' (A.segment τ g z') := by
  simp only [ParamOperator.segment, map_add, map_smul, map_sub, h₀,
    A.map_apply_congr (q := (z.1, z.2.1)) (q' := (z'.1, z'.2.1)) hτ (congrArg Prod.fst hz) hq h,
    congrArg Prod.snd hz]

/-- Where a component of a map is not moved at the reparametrised points the component of the
segment is that of the map. -/
theorem ParamOperator.map_segment_const {z : E × (V × I)} (hq : (τ z.1, z.2.1) ∈ Bx)
    (h : ∀ a i, A.weight a (τ z.1, z.2.1) ≠ 0 →
      L (g (z.1, A.shift a i z.2.1)) = L (g (z.1, z.2.1))) :
    L (A.segment τ g z) = L (g (z.1, z.2.1)) := by
  have hc : L (A.apply τ g (z.1, z.2.1)) = L (g (z.1, z.2.1)) :=
    (A.apply_comp (τ := τ) (τ' := τ) (ContinuousLinearMap.id ℝ E) (fun _ ↦ rfl) L g
      (q := (z.1, z.2.1)) hq).symm.trans (A.apply_const τ _ hq fun a i ha ↦ by simpa using h a i ha)
  simp only [ParamOperator.segment, map_add, map_smul, map_sub, hc, sub_self, smul_zero, add_zero]

end CobordismSingularities.Excision
