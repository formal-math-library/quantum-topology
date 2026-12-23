/-
Tests for gluings of oriented cobordisms by named maps.
-/
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.Geometry.Manifold.Bordism.Cobordism.Sanity

/-!
# Tests for `ClosedOrientedManifold.Cobordism.IsGluedVia`

* Example: the unit interval is glued from two unit intervals by the maps onto its halves.  It is
  not glued from them by two identity maps, nor by the same two maps in the other order.
* The two maps exist exactly when the cobordism is a gluing.
* The parts meet in a copy of the common end, and a point of the cobordism outside it lies in one
  part only.
-/

universe u

namespace PushPullSanity

open Set ClosedOrientedManifold Cobordism
open scoped Manifold ContDiff

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} {W₁ : Cobordism Y₀ Y₁}
  {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂} {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}

/-- `IsGluing` is `IsGluedVia` with the gluing maps existentially quantified. -/
theorem isGluing_iff_exists_isGluedVia (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Cobordism Y₀ Y₂) : W₁.IsGluing W₂ W ↔ ∃ j₁ j₂, W₁.IsGluedVia W₂ W j₁ j₂ :=
  Iff.rfl

/-- **Example.**  The unit interval is glued from two unit intervals by the maps onto its first
half and onto its second half. -/
theorem interval_isGluedVia :
    interval.IsGluedVia interval interval IntervalOverPoint.lowerHalf
      IntervalOverPoint.upperHalf :=
  ⟨IntervalOverPoint.contMDiff_affineMap IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.lowerHalf_mem,
    IntervalOverPoint.contMDiff_affineMap IntervalOverPoint.upperHalf_mem,
    IntervalOverPoint.isClosedEmbedding_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem,
    IntervalOverPoint.injective_mfderiv_affineMap (by norm_num) IntervalOverPoint.upperHalf_mem,
    fun x b b' hb => IntervalOverPoint.orientation_affineMap_iff_of_pos (by norm_num)
      IntervalOverPoint.lowerHalf_mem x b b' hb,
    fun x b b' hb => IntervalOverPoint.orientation_affineMap_iff_of_pos (by norm_num)
      IntervalOverPoint.upperHalf_mem x b b' hb,
    IntervalOverPoint.range_lowerHalf_union_range_upperHalf,
    IntervalOverPoint.range_lowerHalf_inter_range_upperHalf,
    funext fun y => IntervalOverPoint.lowerHalf_top y,
    funext fun y => IntervalOverPoint.lowerHalf_bot y,
    funext fun y => IntervalOverPoint.upperHalf_top y⟩

/-- The two halves in the other order do not glue: the end of the second half is not the beginning
of the first. -/
theorem not_interval_isGluedVia_swap :
    ¬ interval.IsGluedVia interval interval IntervalOverPoint.upperHalf
      IntervalOverPoint.lowerHalf := fun h => by
  have h1 := congrFun h.2.2.2.2.2.2.2.2.2.2.1 (0 : EuclideanSpace ℝ (Fin 0))
  have h2 := ((IntervalOverPoint.upperHalf_top 0).symm.trans h1).trans
    (IntervalOverPoint.lowerHalf_bot 0)
  exact one_ne_zero
    (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h2)

/-- Two copies of the whole interval do not glue: they meet in more than the common end. -/
theorem not_interval_isGluedVia_id : ¬ interval.IsGluedVia interval interval id id := fun h => by
  have h1 := congrFun h.2.2.2.2.2.2.2.2.2.2.1 (0 : EuclideanSpace ℝ (Fin 0))
  exact one_ne_zero
    (congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h1)

/-- A point of the glued cobordism in both parts is a point of the common end, as the outgoing end
of the first part and as the incoming end of the second. -/
theorem eq_of_isGluedVia (h : W₁.IsGluedVia W₂ W j₁ j₂) {x₁ : W₁.W} {x₂ : W₂.W}
    (hx : j₁ x₁ = j₂ x₂) : ∃ y, x₁ = W₁.inclOut y ∧ x₂ = W₂.inclIn y := by
  obtain ⟨-, h1, -, -, h2, -, -, -, -, hI, hS, -, -⟩ := h
  have hmem : j₁ x₁ ∈ range j₁ ∩ range j₂ := ⟨⟨x₁, rfl⟩, ⟨x₂, hx.symm⟩⟩
  rw [hI] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, (h1.injective hy).symm, h2.injective (hx.symm.trans (hy.symm.trans (congrFun hS y)))⟩

end PushPullSanity
