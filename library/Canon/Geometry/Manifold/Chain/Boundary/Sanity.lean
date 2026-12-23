import Canon.Lemmas.ComplementaryLemmas.ChainBoundary

noncomputable section

universe u

namespace ComplementaryLemmas.ChainBoundarySanity

open Set Manifold ChainBoundary
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}

/-- The only boundary of the chain zero is zero. -/
theorem isChainBoundary_zero (b : GeometricChain.{u} I X n) : IsChainBoundary b 0 ↔ b = 0 :=
  isChainBoundary_zero_iff b

/-- A chain carried by one closed manifold has boundary zero. -/
theorem isChainBoundary_of_closed (σ : OrientedCornerMap.{u} I X (n + 1))
    (h : (modelWithCornersEuclideanQuadrant (n + 1)).boundary σ.carrier = ∅) :
    IsChainBoundary (0 : GeometricChain.{u} I X n) (.single σ 1) :=
  (isChainBoundary_single_iff one_ne_zero).2
    ⟨0, isPieceBoundary_zero_of_closed σ h, (smul_zero _).symm⟩

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc

variable (f : Icc (0 : ℝ) 1 → X) (hf : ContMDiff (modelWithCornersEuclideanQuadrant 1) I ∞ f)

/-- The end of a path minus its beginning is a boundary of it. -/
theorem isPieceBoundary_arc_sub :
    IsPieceBoundary (arc f hf) (.single (point I (f 1)) 1 - .single (point I (f 0)) 1) :=
  isPieceBoundary_arc f hf

/-- The sum of the two ends of a path is not a boundary of it: the signs count. -/
theorem not_isPieceBoundary_arc_add :
    ¬ IsPieceBoundary (arc f hf) (.single (point I (f 1)) 1 + .single (point I (f 0)) 1) := by
  intro h
  have h1 := pointSum_boundary_arc h fun _ ↦ 1
  rw [pointSum_add, pointSum_point, pointSum_point] at h1
  norm_num at h1

/-- If the ends of a path differ, no boundary of it lies at its beginning alone. -/
theorem exists_mem_support_of_isChainBoundary_arc (h01 : f 0 ≠ f 1) {b : GeometricChain I X 0}
    (hb : IsChainBoundary b (.single (arc f hf) 1)) :
    ∃ τ ∈ b.support, ¬ range τ.toFun ⊆ {f 0} := by
  classical
  by_contra! h0
  obtain ⟨b', hb', rfl⟩ := (isChainBoundary_single_iff one_ne_zero).1 hb
  have h1 := pointSum_boundary_arc hb' fun x ↦ if x = f 0 then 0 else 1
  rw [if_pos rfl, if_neg h01.symm, ← one_smul ℚ b', pointSum_eq_zero fun τ hτ p ↦
    if_pos (mem_singleton_iff.1 (h0 τ hτ ⟨p, rfl⟩))] at h1
  norm_num at h1

end ComplementaryLemmas.ChainBoundarySanity

end
