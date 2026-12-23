/-
Maps of space into an oriented piece keep the local classes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece

/-!
# Space mapped into an oriented piece

An injective smooth map of an open part of space into an oriented piece which preserves the
orientation carries the classes of space to those of the manifold.

## Main results

* `FiniteTypeFoundations.IsOrientedPiece.carries_comp`.
-/

open AlgebraicTopology Set Filter Topology TopManifold Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

variable {W : Type} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
  {oW : Manifold.Orientation (𝓡 3) W} {M : Type} [TopologicalSpace M]
  {o : TopManifold.Orientation 3 M} {j : W → M}

/-- **Space mapped into a piece.**  An injective map of an open part of space into an oriented
piece, differentiable and orientation preserving at a point, carries the class of space there to
the local class of the manifold. -/
theorem IsOrientedPiece.carries_comp [T2Space M] (h : IsOrientedPiece oW o j) {φ : Space → W}
    {O : Set Space} (hO : IsOpen O) {v : Space} (hv : v ∈ O) (hc : ContinuousOn φ O)
    (hi : InjOn φ O) (hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ v)
    (hp : (Manifold.Orientation.euclidean 3).PreservesAt oW φ v) :
    Carries spaceClass (localClass o) (j ∘ φ) v := by
  set e := extChartAt (𝓡 3) (φ v) with he
  set U : Set Space := O ∩ φ ⁻¹' e.source
  have hU : IsOpen U := hc.isOpen_inter_preimage hO (isOpen_extChartAt_source (φ v))
  have hvU : v ∈ U := ⟨hv, mem_extChartAt_source _⟩
  have hFc : ContinuousOn (e ∘ φ) U :=
    (continuousOn_extChartAt (φ v)).comp (hc.mono inter_subset_left) fun x hx => hx.2
  have hFi : InjOn (e ∘ φ) U := e.injOn.comp (hi.mono inter_subset_left) fun x hx => hx.2
  let L : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) φ v
  have hFd : HasFDerivAt (e ∘ φ) L v := by
    have h0 := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ] at h0
    exact hasFDerivWithinAt_univ.1 h0
  obtain ⟨hpos, hneg⟩ := carries_spaceClass_of_hasFDerivAt hU hvU hFc hFi hFd
  obtain ⟨k₁, k₂⟩ := h.carries (φ v)
  obtain ⟨A, hA, hor⟩ := hp
  let B : Space ≃ₗ[ℝ] Space := A
  have hBL : (B : Space →ₗ[ℝ] Space) = L := LinearMap.ext hA
  let std : Orientation ℝ Space (Fin (finrank ℝ Space)) :=
    Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm) spaceOrientation
  have hor' : Orientation.reindex ℝ Space (finCongr B.finrank_eq)
      (Orientation.map (Fin (finrank ℝ Space)) B std) = oW.toFun (φ v) := hor
  have hev : (j ∘ e.symm) ∘ (e ∘ φ) =ᶠ[𝓝 v] j ∘ φ :=
    eventually_of_mem (hU.mem_nhds hvU) fun x hx => congrArg j (e.left_inv hx.2)
  rcases reindex_eq_spaceOrientation_or (oW.toFun (φ v)) with hω | hω
  · have hw : oW.toFun (φ v) = std := by
      refine (Equiv.apply_eq_iff_eq
        (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin))).1 ?_
      rw [hω]
      exact (reindex_reindex_finCongr _ _).symm
    rw [hw] at hor'
    have hdet :=
      (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq std).1 hor'
    rw [hBL] at hdet
    exact ((hpos hdet).comp (k₁ hω)).congr hev
  · have hw : oW.toFun (φ v) = -std := by
      refine (Equiv.apply_eq_iff_eq
        (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin))).1 ?_
      rw [hω, Orientation.reindex_neg]
      exact congrArg Neg.neg (reindex_reindex_finCongr _ _).symm
    rw [hw] at hor'
    have hdet :=
      (Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff B B.finrank_eq std).1 hor'
    rw [hBL] at hdet
    have h1 := (hneg hdet).comp (k₂ hω).neg
    rw [neg_neg] at h1
    exact h1.congr hev

end FiniteTypeFoundations

end
