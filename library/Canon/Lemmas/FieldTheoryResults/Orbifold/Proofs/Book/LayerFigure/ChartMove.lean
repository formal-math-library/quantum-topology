/-
Moves of a manifold supported in the image of a chart.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Basic

/-!
# Moves supported in a chart

A local diffeomorphism from a vector space carries every homeomorphism supported in a small ball
to one of the manifold, homotopic to the identity by maps fixed outside the image of the ball and
a local diffeomorphism wherever the homeomorphism is one.

## Main results

* `FieldTheoryResults.Orbifold.exists_chartMove`: the moves.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- **Moves supported in a chart.**  The neighbourhood `W` on which they are read in the chart
does not depend on the support. -/
theorem exists_chartMove {c : E → M} (hc : IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ c 0) :
    ∃ W ∈ 𝓝 (0 : E), ∀ U ∈ 𝓝 (c 0), ∃ r > 0,
      IsCompact (c '' closedBall 0 r) ∧ c '' closedBall 0 r ⊆ U ∧
      ∀ e : E ≃ₜ E, (∀ z, z ∉ closedBall 0 r → e z = z) →
        ∃ (Θ : M ≃ₜ M) (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M))),
          (∀ t y, y ∉ c '' closedBall 0 r → G (t, y) = y) ∧
          (∀ z ∈ W, Θ (c z) = c (e z)) ∧
          (∀ y, y ∉ c '' closedBall 0 r → IsLocalDiffeomorphAt J J ∞ Θ y) ∧
          ∀ z ∈ closedBall 0 r, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e z →
            IsLocalDiffeomorphAt J J ∞ Θ (c z) := by
  classical
  obtain ⟨Φ, h0, hΦ⟩ := hc
  set ψ : OpenPartialHomeomorph M E := Φ.toOpenPartialHomeomorph.symm
  refine ⟨Φ.source, Φ.open_source.mem_nhds h0, fun U hU => ?_⟩
  have hmem : Φ.source ∩ c ⁻¹' U ∈ 𝓝 (0 : E) := by
    refine inter_mem (Φ.open_source.mem_nhds h0) ?_
    exact ((Φ.toOpenPartialHomeomorph.continuousAt h0).congr
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds h0)).symm).preimage_mem_nhds hU
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hmem
  set C := closedBall (0 : E) r
  have hC : IsCompact C := isCompact_closedBall _ _
  have hCt : C ⊆ ψ.target := fun z hz => (hball hz).1
  have hcψ : ∀ z ∈ Φ.source, ψ.symm z = c z := fun z hz => (hΦ hz).symm
  have himage : ψ.symm '' C = c '' C := image_congr fun z hz => hcψ z (hCt hz)
  refine ⟨r, hr, himage ▸ hC.image_of_continuousOn (ψ.continuousOn_symm.mono hCt),
    image_subset_iff.2 fun z hz => (hball hz).2, fun e he => ?_⟩
  obtain ⟨Θ, -, hin, hout⟩ :=
    ψ.exists_homeomorph_homotopic_id hC (convex_closedBall _ _) hCt e he
  have keep : ∀ z ∈ C, e z ∈ C := fun z hz => by
    by_contra h
    exact h (by rwa [e.injective (he _ h)])
  -- the segments give the homotopy
  let S : I → E → E := fun s z => z + (s : ℝ) • (e z - z)
  have hSout : ∀ s, ∀ z ∉ C, S s z = z := fun s z hz => by simp [S, he z hz]
  have hcont : Continuous fun p : I × M => if p.2 ∈ ψ.source then ψ.symm (S p.1 (ψ p.2)) else p.2 :=
    ψ.continuous_extend_id hC hCt
      (by have := e.continuous; simp only [S]; fun_prop) hSout
      fun s z hz => (convex_closedBall _ _).add_smul_sub_mem hz (keep z hz) s.2
  let G : (ContinuousMap.id M).Homotopy (Θ : C(M, M)) :=
    { toFun := fun p => if p.2 ∈ ψ.source then ψ.symm (S p.1 (ψ p.2)) else p.2
      continuous_toFun := hcont
      map_zero_left := fun x => by
        by_cases hx : x ∈ ψ.source <;> simp [S, hx, ψ.left_inv]
      map_one_left := fun x => by
        by_cases hx : x ∈ ψ.source
        · obtain ⟨h₁, h₂⟩ := hin x hx
          simp [S, hx, ← h₂, ψ.left_inv h₁]
        · simp [hx, hout x hx] }
  have hfix : ∀ t y, y ∉ c '' C → G (t, y) = y := fun t y hy => by
    show (if y ∈ ψ.source then ψ.symm (S t (ψ y)) else y) = y
    split_ifs with hys
    · rw [hSout t _ fun h => hy (himage ▸ ⟨ψ y, h, ψ.left_inv hys⟩), ψ.left_inv hys]
    · rfl
  have hΘfix : ∀ y, y ∉ c '' C → Θ y = y := fun y hy => (G.apply_one y).symm.trans (hfix 1 y hy)
  have hΘc : ∀ z ∈ Φ.source, Θ (c z) = ψ.symm (e z) := fun z hz => by
    have hz' : c z ∈ ψ.source := hcψ z hz ▸ ψ.map_target hz
    obtain ⟨h₁, h₂⟩ := hin _ hz'
    rw [← ψ.left_inv h₁, h₂, ← hcψ z hz, ψ.right_inv hz]
  have hsrc : ∀ z ∈ Φ.source, e z ∈ Φ.source := fun z hz => by
    by_cases h : z ∈ C
    · exact hCt (keep z h)
    · rwa [he z h]
  refine ⟨Θ, G, hfix, fun z hz => (hΘc z hz).trans (hcψ _ (hsrc z hz)), fun y hy => ?_,
    fun z hz hreg => ?_⟩
  · have hclosed : IsClosed (c '' C) :=
      (himage ▸ hC.image_of_continuousOn (ψ.continuousOn_symm.mono hCt)).isClosed
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl J M ∞).isLocalDiffeomorph y) ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with w hw
    exact (hΘfix w hw).symm
  · have hzs := hCt hz
    have hinv : IsLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ Φ.symm (c z) :=
      Φ.symm.isLocalDiffeomorphAt _ _ _ (hΦ hzs ▸ Φ.map_source hzs)
    have hback : Φ.symm (c z) = z := by rw [hΦ hzs]; exact Φ.left_inv hzs
    have hfwd : IsLocalDiffeomorphAt 𝓘(ℝ, E) J ∞ Φ (e z) :=
      Φ.isLocalDiffeomorphAt _ _ _ (hCt (keep z hz))
    have h₁ : IsLocalDiffeomorphAt J 𝓘(ℝ, E) ∞ (e ∘ Φ.symm) (c z) :=
      hinv.comp _ _ (by rwa [hback])
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h₁.comp _ _ (by rwa [comp_apply, hback])) ?_
    have hys : c z ∈ ψ.source := hcψ z hzs ▸ ψ.map_target hzs
    filter_upwards [ψ.open_source.mem_nhds hys] with w hw
    obtain ⟨g₁, g₂⟩ := hin w hw
    exact ((ψ.left_inv g₁).symm.trans (congrArg ψ.symm g₂)).symm

end FieldTheoryResults.Orbifold
