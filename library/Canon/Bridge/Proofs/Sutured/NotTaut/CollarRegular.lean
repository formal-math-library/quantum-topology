/-
Regular heights read in a collar.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Lemmas.Sutured.BoundaryHeight

/-!
# Regular heights in a collar

A height read in a collar is regular at a point where it has a non-zero derivative in some
direction of the collar, a direction along the boundary if the point is on it.  On the boundary a
regular height restricts to a function with regular zeros.

## Main results

* `Sutured.NotTaut.IsCollar.exists_regular`: the criterion in the collar.
* `Sutured.NotTaut.IsRegularHeight.mfderiv_boundary_ne_zero`: regularity on the boundary.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

omit [CompactSpace M] [T2Space M] in
/-- A point of the collar is on the boundary only if its coordinate is zero. -/
theorem IsCollar.fst_eq_of_mem_boundary (hc : IsCollar c)
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (h : c p ∈ (𝓡∂ 3).boundary M) :
    p = (halfLineMk 0, ⟨c p, h⟩) :=
  hc.isOpenEmbedding.injective (hc.apply_zero ⟨c p, h⟩).symm

omit [CompactSpace M] [T2Space M] in
/-- A height with a non-zero derivative in a direction of the collar, along the boundary at the
points on it, is regular there. -/
theorem IsCollar.exists_regular (hc : IsCollar c) {G : M → ℝ}
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G) {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (hv : halfLineCoord p.1 = 0 → v.1 = 0)
    (hd : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (G ∘ c) p v ≠ (0 : ℝ)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), (c p ∈ (𝓡∂ 3).boundary M → w 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c p) w ≠ (0 : ℝ) := by
  rw [mfderiv_comp_apply p ((hG _).mdifferentiableAt (by simp))
    ((hc.isLocalDiffeomorph.contMDiff p).mdifferentiableAt (by simp)) v] at hd
  refine ⟨_, fun h => ?_, hd⟩
  have hp := hc.fst_eq_of_mem_boundary h
  obtain ⟨a, w⟩ := v
  obtain rfl : a = 0 := hv (by rw [hp]; simp)
  rw [hp]
  exact (apply_zero_collar_velocity_pos hc.isLocalDiffeomorph hc.apply_zero ⟨c p, h⟩).2 w

/-- On the boundary a regular height has regular zeros. -/
theorem IsRegularHeight.mfderiv_boundary_ne_zero {G : M → ℝ} (hG : IsRegularHeight G)
    {y : (𝓡∂ 3).boundary M} (hy : G y = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z : (𝓡∂ 3).boundary M => G z) y ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_isCollar M
  obtain ⟨v, hv0, hv⟩ := hG.regular y hy
  obtain ⟨hpos, hzero⟩ := apply_zero_collar_velocity_pos hc.isLocalDiffeomorph hc.apply_zero y
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
  change 0 < (D (halfLineInward, 0)) 0 at hpos
  change ∀ u, (D (0, u)) 0 = 0 at hzero
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ x, D x = v :=
    ((hc.isLocalDiffeomorph (halfLineMk 0, y)).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
  have ha : a = a 0 • halfLineInward := by
    ext k
    fin_cases k
    simp [halfLineInward]
  have hsplit : D (a, w) = a 0 • D (halfLineInward, 0) + D (0, w) := by
    rw [← map_smul, ← map_add]
    exact congrArg D (Prod.ext (by simpa using ha) (by simp))
  have h0 := hv0 y.2
  rw [hsplit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hzero, add_zero,
    mul_eq_zero, or_iff_left hpos.ne'] at h0
  intro h
  refine hv ?_
  have hchain := mfderiv_comp_apply y ((hG.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_boundary_subtypeVal y).mdifferentiableAt (by simp)) w
  have hval := mfderiv_comp_apply y
    ((hc.isLocalDiffeomorph.contMDiff (halfLineMk 0, y)).mdifferentiableAt (by simp))
    ((mdifferentiableAt_const (c := halfLineMk 0)).prodMk
      (mdifferentiableAt_id (I := 𝓡 2) (x := y))) w
  rw [show (c ∘ fun z => (halfLineMk 0, z)) = Subtype.val from funext hc.apply_zero,
    mfderiv_prod_right] at hval
  rw [show G ∘ Subtype.val = fun z : (𝓡∂ 3).boundary M => G z from rfl, h] at hchain
  rw [ha, h0, zero_smul]
  exact ((congrArg _ hval).symm.trans hchain.symm :)

end Sutured.NotTaut
