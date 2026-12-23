/-
The deformations of a collared boundary.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar

/-!
# The deformations of a collared boundary

In a compact smooth manifold over the half-space the image of a collar deforms onto the boundary,
fixing it, and the identity is homotopic to a map into the interior.

## Main results

* `Knot.CassonGordon.exists_boundary_deformation`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Knot.CassonGordon

/-- **The boundary has a deformation neighbourhood and can be pushed off.** -/
theorem exists_boundary_deformation {m : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    [IsManifold (𝓡∂ (m + 1)) ∞ M] :
    ∃ (N : Set M) (_ : (𝓡∂ (m + 1)).boundary M ⊆ N) (H : C(unitInterval × N, N))
      (P : C(unitInterval × M, M)),
      IsOpen N ∧ (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : M) ∈ (𝓡∂ (m + 1)).boundary M) ∧
      (∀ t (x : N), (x : M) ∈ (𝓡∂ (m + 1)).boundary M → H (t, x) = x) ∧
      (∀ x, P (0, x) = x) ∧ ∀ x, P (1, x) ∉ (𝓡∂ (m + 1)).boundary M := by
  set S := (𝓡∂ (m + 1)).boundary M with hS
  have : CompactSpace S := isCompact_iff_compactSpace.1
    ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact)
  obtain ⟨c, -, hc, hc0, hcint⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have hmem : ∀ q, c q ∈ S → q.1 = halfLineMk 0 := fun q hq => by
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h
    · rw [h, halfLineMk_coord]
    · exact absurd hq ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hcint q.1 q.2 h))
  let e : EuclideanHalfSpace 1 × S ≃ₜ range c := hc.isEmbedding.toHomeomorph
  let Hc : C(unitInterval × (EuclideanHalfSpace 1 × S), EuclideanHalfSpace 1 × S) :=
    ⟨fun q => (halfLineMap (fun t => (1 - (q.1 : ℝ)) * t) q.2.1, q.2.2),
      ((continuous_halfLineMap_family (φ := fun (τ : unitInterval) t => (1 - (τ : ℝ)) * t)
        (by unfold Function.uncurry; fun_prop)).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩
  let φ : ℝ → ℝ → ℝ := fun τ t => t + τ * max 0 (1 - t)
  have hφ : Continuous (Function.uncurry φ) := by unfold φ Function.uncurry; fun_prop
  have hφR : ∀ τ t, 1 ≤ t → φ τ t = t := fun τ t ht => by
    simp [φ, max_eq_left (show 1 - t ≤ 0 by linarith)]
  let P : C(unitInterval × M, M) :=
    ⟨fun q => collarTwist c (φ q.1) q.2,
      (continuous_collarTwist_family hc hφ hφR).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨range c, fun x hx => ⟨_, hc0 ⟨x, hx⟩⟩,
    (e : C(_, _)).comp (Hc.comp ((ContinuousMap.id _).prodMap (e.symm : C(_, _)))), P,
    hc.isOpen_range, fun x => ?_, fun x => ?_, fun t x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨q, rfl⟩ := e.surjective x
    show e (Hc (0, e.symm (e q))) = e q
    rw [e.symm_apply_apply]
    refine congrArg e (Prod.ext ?_ rfl)
    show halfLineMap (fun t => (1 - ((0 : unitInterval) : ℝ)) * t) q.1 = q.1
    simp [halfLineMap]
  · show c (halfLineMap (fun t => (1 - ((1 : unitInterval) : ℝ)) * t) (e.symm x).1, _) ∈ S
    rw [show halfLineMap (fun t => (1 - ((1 : unitInterval) : ℝ)) * t) (e.symm x).1 =
      halfLineMk 0 by simp [halfLineMap], hc0]
    exact Subtype.prop _
  · obtain ⟨q, rfl⟩ := e.surjective x
    show e (Hc (t, e.symm (e q))) = e q
    rw [e.symm_apply_apply]
    refine congrArg e (Prod.ext ?_ rfl)
    show halfLineMap (fun s => (1 - (t : ℝ)) * s) q.1 = q.1
    rw [hmem q hx, halfLineMap, halfLineCoord_mk_of_nonneg le_rfl, mul_zero]
  · show collarTwist c (φ ((0 : unitInterval) : ℝ)) x = x
    rw [collarTwist_congr hc.injective (ψ := id) (fun t _ => by simp [φ]),
      collarTwist_id hc.injective]
    rfl
  · change collarTwist c (φ ((1 : unitInterval) : ℝ)) x ∈ S at hx
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [collarTwist_apply hc.injective] at hx
      have h1 : φ 1 (halfLineCoord q.1) ≤ 0 := by
        have h := congrArg halfLineCoord (hmem _ hx)
        rw [halfLineCoord_mk_of_nonneg le_rfl] at h
        change halfLineCoord (halfLineMk (φ 1 (halfLineCoord q.1))) = 0 at h
        rw [halfLineCoord_mk] at h
        exact max_eq_right_iff.1 h
      simp only [φ, one_mul] at h1
      linarith [le_max_right 0 (1 - halfLineCoord q.1), halfLineCoord_nonneg q.1]
    · rw [collarTwist_of_notMem_range hr] at hx
      exact hr ⟨_, hc0 ⟨x, hx⟩⟩

end Knot.CassonGordon
