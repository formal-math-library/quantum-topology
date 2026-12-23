/-
Copies of a closed 3-manifold bounding with a map.
-/
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.CassonGordon.Bordism.Transfer
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Copies bounding with a map

If the bordism class of a map of a closed oriented 3-manifold is killed by `r`, then `r` copies of
the manifold bound a compact oriented 4-manifold over which the map extends, and fundamental cycles
may be chosen with the boundary of that of the filling the sum of those of the copies, up to a
boundary in the boundary.

## Main results

* `Knot.CassonGordon.exists_boundingCopies`.
-/

open CategoryTheory Simplicial AlgebraicTopology Topology
open scoped Manifold ContDiff
open Set Function BordismB Knot.IsZeroSurgeryOfLift

noncomputable section

namespace Knot.CassonGordon

/-- **Copies bounding with a map.** -/
theorem exists_boundingCopies (N : ClosedOrientedManifold 3) {Y : Type} [TopologicalSpace Y]
    (F : C(N.carrier, Y)) {r : ℕ} (h : r • SingularBordismGroup.mk F = 0) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (G : C(W, Y))
      (g : Fin r → C(N.carrier, W)) (z : singularChain W 4) (zN : singularChain N.carrier 3)
      (b : singularChain W 4), T2Space W ∧ CompactSpace W ∧
      Injective (fun x : Fin r × N.carrier => g x.1 x.2) ∧
      range (fun x : Fin r × N.carrier => g x.1 x.2) = (𝓡∂ 4).boundary W ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Manifold.IsFundamentalCycle oW z ∧ Manifold.IsFundamentalCycle N.orientation zN ∧
      b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4 ∧
      singularChainBoundary W 4 z = (∑ j, chainImage (g j) zN) + singularChainBoundary W 4 b ∧
      ∀ j x, G (g j x) = F x := by
  obtain ⟨P, ι, hP, hzs, hιi, hιs, hιd, -, hι, hmk⟩ := exists_copies N r
  have h0 : SingularBordismGroup.mk (emptyMap Y 3) = SingularBordismGroup.mk (F.comp hP) := by
    have h1 := congrArg (SingularBordismGroup.map F) hmk
    rw [map_nsmul, SingularBordismGroup.map_mk, SingularBordismGroup.map_mk,
      ContinuousMap.comp_id, h] at h1
    rw [h1, SingularBordismGroup.mk_emptyMap]
  obtain ⟨W, G, -, hG⟩ := SingularBordismGroup.mk_eq_mk_iff.1 h0
  obtain ⟨zN, hzN⟩ := N.exists_isFundamentalCycle
  obtain ⟨zP, hzP⟩ := P.exists_isFundamentalCycle
  obtain ⟨zE, hzE⟩ := (ClosedOrientedManifold.empty 3).exists_isFundamentalCycle
  obtain ⟨z, hz, hdz⟩ := BordismB.exists_isFundamentalCycle_boundary_eq W hzE hzP
  obtain ⟨zs, hzs', rfl⟩ := hzs zP hzP
  choose w hw using fun i => Manifold.IsFundamentalCycle.exists_boundary_eq_sub hzN (hzs' i)
  let g : Fin r → C(N.carrier, W.carrier) := fun i => W.outEnd.comp (ι i)
  have hrange : range W.outEnd = (𝓡∂ 4).boundary W.carrier := by
    rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨x, -⟩
    exact isEmptyElim x
  refine ⟨W.carrier, inferInstance, inferInstance, inferInstance, W.orientation, G, g, z, zN,
    ∑ i, singularChainPush 4 (g i) (w i), inferInstance, inferInstance, ?_, ?_, fun j => ?_, hz,
    hzN, ?_, ?_, fun j x => ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ he
    obtain ⟨rfl, rfl⟩ := hιi i j x y (Prod.ext_iff.1 (W.injective_outCollar he)).2
    rfl
  · rw [← hrange]
    ext v
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact ⟨ι i x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨i, x, rfl⟩ := hιs y
      exact ⟨(i, x), rfl⟩
  · refine ⟨(BordismB.contMDiff_outEnd W).comp fun x => (hιd j x).contMDiffAt, fun x => ?_⟩
    rw [show ⇑(g j) = W.outEnd ∘ ι j from rfl, mfderiv_comp x
      ((BordismB.contMDiff_outEnd W).mdifferentiable (by simp) _)
      ((hιd j x).mdifferentiableAt (by simp))]
    exact (BordismB.injective_mfderiv_outEnd W _).comp
      ((hιd j x).bijective_mfderiv (by simp)).1
  · refine Submodule.sum_mem _ fun i _ =>
      singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) _
    rw [← hrange]
    exact ⟨ι i x, rfl⟩
  · rw [hdz, map_sum, map_sum, show zE = 0 from Finsupp.ext fun σ =>
        isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0)), map_zero, sub_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainBoundary_singularChainPush, hw, map_sub, ← singularChainPush_comp]
    exact (add_sub_cancel (singularChainPush 3 (g i) zN) _).symm
  · exact (hG (ι j x)).trans (congrArg F (hι j x))

end Knot.CassonGordon
