import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided


noncomputable section

namespace Manifold.CubeTangleFurtherChecks

open Set
open scoped Manifold ContDiff

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]

theorem finrank_euclideanNormalBundle (T : CubeTangle n k M) (p : M) :
    Module.finrank ℝ
      (EuclideanNormalBundle (modelWithCornersEuclideanQuadrant n) (n + k) T.toFun p) = k := by
  change Module.finrank ℝ ↥(normalSpace (modelWithCornersEuclideanQuadrant n)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p) = k
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) :=
    LinearMap.range <| ContinuousLinearMap.toLinearMap
      (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        T.toFun p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k))) with hK
  have hr : Module.finrank ℝ K = n :=
    (LinearMap.finrank_range_of_inj (f := ContinuousLinearMap.toLinearMap
      (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        T.toFun p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k))))
      (T.mfderiv_injective p)).trans finrank_euclideanSpace_fin
  have h := Submodule.finrank_add_finrank_orthogonal K
  rw [hr, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ ↥Kᗮ = k
  omega

theorem bijective_mkQ_normalSpace (T : CubeTangle n k M) (p : M) :
    Function.Bijective fun v : normalSpace (modelWithCornersEuclideanQuadrant n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p =>
      (LinearMap.range <| ContinuousLinearMap.toLinearMap
        (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
          T.toFun p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)))).mkQ
        (v.1 : EuclideanSpace ℝ (Fin (n + k))) := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) :=
    LinearMap.range <| ContinuousLinearMap.toLinearMap
      (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        T.toFun p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k))) with hK
  have hc : IsCompl K Kᗮ := Submodule.isCompl_orthogonal K
  have e := (Submodule.quotientEquivOfIsCompl K Kᗮ hc).symm.bijective
  have hfun : (fun v : Kᗮ => K.mkQ (v : EuclideanSpace ℝ (Fin (n + k)))) =
      (Submodule.quotientEquivOfIsCompl K Kᗮ hc).symm := by
    funext v
    rw [Submodule.quotientEquivOfIsCompl_symm_apply]
    rfl
  rw [← hfun] at e
  exact e

theorem lastCoords_of_le_one (hn : n ≤ 1) (T : CubeTangle n k M) (p : M) (i : Fin (n + k))
    (hi : n + k - (chartAt (EuclideanQuadrant n) p).cornerIndex p ≤ i.val) :
    T.toFun p i = 0 ∨ T.toFun p i = 1 := by
  have hc := T.corner p
  set S := Finset.univ.filter fun i : Fin (n + k) =>
    k ≤ i.val ∧ (T.toFun p i = 0 ∨ T.toFun p i = 1) with hS
  have hil := i.isLt
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0] at hc
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
  have hs' := (Finset.mem_filter.1 hs).2
  have hsl := s.isLt
  have hsub : S ⊆ {s} := by
    intro t ht
    have ht' := (Finset.mem_filter.1 ht).2
    have htl := t.isLt
    rw [Finset.mem_singleton]
    exact Fin.ext (by omega)
  have h1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (Finset.card_singleton s).le
  have his : i = s := Fin.ext (by omega)
  rw [his]
  exact hs'.2

end Manifold.CubeTangleFurtherChecks
