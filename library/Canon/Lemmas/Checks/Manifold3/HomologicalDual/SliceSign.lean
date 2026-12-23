/-
The sign of a chart in which an oriented surface is a slice of an oriented 3-manifold.
-/
import Canon.Lemmas.FurtherTheory.CutAlongSurface.SliceChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollarSign
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# The sign of a slice chart

A map of `E × ℝ` that keeps `E × 0` and its two sides has the local degree of its restriction to
`E × 0`.  So two charts of an oriented 3-manifold in which an oriented surface is a slice and which
have the same side above the surface compare the two orientations in the same way.

## Main results

* `Checks.HomologicalDual.isOrientationPreservingAt_of_keeps_sides`: the local degree.
* `Checks.HomologicalDual.mul_eq_mul_of_keeps_sides`: the comparison of the orientations.
-/

open AlgebraicTopology Set Topology Filter TopManifold FurtherTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

/-- A map that keeps a hyperplane and its two sides has local degree one when its restriction to the
hyperplane has. -/
theorem isOrientationPreservingAt_of_keeps_sides {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : E × ℝ → E × ℝ} {τ : E → E} {u : E}
    (hτ : IsOrientationPreservingAt τ u) (hT : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), ContinuousAt T q)
    (h0 : ∀ᶠ v in 𝓝 u, T (v, 0) = (τ v, 0))
    (hs : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), (0 < q.2 → 0 < (T q).2) ∧ (q.2 < 0 → (T q).2 < 0)) :
    IsOrientationPreservingAt T (u, 0) := by
  refine (hτ.prodMap_id (0 : ℝ)).of_segment_ne_zero hT ?_
  have hfst : Tendsto Prod.fst (𝓝 (u, (0 : ℝ))) (𝓝 u) := continuous_fst.tendsto _
  filter_upwards [hs, hfst.eventually h0,
    hfst.eventually (eventually_nhdsWithin_iff.1 hτ.eventually_ne)] with q hq hq0 hqne hne t ht h
  rw [h0.self_of_nhds] at h
  have h2 : (1 - t) * q.2 + t * (T q).2 = 0 := by simpa using congrArg Prod.snd h
  have hq2 : q.2 = 0 := by
    rcases lt_trichotomy q.2 0 with h3 | h3 | h3
    · have h4 := hq.2 h3
      rcases eq_or_lt_of_le ht.1 with h5 | h5
      · rw [← h5] at h2
        linarith
      · nlinarith [mul_neg_of_pos_of_neg h5 h4, mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 h3.le)]
    · exact h3
    · have h4 := hq.1 h3
      rcases eq_or_lt_of_le ht.1 with h5 | h5
      · rw [← h5] at h2
        linarith
      · nlinarith [mul_pos h5 h4, mul_nonneg (sub_nonneg.2 ht.2) h3.le]
  obtain ⟨v, r⟩ := q
  obtain rfl : r = 0 := hq2
  rw [hq0] at h
  have h1 : (1 - t) • (τ v - τ u) + t • (τ v - τ u) = 0 := congrArg Prod.fst h
  rw [← add_smul, sub_add_cancel, one_smul, sub_eq_zero] at h1
  exact hqne (fun h => hne (Prod.ext h rfl)) h1

section Sign

variable {H H' N W : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace N]
  [TopologicalSpace W] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H N]
  [IsManifold I 1 N] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'} [ChartedSpace H' W]
  [IsManifold J 1 W] {o : Manifold.Orientation I N} {oW : Manifold.Orientation J W}
  (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)

/-- **Two parametrisations with the same sides.**  Let `f₁` and `f₂` be parametrisations of a
3-manifold that differ by a map of `ℝ² × ℝ` which keeps `ℝ² × 0` and its sides, and `g₁` and `g₂`
parametrisations of a surface that differ by the restriction of this map.  Then the product of the
local signs of `f₁` and `g₁` is that of `f₂` and `g₂`. -/
theorem mul_eq_mul_of_keeps_sides {f₁ f₂ : EuclideanSpace ℝ (Fin 2) × ℝ → N}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → W}
    {T : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)}
    {D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hD : IsOpen D) (hfc : ContinuousOn f₁ D)
    (hfi : InjOn f₁ D) (hu : (u, (0 : ℝ)) ∈ D) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hgc : ContinuousOn g₁ U) (hgi : InjOn g₁ U) (huU : u ∈ U) (hτc : ContinuousOn τ U)
    (hτi : InjOn τ U) (hT : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), ContinuousAt T q)
    (h0 : ∀ᶠ v in 𝓝 u, T (v, 0) = (τ v, 0))
    (hs : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), (0 < q.2 → 0 < (T q).2) ∧ (q.2 < 0 → (T q).2 < 0))
    (hf : ∀ᶠ q in 𝓝 (u, (0 : ℝ)), f₂ (T q) = f₁ q) (hg : ∀ᶠ v in 𝓝 u, g₂ (τ v) = g₁ v)
    {s₁ s₂ t₁ t₂ : ℤ} (hs₁ : o.HasLocalSign (f₁ ∘ L) (L.symm (u, 0)) s₁)
    (hs₂ : o.HasLocalSign (f₂ ∘ L) (L.symm (τ u, 0)) s₂) (ht₁ : oW.HasLocalSign g₁ u t₁)
    (ht₂ : oW.HasLocalSign g₂ (τ u) t₂) : s₁ * t₁ = s₂ * t₂ := by
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsOrientationPreservingAt (A ∘ τ) u := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    rcases LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp) hU hτc hτi huU
      ((ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv) (by
        change LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0
        rw [SphereDegree.det_reflection_orthogonal_singleton hv]
        norm_num) with h | h
    · exact ⟨.refl ℝ _, h⟩
    · exact ⟨_, h⟩
  obtain ⟨d, hd⟩ := FurtherProofs.InstantonKnot.exists_linearSign A.symm.toLinearEquiv
  have h1 : t₁ = d * t₂ := ht₁.unique hU hgc hgi huU
    (FurtherProofs.InstantonKnot.hasLocalSign_of_factor A.symm hd hA
      (by simpa using ht₂) (hg.mono fun v hv => by simpa using hv))
  let P : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    A.prodCongr (.refl ℝ ℝ)
  have hP : IsOrientationPreservingAt (P ∘ T) (u, 0) := by
    refine isOrientationPreservingAt_of_keeps_sides hA ?_ ?_ ?_
    · exact hT.mono fun q hq => P.continuous.continuousAt.comp hq
    · exact h0.mono fun v hv => by simp [hv, P]
    · exact hs.mono fun q hq => hq
  let B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    L.trans (P.symm.trans L.symm)
  have hdet : LinearMap.det B.toLinearEquiv.toLinearMap =
      LinearMap.det A.symm.toLinearEquiv.toLinearMap := by
    refine (LinearMap.det_conj (A.symm.toLinearEquiv.toLinearMap.prodMap .id)
      L.symm.toLinearEquiv).trans ?_
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hL : Tendsto L (𝓝 (L.symm (u, 0))) (𝓝 (u, 0)) := L.continuous.tendsto' _ _ (by simp)
  have h2 : s₁ = d * s₂ := by
    refine hs₁.unique (hD.preimage L.continuous) (hfc.comp L.continuous.continuousOn fun _ h => h)
      (fun v hv w hw h => L.injective (hfi hv hw h)) (by simpa using hu)
      (FurtherProofs.InstantonKnot.hasLocalSign_of_factor (f := f₂ ∘ L) B (hdet ▸ hd)
        (hP.conj L.symm) ?_ ?_)
    · simpa [B, h0.self_of_nhds] using hs₂
    · filter_upwards [hL.eventually hf] with z hz
      simpa [B] using hz
  have hd2 : d * d = 1 := by
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  rw [h1, h2]
  linear_combination s₂ * t₂ * hd2

end Sign

end Checks.HomologicalDual
