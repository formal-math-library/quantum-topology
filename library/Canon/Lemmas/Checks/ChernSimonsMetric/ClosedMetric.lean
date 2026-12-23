/-
The Chern–Simons invariant of a closed hyperbolic 3-manifold and that of its metric.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.MetricFrames
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Manifold.GravitationalChernSimons

/-!
# The Chern–Simons invariant of a closed hyperbolic 3-manifold

On a closed manifold there are no cusps, so every orthonormal frame computes the invariant of
`Hyperbolic.IsChernSimonsInvariant`.  It is `-π² r`, where
`r = (1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` is the Chern–Simons integral of the Levi-Civita
connection in any framing, and framings exist.

## Main results

* `Checks.ChernSimonsMetric.isChernSimonsInvariant_iff_of_isGravitationalChernSimons`,
  `Checks.ChernSimonsMetric.isChernSimonsInvariant_iff_or_neg`: the value of the invariant.
* `Checks.ChernSimonsMetric.exists_isGravitationalChernSimons`: framings exist.
-/

open Set Manifold Hyperbolic
open scoped MatrixGroups Manifold ContDiff Real

noncomputable section

namespace Checks.ChernSimonsMetric

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (S : CompleteStructure X)

/-- A structure on a compact space has finite volume. -/
theorem volume_ne_top_of_compactSpace : S.volume ≠ ⊤ := by
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  exact ((S.volume_le_of_forall_exists_mem hK.measurableSet hcov).trans_lt hK.measure_lt_top).ne

/-- A structure on a compact space has no cusps. -/
theorem not_isCuspHoroball_of_compactSpace (B : SL(2, ℂ)) : ¬ S.IsCuspHoroball B := by
  rintro ⟨-, γ, γ', w, w', hw, -, hli, hmem⟩
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  obtain ⟨T, -, hT⟩ := S.exists_forall_lt_t_apply_notMem (m := ⟨γ, ((hmem γ).2
    (Subgroup.subset_closure (mem_insert _ _))).1⟩) (by simpa using hli.ne_zero 0) hw hK
  obtain ⟨δ, hδ, hδK⟩ := hcov (moebius B (verticalLine 0 T))
  exact hT (verticalLine 0 T) ((lt_add_one T).trans_le (Real.add_one_le_exp T)) δ hδ hδK

end Compact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  {o : Manifold.Orientation (𝓡 3) M}

/-- An orthonormal frame is the Gram–Schmidt frame of a framing. -/
theorem exists_isGramSchmidtFrame {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (horth : ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    ∃ f, IsGramSchmidtFrame h f e := by
  let f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (he.toBasisAt (mem_univ x)) (Equiv.refl _)
  have hf : ∀ x i, f x (EuclideanSpace.single i 1) = e i x := fun x i => by
    rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
    exact (Module.Basis.equiv_apply _ _ _ _).trans (he.toBasisAt_coe (mem_univ x) i)
  refine ⟨f, fun x i => ⟨horth x i, Submodule.subset_span ⟨i, mem_Iic.2 le_rfl, hf x i⟩, ?_⟩⟩
  rw [hf, horth, if_pos rfl]
  exact one_pos

variable [T2Space M] [CompactSpace M] {f : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
  TangentSpace (𝓡 3) x} {r : ℝ}

/-- **The Chern–Simons invariant of a closed hyperbolic 3-manifold is that of its metric**: modulo
`π²` it is `-π²` times the integral `(1/8π²) ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` of the Levi-Civita
connection in any framing. -/
theorem isChernSimonsInvariant_iff_of_isGravitationalChernSimons (hS : S.IsPositive o)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
    (hr : IsGravitationalChernSimons o h f r) (c : ℝ) :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = n * π ^ 2 - π ^ 2 * r := by
  obtain ⟨e, hfe, he, hre⟩ := hr
  have h1 : π ^ 2 * r =
      1 / 8 * integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he)) := by
    rw [hre]
    field_simp
  rw [h1]
  exact isChernSimonsInvariant_iff_of_isPositive hS (volume_ne_top_of_compactSpace S) hΦ
    (fun x i => (hfe x i).1) he fun B hB => absurd hB (not_isCuspHoroball_of_compactSpace S B)

variable [ConnectedSpace M]

/-- The same for a metric of curvature `-1` on a closed manifold, without a chosen hyperbolic
structure: the structure of the metric is positive for one of the two orientations. -/
theorem isChernSimonsInvariant_iff_or_neg (hh : Riemannian.HasConstantCurvature h (-1))
    (hr : IsGravitationalChernSimons o h f r) :
    (∀ c, IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = n * π ^ 2 - π ^ 2 * r) ∨
      ∀ c, IsChernSimonsInvariant (-o) c ↔ ∃ n : ℤ, c = n * π ^ 2 + π ^ 2 * r := by
  obtain ⟨S, -, hΦ⟩ := CompleteStructure.exists_smooth_of_hasConstantCurvature h
    (Riemannian.IsComplete.of_compactSpace h) hh
  refine (isPositive_or_isPositive_neg o hΦ).imp
    (fun hS => isChernSimonsInvariant_iff_of_isGravitationalChernSimons hS hΦ hr) fun hS c => ?_
  obtain ⟨e, hfe, he, hre⟩ := hr
  have hr' : IsGravitationalChernSimons (-o) h f (-r) :=
    ⟨e, hfe, he, by rw [hre, integral_orientation_neg, mul_neg]⟩
  simpa only [mul_neg, sub_neg_eq_add] using
    isChernSimonsInvariant_iff_of_isGravitationalChernSimons hS hΦ hr' c

/-- **Framings exist** on a closed orientable hyperbolic 3-manifold. -/
theorem exists_isGravitationalChernSimons (o : Manifold.Orientation (𝓡 3) M)
    (hh : Riemannian.HasConstantCurvature h (-1)) :
    ∃ f r, IsGravitationalChernSimons o h f r := by
  obtain ⟨S, -, hΦ⟩ := CompleteStructure.exists_smooth_of_hasConstantCurvature h
    (Riemannian.IsComplete.of_compactSpace h) hh
  obtain ⟨e, he, horth, -⟩ := exists_orthonormal_frame
    ((isPositive_or_isPositive_neg o hΦ).elim (·.isOriented) (·.isOriented))
    (volume_ne_top_of_compactSpace S) hΦ
  obtain ⟨f, hf⟩ := exists_isGramSchmidtFrame he horth
  exact ⟨f, _, e, hf, he, rfl⟩

end Checks.ChernSimonsMetric

end
