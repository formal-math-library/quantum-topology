/-
Links are smooth submanifolds, and so are the cylinders over them.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.InstantonFloer.CylinderSurface
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.CurvePairChart

/-!
# Links as smooth submanifolds

## Main result

* `AdditionalLemmas.isSmoothSubmanifold_iUnion_range`: finitely many disjoint circles, smoothly embedded
  in a three-manifold, form a smooth submanifold.
-/

open Set Topology InstantonFloer
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Finitely many disjoint circles, smoothly embedded in a three-manifold, form a smooth submanifold
of codimension two. -/
theorem isSmoothSubmanifold_iUnion_range {n : ℕ} {e : Fin n → Circle → Y}
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    IsSmoothSubmanifold (𝓡 3) (⋃ i, range (e i)) := by
  have hc : ∀ i, IsClosed (range (e i)) := fun i =>
    (isCompact_range (he i).isEmbedding.continuous).isClosed
  refine ⟨isClosed_iUnion_of_finite hc, fun x hx => ?_⟩
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
  let t₀ := Complex.arg z
  have hz : Circle.exp t₀ = z := Circle.exp_arg z
  let γ : ℝ → Y := e i ∘ Circle.exp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := (he i).contMDiff.comp contMDiff_circleExp
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ ≠ 0 := fun h0 => by
    have h1 := mfderiv_comp (g := e i) t₀ (((he i).contMDiff).mdifferentiable (by simp) _)
      (Manifold.mdifferentiableAt_circleExp t₀)
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e i ∘ Circle.exp) t₀ = 0 from h0] at h1
    exact Manifold.circleExpVelocity_ne_zero t₀ ((he i).isImmersion.injective_mfderiv (by simp) _
      ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans
        (map_zero (mfderiv (𝓡 1) (𝓡 3) (e i) (Circle.exp t₀))).symm))
  obtain ⟨φ, hφ, hp, hφ0, δ, hδ, hline⟩ := Manifold.exists_chart_curve hγ hv
  obtain ⟨W, hW, hWV⟩ := (he i).isEmbedding.isInducing.isOpen_iff.1
    (isLocalHomeomorph_circleExp.isOpenMap _ (isOpen_Ioo (a := t₀ - δ) (b := t₀ + δ)))
  let others : Set Y := ⋃ j : {j : Fin n // j ≠ i}, range (e j.1)
  have ho : IsClosed others := isClosed_iUnion_of_finite fun j => hc j.1
  let S : Set Y := (W \ others) ∩ (φ.source ∩ φ ⁻¹' {r : EuclideanSpace ℝ (Fin 3) | |r 0| < δ})
  have hS : IsOpen S := (hW.sdiff ho).inter (φ.isOpen_inter_preimage
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3)).continuous)
      continuous_const))
  have hxS : e i z ∈ S := by
    have h1 : γ t₀ = e i z := congrArg (e i) hz
    refine ⟨⟨?_, fun h => ?_⟩, h1 ▸ hp, ?_⟩
    · change z ∈ e i ⁻¹' W
      rw [hWV]
      exact ⟨t₀, ⟨by linarith, by linarith⟩, hz⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd j.2) hj ⟨z, rfl⟩
    · change |φ (e i z) 0| < δ
      rw [← h1, hφ0]
      simpa using hδ
  refine ⟨φ.restrOpen S hS, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas hφ).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left), ⟨hxS.2.1, hxS⟩,
    fun y hy => ?_⟩
  have h3 : (∀ j : Fin 3, 3 ≤ j.val + 2 → (𝓡 3) (φ.restrOpen S hS y) j = 0) ↔
      φ y 1 = 0 ∧ φ y 2 = 0 := by
    simp [Fin.forall_fin_succ]
  rw [h3]
  constructor
  · intro h
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact hy.2.1.2 (mem_iUnion.2 ⟨⟨j, hji⟩, w, hw⟩)
    have h4 : w ∈ e j ⁻¹' W := by
      rw [mem_preimage, hw]
      exact hy.2.1.1
    rw [hWV] at h4
    obtain ⟨s, hs, rfl⟩ := h4
    have h5 := (hline (s - t₀) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2
    rw [add_sub_cancel] at h5
    rw [← hw, show e j (Circle.exp s) = γ s from rfl, h5]
    simp
  · rintro ⟨h1, h2⟩
    have h0 : |φ y 0| < δ := hy.2.2.2
    have heq : φ (γ (t₀ + φ y 0)) = φ y := by
      rw [(hline _ h0).2]
      ext k
      fin_cases k <;> simp [h1, h2]
    rw [← φ.injOn (hline _ h0).1 hy.1 heq]
    exact mem_iUnion.2 ⟨i, Circle.exp _, rfl⟩

end AdditionalLemmas
