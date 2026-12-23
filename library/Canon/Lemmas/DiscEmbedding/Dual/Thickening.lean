/-
Thickenings of immersed discs in the interior.
-/
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Thickenings of immersed discs in the interior

An immersed disc in an open set of interior points of a four-manifold extends to a local
diffeomorphism of an open neighbourhood of the disc in `ℂ × ℂ` into that set.

## Main results

* `DiscEmbedding.exists_localDiffeomorph_thickening`: the thickening.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

/-- The linear identification of the plane with `ℂ` which carries the unit disc onto the disc of
radius two. -/
private def doubleDisc : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))

/-- It doubles norms. -/
private theorem norm_doubleDisc (v : EuclideanSpace ℝ (Fin 2)) :
    ‖doubleDisc v‖ = 2 * ‖v‖ := by
  show ‖(2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm v‖ = _
  rw [norm_smul, Real.norm_two, LinearIsometryEquiv.norm_map]

/-- **An immersed disc in the interior has a thickening**, defined near the disc of radius two
and restricting to the disc on its interior. -/
theorem exists_localDiffeomorph_thickening {h : ℂ → M} {O : Set M} (hO : IsOpen O)
    (hOint : O ⊆ (𝓡∂ 4).interior M) (hhO : ∀ x, h x ∈ O)
    (himm : ∀ x ∈ closedBall (0 : ℂ) 2, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ h x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) h x)) :
    ∃ (H : ℂ × ℂ → M) (N : Set (ℂ × ℂ)), IsOpen N ∧ ball (0 : ℂ) 2 ×ˢ ({0} : Set ℂ) ⊆ N ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H z) ∧ MapsTo H N O ∧
      ∀ x ∈ ball (0 : ℂ) 2, H (x, 0) = h x := by
  set f : EuclideanSpace ℝ (Fin 2) → M := h ∘ doubleDisc with hf
  have hmem : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      doubleDisc v ∈ closedBall (0 : ℂ) 2 := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_doubleDisc]
    linarith
  have hat : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ f v ∧
        Injective (mfderiv (𝓡 2) (𝓡∂ 4) f v) := fun v hv => by
    obtain ⟨h1, h2⟩ := himm _ (hmem v hv)
    refine ⟨h1.comp v doubleDisc.contDiff.contMDiff.contMDiffAt, ?_⟩
    rw [hf, mfderiv_comp v (h1.mdifferentiableAt (by simp))
      doubleDisc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, doubleDisc.fderiv]
    exact h2.comp doubleDisc.injective
  have hu : UniqueDiffOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hfint : ∀ v, f v ∉ (𝓡∂ 4).boundary M := fun v hv =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hOint (hhO _)) hv
  obtain ⟨F, hF, hFb, hF0, hFbd⟩ := exists_thickening (f := f)
    (fun v hv => (hat v hv).1.contMDiffWithinAt) (fun v _ h => absurd h (hfint v)) fun v hv => by
      rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu v hv))
        ((hat v hv).1.mdifferentiableAt (by simp))]
      exact (hat v hv).2
  set T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := doubleDisc
  set S : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    ((T.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prodMap
      (T.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) with hS
  have hS' : Bijective S := T.symm.bijective.prodMap T.symm.bijective
  have hball : ∀ {x : ℂ}, x ∈ ball (0 : ℂ) 2 →
      T.symm x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun {x} hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    have h := norm_doubleDisc (T.symm x)
    simp only [T] at h ⊢
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    linarith
  have hFat : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      p.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞ F p ∧
        Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4)
          F p) := fun p hp => by
    have hn : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 p :=
      prod_mem_nhds (closedBall_mem_nhds_of_mem hp) univ_mem
    have h1 := (hF p ⟨ball_subset_closedBall hp, mem_univ _⟩).contMDiffAt hn
    have h2 := hFb p.1 (ball_subset_closedBall hp) p.2
    rw [mfderivWithin_of_mem_nhds hn]
      at h2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1 h2
    exact ⟨h1, h2⟩
  set H : ℂ × ℂ → M := F ∘ S
  set B : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ univ
  have hB : IsOpen B := isOpen_ball.prod isOpen_univ
  have hHat : ∀ z ∈ B, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H z ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) H z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hFat (S z) (hball hz.1)
    refine ⟨h1.comp z S.contDiff.contMDiff.contMDiffAt, ?_⟩
    rw [show H = F ∘ S from rfl, mfderiv_comp z (h1.mdifferentiableAt (by simp))
      S.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, S.fderiv]
    exact h2.comp hS'
  have hN : IsOpen (B ∩ H ⁻¹' O) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hHat z hz).1.continuousAt.continuousWithinAt)
      hB hO
  refine ⟨H, B ∩ H ⁻¹' O, hN, ?_, fun z hz => ?_, fun z hz => hz.2, fun x hx => ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    refine ⟨⟨hx, mem_univ _⟩, ?_⟩
    show F (T.symm x, T.symm 0) ∈ O
    rw [map_zero, hF0 _ (ball_subset_closedBall (hball hx))]
    exact hhO _
  · exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ × ℂ)) (x := z))
      (eventually_of_mem (hB.mem_nhds hz.1) fun y hy => (hHat y hy).1) (hHat z hz.1).2
  · show F (T.symm x, T.symm 0) = h x
    rw [map_zero, hF0 _ (ball_subset_closedBall (hball hx)), hf]
    exact congrArg h (T.apply_symm_apply x)

end DiscEmbedding
