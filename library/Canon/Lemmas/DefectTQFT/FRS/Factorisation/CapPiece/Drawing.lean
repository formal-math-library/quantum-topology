/-
Drawing in the window of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoxSquare
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Window

/-!
# Drawing in the window of a cap

A positively oriented embedding of a window into a surface is a drawing map on the open convex
parts of the window, takes pairs of positive area to positive pairs and open sets to open sets.

## Main results

* `DefectTQFT.FRS.CapPiece.isDrawingMap_window`, `DefectTQFT.FRS.CapPiece.isOpen_image_window`.
* `DefectTQFT.FRS.CapPiece.isPositivePair_mfderiv`,
  `DefectTQFT.FRS.CapPiece.mfderivWithin_comp_curve`: pairs and velocities.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {Ψ : Plane → X}

/-- A linear map multiplies areas by the area of the images of the axes. -/
theorem area_eq_mul_area (L : Plane →L[ℝ] Plane) (u v : Plane) :
    area (L u) (L v) =
      area (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) * area u v := by
  have hd : ∀ w : Plane, w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 :=
    fun w => by ext i; fin_cases i <;> simp
  conv_lhs => rw [hd u, hd v]
  simp only [area, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- On an open convex part of the window it is a drawing map. -/
theorem isDrawingMap_window {U : Set Plane} (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hΨ : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) (hinj : InjOn Ψ U) :
    IsDrawingMap Ψ U where
  convex := hc
  nonempty_interior := by rwa [hU.interior_eq]
  smooth z hz := (hΨ z hz).contMDiffAt.contMDiffWithinAt
  injOn := hinj
  injective_deriv z hz := by
    rw [mfderivWithin_of_isOpen hU hz,
      ← (hΨ z hz).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hΨ z hz).mfderivToContinuousLinearEquiv (by simp)).injective

/-- Where the axes go to a positive pair, so does every positive area. -/
theorem isPositivePair_mfderiv [IsManifold (𝓡∂ 2) ∞ X] {o : Manifold.Orientation (𝓡∂ 2) X}
    {z : Plane} (hpos : IsPositivePair o (Ψ z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 0 1))
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z (EuclideanSpace.single 1 1)))
    {u v : Plane} (huv : 0 < area u v) :
    IsPositivePair o (Ψ z) (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z u)
      (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z v) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o (Ψ z)
  set L : Plane →L[ℝ] Plane := mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z
  have h : 0 < σ * area (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) :=
    (hσ _ _).1 hpos
  refine (hσ _ _).2 ?_
  show 0 < σ * area (L u) (L v)
  rw [area_eq_mul_area, ← mul_assoc]
  exact mul_pos h huv

/-- The velocity of a plane curve in the surface. -/
theorem mfderivWithin_comp_curve {z : Plane} {f : ℝ → X} {γ : ℝ → Plane} {S : Set ℝ} {t : ℝ}
    {v : Plane} (hz : γ t = z) (hΨ : IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z)
    (hS : UniqueDiffWithinAt ℝ S t) (hγ : HasDerivWithinAt γ v S t)
    (heq : f =ᶠ[𝓝[S] t] Ψ ∘ γ) (ht : f t = Ψ (γ t)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f S t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ z v := by
  subst hz
  rw [heq.mfderivWithin_eq ht,
      ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
    t hγ.hasFDerivWithinAt.hasMFDerivWithinAt).mfderivWithin hS.uniqueMDiffWithinAt]
  show mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ (γ t) (ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Open sets of the window go to open sets. -/
theorem isOpen_image_window
    (hΨ : ∀ z ∈ box, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) {V : Set Plane}
    (hV : IsOpen V) (hVb : V ⊆ box) : IsOpen (Ψ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨Φ, hzΦ, heq⟩ := hΨ z (hVb hz)
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hV.inter Φ.open_source) inter_subset_right).mem_nhds ⟨z, ⟨hz, hzΦ⟩, (heq hzΦ).symm⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.1, heq hw.2⟩

end DefectTQFT.FRS.CapPiece

end
