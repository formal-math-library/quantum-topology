/-
Sums with `S² × S²` exist.
-/
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Sums with the product of two spheres exist

A bordism of dimension four with an interior point has an interior sum with `S² × S²`: a chart at
the point gives one ball, a chart in the summand the other, and one of the two is reflected when
their orientations agree.

## Main results

* `BordismB.exists_isSphereProductSum`: a bordism with an interior point has such a sum.
* `BordismB.exists_isSphereProductSum_sphere`: the 4-sphere has one.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An interior point is the centre of an embedded copy of the model vector space. -/
theorem exists_interiorBallChart {x : M} (hx : I.IsInteriorPoint x) :
    ∃ i : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i ∧ Injective i := by
  let e := extChartAt I x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior (s := e.target)) (e x)
    (ModelWithCorners.isInteriorPoint_iff.1 hx)
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
    { toFun := e.symm
      invFun := e
      source := interior e.target
      target := e.source ∩ e ⁻¹' interior e.target
      map_source' := fun y hy => ⟨e.map_target (interior_subset hy), by
        rw [mem_preimage, e.right_inv (interior_subset hy)]; exact hy⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun _ hy => e.right_inv (interior_subset hy)
      right_inv' := fun _ hy => e.left_inv hy.1
      open_source := isOpen_interior
      open_target := by
        show IsOpen ((extChartAt I x).source ∩ _)
        rw [extChartAt_source I]
        exact isOpen_extChartAt_preimage x isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x).mono interior_subset
      contMDiffOn_invFun := (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => by
        rw [← extChartAt_source I]
        exact hy.1 }
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hmem : ∀ v, φ v ∈ interior e.target := fun v => hsub (by
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this)
  refine ⟨e.symm ∘ φ, fun v => IsLocalDiffeomorphAt.comp _ _
    ((partialDiffeomorphUnivBall (e x) hr).isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (by simp [partialDiffeomorphUnivBall]))
    (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (hmem v)), fun v w h => ?_⟩
  exact φ.injOn (by simp [φ]) (by simp [φ])
    (e.symm.injOn (interior_subset (hmem v)) (interior_subset (hmem w)) h)

end Manifold

namespace BordismB

/-- A bordism with an interior point has a sum with `S² × S²`, formed in its interior. -/
theorem exists_isSphereProductSum {A B : ClosedOrientedManifold 3} (W : BordismB A B)
    {x : W.carrier} (hx : (𝓡∂ 4).IsInteriorPoint x) : ∃ V, W.IsSphereProductSum V := by
  obtain ⟨S, ψ, hψ⟩ := exists_sphereProductModel
  let y : S.carrier := ψ.symm (⟨EuclideanSpace.single 0 1, by simp⟩,
    ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hy : (𝓡∂ 4).IsInteriorPoint y := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact notMem_boundary_of_closed S y
  obtain ⟨i₁, h₁, h₁i⟩ := Manifold.exists_interiorBallChart hx
  obtain ⟨i₂, h₂, h₂i⟩ := Manifold.exists_interiorBallChart hy
  obtain ⟨c, hc⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) h₁ W.orientation
  obtain ⟨d, hd⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) h₂ S.orientation
  obtain ⟨k, hk, hki, hkr⟩ : ∃ k : EuclideanSpace ℝ (Fin 4) → S.carrier,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ k ∧ Injective k ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c).Reverses
          S.orientation k := by
    rcases _root_.Orientation.eq_or_eq_neg d c (Fintype.card_fin _) with rfl | rfl
    · have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
      let r := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
      have hrd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ r :=
        r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
      refine ⟨i₂ ∘ r, fun v => IsLocalDiffeomorphAt.comp _ _ (hrd v) (h₂ _),
        h₂i.comp r.injective, fun v => Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hd (r v))) ⟨r.toLinearEquiv,
            fun u => (DFunLike.congr_fun
              r.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mfderiv u).symm, ?_⟩
          ((h₂ _).contMDiffAt.mdifferentiableAt (by simp))
          ((hrd v).contMDiffAt.mdifferentiableAt (by simp))⟩
      refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      refine (congrArg (fun F : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) =>
        _root_.Orientation.map _ F d) ?_).trans
        (Manifold.Orientation.map_smul_reflection_eq_neg he one_ne_zero one_pos d)
      ext v : 1
      simp [r]
    · exact ⟨i₂, h₂, h₂i, fun v => Manifold.Orientation.preservesAt_neg_left_iff.1 (hd v)⟩
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData h₁ h₁i hk hki hc hkr
  exact ⟨V, S, ψ, hψ, hV.isInteriorSum⟩

/-- The 4-sphere has a sum with `S² × S²`. -/
theorem exists_isSphereProductSum_sphere : ∃ V, (sphere 3).IsSphereProductSum V :=
  exists_isSphereProductSum (sphere 3) (x := Classical.arbitrary _)
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2
      (notMem_boundary_of_closed (sphere 3) _))

end BordismB
