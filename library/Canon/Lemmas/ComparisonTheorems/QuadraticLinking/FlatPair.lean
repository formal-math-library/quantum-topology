/-
A complex structure of Chern class zero on a manifold immersed in `ℂ²`.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Quaternion
import Canon.Lemmas.Manifold.EtaleAtlas
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pullback

/-!
# Manifolds immersed in `ℂ²`

Let all charts of a four-manifold be restrictions of one map to the half-space of `ℝ⁴ = ℂ²`.  Then
multiplication by `i` is a complex structure on it and on its domains, with the first Chern class
zero.

## Main result

* `ComparisonTheorems.QuadraticLinking.exists_isChernClass_zero_of_atlas_eq`
-/

open AlgebraicTopology FloerAnalysis FloerAnalysis.QuaternionModel Filter Function Module Set
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {π : X → EuclideanHalfSpace 4}
  (h : ∀ e ∈ atlas (EuclideanHalfSpace 4) X, ⇑e = π)
include h

/-- Multiplication by `i` in the coordinates is continuous on the tangent bundle. -/
private theorem continuous_mulI : Continuous fun v : TangentBundle (𝓡∂ 4) X =>
    (⟨v.1, mulI v.2⟩ : TangentBundle (𝓡∂ 4) X) := by
  refine continuous_iff_continuousAt.2 fun v => (FiberBundle.continuousAt_totalSpace _ _).2
    ⟨(FiberBundle.continuous_proj _ _).continuousAt, ?_⟩
  have h1 := (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 4))
    (fun w : TangentBundle (𝓡∂ 4) X => w) (x₀ := v)).1 continuousAt_id
  refine (mulI.continuous.continuousAt.comp h1.2).congr ?_
  filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds (EuclideanHalfSpace 4) v.proj)] with w hw
  exact (congrArg mulI (Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) h hw w.2)).trans
    (Manifold.tangentCoordChange_of_atlas_eq (I := 𝓡∂ 4) h hw _).symm

/-- Multiplication by `i` as a complex structure. -/
private def flatPair : AlmostComplexPair (Manifold.orientationOfAtlasEq (I := 𝓡∂ 4) h
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)) where
  punctures := ∅
  isInterior := by simp
  J _ := mulI
  eq_zero := by simp
  isAlmostComplex := ⟨((continuous_mulI h).comp continuous_snd).continuousOn,
    fun _ _ x _ => ⟨mulI_mulI, fun b h1 h3 => by
      let B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b
      refine (Basis.orientation_reindex _ _).trans (congrArg _ (?_ : B.orientation = _))
      refine ((Basis.orientation_eq_iff_det_pos _ _).2 (det4_pos (turn 0) B ?_ ?_ ?_)).symm
      · rwa [mulUnit_turn_zero]
      · rwa [mulUnit_turn_zero]
      · exact isUnit_iff_ne_zero.1 (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
          ⟨B.linearIndependent, B.span_eq⟩)⟩⟩

/-- The map to `ℝ⁴` has the identity of the coordinates as its differential. -/
private theorem mfderiv_coord (x : X) : mfderiv (𝓡∂ 4) (𝓡 4) ((𝓡∂ 4) ∘ π) x =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  have h1 := ((Manifold.contMDiff_of_atlas_eq (I := 𝓡∂ 4) h ∞ x).mdifferentiableAt
    (by simp)).hasMFDerivAt
  rw [Manifold.mfderiv_of_atlas_eq h] at h1
  exact ((𝓡∂ 4).hasMFDerivAt.comp x h1).mfderiv

/-- **Manifolds immersed in `ℂ²`.**  A domain in a four-manifold whose charts are restrictions of
one map has a complex structure with the first Chern class zero. -/
theorem exists_isChernClass_zero_of_atlas_eq [SecondCountableTopology X] {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
    [SecondCountableTopology Y] {oY : Manifold.Orientation (𝓡∂ 4) Y} {j : Y → X}
    (ho : oY.Preserves (Manifold.orientationOfAtlasEq (I := 𝓡∂ 4) h
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)) j)
    (hji : Injective j) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) :
    ∃ S : AlmostComplexPair oY, S.IsChernClass 0 := by
  have hι : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ((𝓡∂ 4) ∘ π) :=
    (𝓡∂ 4).contMDiff.comp (Manifold.contMDiff_of_atlas_eq h ∞)
  have hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 4) ((𝓡∂ 4) ∘ π) x) := fun x => by
    rw [mfderiv_coord h]
    exact fun _ _ h => h
  refine ⟨(flatPair h).pullback ho hji hj fun _ hy => absurd hy (Finset.notMem_empty _), ?_⟩
  rw [← map_zero (relativeCohomology.map ℤ ℤ 2 ⟨j, hj.continuous⟩ (mapsTo_empty _ _))]
  refine AlmostComplexPair.IsChernClass.pullback_of_immersion ho hι hinj ?_
  rw [(flatPair h).isChernClass_iff hι hinj, map_zero, map_zero]
  have hs : ∀ (Z : Type) [TopologicalSpace Z] [DiscreteTopology Z],
      Subsingleton (singularCohomologyB ℤ Z ℤ 2) := fun Z _ _ => by
    have := relativeCohomology.subsingleton_of_discreteTopology (R := ℤ) (A := ℤ) (X := Z) ∅
      (two_ne_zero : (2 : ℕ) ≠ 0)
    exact (relativeCohomology.forget_empty_bijective ℤ ℤ rfl 2).2.subsingleton
  let T := (flatPair h).planeFamily _ hι hinj
  change 0 = T.chernClass ℤ
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty ↥((flatPair h).punctures : Set X)ᶜ
  · exact (hs _).elim _ _
  -- the plane does not depend on the point
  have hT : ∀ x, T.plane x =
      range fun (v : EuclideanSpace ℝ (Fin 4)) i => (v i : ℂ) - Complex.I * (mulI v i : ℂ) :=
    fun x => congrArg range (funext₂ fun v i =>
      congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => (a i : ℂ) - Complex.I * (b i : ℂ))
        (DFunLike.congr_fun (mfderiv_coord h x.1) v)
        (DFunLike.congr_fun (mfderiv_coord h x.1) (mulI v)))
  have e : T = (T.comap (.const PUnit.{1} x₀)).comap (.const _ PUnit.unit) :=
    PlaneFamily.eq_of_plane (funext fun x => (hT x).trans (hT x₀).symm)
  rw [e, PlaneFamily.chernClass_comap, (hs PUnit).elim (PlaneFamily.chernClass _ _) 0, map_zero]

end ComparisonTheorems.QuadraticLinking

end
