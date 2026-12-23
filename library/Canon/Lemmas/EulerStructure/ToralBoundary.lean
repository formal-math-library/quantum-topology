import Canon.EulerStructure.Opposite
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Manifold.Orientation.ModelChange
import Canon.Surface.Torus

/-!
# Three-manifolds whose boundary components are homeomorphic to the torus

## Main results

* `Published3.Links.nonempty_diffeomorph_torus`: a smooth surface homeomorphic to the torus is
  diffeomorphic to it.
* `Published3.Links.hasTorusBoundary_iff_forall_nonempty_homeomorph`: a smooth three-manifold is
  bounded by tori exactly when the components of its boundary are homeomorphic to the torus.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published3.Links

/-- A smooth surface homeomorphic to the torus is diffeomorphic to it. -/
theorem nonempty_diffeomorph_torus {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (f : F ≃ₜ Circle × Circle) :
    Nonempty ((Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ F) := by
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    .ofFinrankEq (by simp)
  let ψ : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (EuclideanSpace ℝ (Fin 2)) := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ψ ψ.source := by
    rw [← modelWithCornersSelf_prod]
    exact L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ ψ.symm ψ.target := by
    rw [← modelWithCornersSelf_prod]
    exact L.symm.contDiff.contMDiff.contMDiffOn
  have hs : ∀ x : Circle × Circle, chartAt (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))) x x ∈ ψ.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 1)) (𝓡 2) hψ hψ' (Circle × Circle) hs
  let d := Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) hψ hψ' (Circle × Circle) hs
  have o := Manifold.ModelChange.orientation (h := hs) (hψ.of_le (by simp)) (hψ'.of_le (by simp))
    Surface.torusOrientation
  have := d.toHomeomorph.t2Space
  have := d.toHomeomorph.compactSpace
  obtain ⟨o'⟩ := Manifold.IsOrientableB.of_homeomorph ⟨o⟩ (d.toHomeomorph.symm.trans f.symm)
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType o o'
    (Surface.isOfType_torus.of_homeomorph d.toHomeomorph)
    (Surface.isOfType_torus.of_homeomorph f.symm)
  exact ⟨d.trans e⟩

/-- **Three-manifolds bounded by tori.**  Every component of the boundary of a smooth three-manifold
is the image of a continuously differentiable embedding of the torus exactly when every component
is homeomorphic to the torus. -/
theorem hasTorusBoundary_iff_forall_nonempty_homeomorph {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    SmoothEulerStructure.HasTorusBoundary (𝓡∂ 3) M ↔ ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (connectedComponentIn ((𝓡∂ 3).boundary M) x ≃ₜ Circle × Circle) := by
  refine ⟨fun h x hx => ?_, fun h => ⟨fun x hx => ?_⟩⟩
  · obtain ⟨e, -, -, he, hr⟩ := h.exists_embedding x hx
    exact ⟨(Homeomorph.setCongr hr.symm).trans he.toHomeomorph.symm⟩
  · obtain ⟨f⟩ := h x hx
    let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
      Manifold.BoundaryChart.boundaryChartedSpace 3 M
    have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
    have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M)
    let C : TopologicalSpace.Opens ((𝓡∂ 3).boundary M) :=
      ⟨connectedComponent ⟨x, hx⟩, isOpen_connectedComponent⟩
    have hC : Subtype.val '' (C : Set ((𝓡∂ 3).boundary M)) =
      connectedComponentIn ((𝓡∂ 3).boundary M) x := (connectedComponentIn_eq_image hx).symm
    obtain ⟨e⟩ := nonempty_diffeomorph_torus (F := C) ((IsEmbedding.subtypeVal.homeomorphImage
      (C : Set ((𝓡∂ 3).boundary M))).trans ((Homeomorph.setCongr hC).trans f))
    have hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
      Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs
    have hd : ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞
        (fun z => (e z : (𝓡∂ 3).boundary M)) z := fun z =>
      (e.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := (𝓡∂ 3).boundary M)
        (Manifold.isLocalDiffeomorph_subtype_val C (e z))
    refine ⟨fun z => ((e z : (𝓡∂ 3).boundary M) : M),
      (hi.comp fun z => (hd z).contMDiffAt).of_le (by simp), fun z => ?_,
      IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding), ?_⟩
    · have h := mfderiv_comp z ((hi (e z)).mdifferentiableAt (by simp))
        ((hd z).mdifferentiableAt (by simp))
      change Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3)
        (Subtype.val ∘ fun z => (e z : (𝓡∂ 3).boundary M)) z)
      rw [h]
      intro v w hvw
      have h' := Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) cs hcs (e z)
      exact ((hd z).mfderivToContinuousLinearEquiv (by simp)).injective
        (Function.LeftInverse.injective Manifold.BoundaryChartChange.dropZero_insertZero
          ((h' _).symm.trans (hvw.trans (h' _))))
    · refine (range_comp Subtype.val fun z => (e z : (𝓡∂ 3).boundary M)).trans (.trans ?_ hC)
      exact congrArg _ ((e.surjective.range_comp Subtype.val).trans Subtype.range_coe)

end Published3.Links
