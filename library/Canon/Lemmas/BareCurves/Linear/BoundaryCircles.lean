/-
The circles of the boundary of a compact Riemann surface, and their loops and functions.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Topology.AnnulusCore

/-!
# The circles of the boundary

The boundary of a compact Riemann surface consists of finitely many smooth circles.  Its loops are
homotopic to powers of these circles, and smooth functions on the circles extend to the surface.

## Main results

* `BareCurves.exists_boundaryCircles`: the circles.
-/

open Function Module Set SkeinCount
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- **The circles of the boundary**, their loops, and the extension of functions. -/
theorem exists_boundaryCircles (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] :
    ∃ (K : ℕ) (φ : Fin K → C(Circle, (𝓡∂ 2).boundary S)),
      (∀ k, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ fun z => (φ k z : S)) ∧ (∀ p, ∃ k z, φ k z = p) ∧
      (∀ γ : C(Circle, (𝓡∂ 2).boundary S), ∃ k, ∃ m : ℤ,
        γ.Homotopic ((φ k).comp ⟨fun z => z ^ m, continuous_zpow m⟩)) ∧
      ∀ g : Fin K → Circle → ℝ, (∀ k, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (g k)) →
        ∃ G : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ G ∧ ∀ k z, G (φ k z) = g k z := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  obtain ⟨oM, -⟩ := Manifold.exists_orientation_boundary_of_sign hcs
    (BorderedRiemannSurface.orientation S) planeBasis.orientation
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
  -- the components
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents ((𝓡∂ 2).boundary S))
  choose p hp using fun i : Fin n => ConnectedComponents.surjective_coe (q.symm i)
  let U : Fin n → TopologicalSpace.Opens ((𝓡∂ 2).boundary S) := fun i =>
    ⟨connectedComponent (p i), isOpen_connectedComponent⟩
  have : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ i, ConnectedSpace (U i) := fun i =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose φ _ using fun i => Manifold.exists_diffeomorph_circle_preserves
    (M := U i) finrank_euclideanSpace_fin (oM.restrictOpens (U i))
  have hcomp : ∀ (x : (𝓡∂ 2).boundary S) (i : Fin n), x ∈ U i ↔ q (x : ConnectedComponents _) = i :=
    fun x i => by
      show x ∈ connectedComponent (p i) ↔ _
      rw [← ConnectedComponents.coe_eq_coe', hp, ← Equiv.eq_symm_apply]
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) cs hcs
  have hs : ∀ i, ContMDiff (𝓡 1) (𝓡 1) ∞ fun z => (φ i z).1 := fun i =>
    contMDiff_subtype_val.comp (φ i).contMDiff
  refine ⟨n, fun i => ⟨fun z => (φ i z).1, (hs i).continuous⟩, fun i => hval.comp (hs i),
    fun x => ?_, fun γ => ?_, fun g hg => ?_⟩
  · have hx := (hcomp x _).2 rfl
    exact ⟨q x, (φ (q x)).symm ⟨x, hx⟩, congrArg Subtype.val ((φ (q x)).apply_symm_apply ⟨x, hx⟩)⟩
  · -- a loop stays in one circle
    have hγ : ∀ z, γ z ∈ U (q (γ 1)) := fun z => (hcomp _ _).2 (congrArg q
      (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq_iff_mem.2
        ((isPreconnected_range γ.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨z, rfl⟩))))
    let f : C(Circle, Circle) := ⟨fun z => (φ (q (γ 1))).symm ⟨γ z, hγ z⟩,
      (φ (q (γ 1))).symm.continuous.comp (γ.continuous.subtype_mk hγ)⟩
    refine ⟨q (γ 1), Circle.degree f, ?_⟩
    have h := (ContinuousMap.Homotopic.refl (⟨fun z => (φ (q (γ 1)) z).1, (hs _).continuous⟩ :
      C(Circle, (𝓡∂ 2).boundary S))).comp (Circle.homotopic_of_degree_eq (f := f)
        (Circle.degree_zpow (Circle.degree f)).symm)
    convert h using 1
    ext z
    exact congrArg (fun y => ((Subtype.val y : (𝓡∂ 2).boundary S) : S))
      ((φ (q (γ 1))).apply_symm_apply ⟨γ z, hγ z⟩).symm
  · -- the functions of the components give a function on the boundary
    let G : (𝓡∂ 2).boundary S → ℝ := fun x => g (q x) ((φ (q x)).symm ⟨x, (hcomp x _).2 rfl⟩)
    have hGk : ∀ (k : Fin n) (y : U k), G y = g k ((φ k).symm y) := by
      rintro k ⟨y, hy⟩
      obtain rfl := (hcomp y k).1 hy
      rfl
    have hG : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ G := fun x => by
      refine (contMDiffAt_subtype_iff (U := U (q x)) (x := ⟨x, (hcomp x _).2 rfl⟩)).1 ?_
      simp only [hGk]
      exact ((hg _).comp (φ _).symm.contMDiff) _
    have : IsManifold (𝓡∂ (1 + 1)) ∞ S := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S)
    obtain ⟨F, hF, hFG⟩ := Manifold.exists_contMDiff_boundary_extension (m := 1) (M := S) hG
    refine ⟨F, hF, fun k z => (hFG _).trans ((hGk k (φ k z)).trans ?_)⟩
    rw [(φ k).symm_apply_apply]

end BareCurves
