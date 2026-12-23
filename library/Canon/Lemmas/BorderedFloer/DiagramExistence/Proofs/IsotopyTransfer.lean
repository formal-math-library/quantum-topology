/-
Diagrams of isotopic parametrisations.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.InteriorSmoothing
import Canon.Lemmas.BorderedFloer.Transport.Represents
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold3.Hierarchy.BoundaryIsotopy
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Lemmas.TopManifold.Boundary

/-!
# Isotopic parametrisations have the same diagrams

An isotopy of the boundary of a bordered manifold is extended to a homeomorphism of the manifold
which is a local diffeomorphism at interior points and preserves orientation there; it carries
every diagram of the one parametrisation to one of the other.

## Main results

* `BorderedFloer.exists_homeomorph_of_boundary_isotopy_regular`
* `BorderedFloer.AnalyticBorderedDiagram.Represents.of_boundary_isotopy`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BorderedFloer

section Isotopy

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y]

/-- An isotopy of the boundary extends to a homeomorphism that is a local diffeomorphism of
positive degree at interior points. -/
theorem exists_homeomorph_of_boundary_isotopy_regular (o : Manifold.Orientation (𝓡∂ 3) Y)
    (G : I → (𝓡∂ 3).boundary Y ≃ₜ (𝓡∂ 3).boundary Y)
    (hG : Continuous fun p : I × (𝓡∂ 3).boundary Y => G p.1 p.2) (hG0 : ∀ y, G 0 y = y) :
    ∃ Φ : Y ≃ₜ Y, (∀ y, (G 1 y : Y) = Φ y) ∧
      (∀ x, (𝓡∂ 3).IsInteriorPoint x → (𝓡∂ 3).IsInteriorPoint (Φ x)) ∧
      ∀ x, (𝓡∂ 3).IsInteriorPoint x →
        IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Φ x ∧ o.PreservesAt o Φ x := by
  have hX : TopManifold.IsTopologicalManifold 3 Y :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨_, mem_chart_source (EuclideanHalfSpace 3) x⟩
  have hbd : TopManifold.boundary 3 Y = (𝓡∂ 3).boundary Y := TopManifold.boundary_eq_modelBoundary
  let c := Homeomorph.setCongr hbd
  obtain ⟨x₁, hx₁⟩ : ((𝓡∂ 3).interior Y).Nonempty := by
    obtain ⟨x₁, hx⟩ :=
      (Manifold.connectedSpace_interior (J := 𝓡∂ 3) (F := Y)).toNonempty
    exact ⟨x₁, hx⟩
  obtain ⟨N₂, hN₂, hN₂i, hN₂c⟩ :=
    local_compact_nhds (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hx₁)
  obtain ⟨N₁, hN₁, hN₁i, hN₁c⟩ := local_compact_nhds (interior_mem_nhds.2 hN₂)
  obtain ⟨Ψ, hΨ, hΨW⟩ := TopManifold.exists_homeomorph_of_boundary_isotopy hX
    (fun s => c.trans ((G s).trans c.symm))
    (c.symm.continuous.comp (hG.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))))
    (fun y => by simp [hG0]) hN₂c.isClosed.isOpen_compl
    (fun y hy hyN => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint y).1 (hN₂i hyN)
      (by rw [hbd] at hy; exact hy))
  have hΨb : ∀ y : (𝓡∂ 3).boundary Y, (G 1 y : Y) = Ψ y := fun y => by
    simpa [c] using! (hΨ (c.symm y)).symm
  have hiff : ∀ x, (𝓡∂ 3).IsInteriorPoint x ↔ (𝓡∂ 3).IsInteriorPoint (Ψ x) := fun x => by
    rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint,
      (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint, not_iff_not]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [show Ψ x = G 1 ⟨x, h⟩ from (hΨb ⟨x, h⟩).symm]
      exact (G 1 ⟨x, h⟩).2
    · obtain ⟨⟨y, hy⟩, he⟩ := (G 1).surjective ⟨Ψ x, h⟩
      rwa [show x = y from Ψ.injective (((congrArg Subtype.val he).symm).trans (hΨb _))]
  have hid : ∀ x ∈ interior N₂, (Ψ : Y → Y) =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy =>
      hΨW y (not_not.2 (interior_subset hy))
  obtain ⟨Φ, hΦ, hΦi, hΦd⟩ := exists_homeomorph_regular_interior
    finrank_euclideanSpace_fin Ψ hiff hN₁c.isClosed
    (fun x hx => hN₂i (interior_subset (hN₁i hx)))
    (fun x hx => Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (f := id)
      ((Diffeomorph.refl (𝓡∂ 3) Y ∞).isLocalDiffeomorph x) (hid x (hN₁i hx)).symm)
  refine ⟨Φ, fun y => (hΨb y).trans (hΦ y (.inr fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 h y.2)).symm,
    fun x hx => (hΦi x).1 hx, fun x hx => ⟨hΦd x hx, ?_⟩⟩
  have hΦ1 : (Φ : Y → Y) =ᶠ[𝓝 x₁] id := eventually_of_mem hN₁ fun y hy =>
    (hΦ y (.inl hy)).trans (hΨW y (not_not.2 (interior_subset (hN₁i hy))))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) ?_ (fun y hy => hΦd y hy) hx₁ (o.preservesAt_of_eventuallyEq_id hΦ1) hx
  exact isPreconnected_iff_preconnectedSpace.2
    (Manifold.connectedSpace_interior (J := 𝓡∂ 3) (F := Y)).toPreconnectedSpace

end Isotopy

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Isotopic parametrisations are represented by the same diagrams. -/
theorem Represents.of_boundary_isotopy {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ φ' : Z.Surface → Y} (hφ : IsBorderedManifold Z o φ)
    (G : I → (𝓡∂ 3).boundary Y ≃ₜ (𝓡∂ 3).boundary Y)
    (hG : Continuous fun p : I × (𝓡∂ 3).boundary Y => G p.1 p.2) (hG0 : ∀ y, G 0 y = y)
    (hG1 : ∀ x, ∀ y : (𝓡∂ 3).boundary Y, (y : Y) = φ x → (G 1 y : Y) = φ' x)
    (h : H.Represents o φ') : H.Represents o φ := by
  have hinv : Continuous fun p : I × (𝓡∂ 3).boundary Y => (G p.1).symm p.2 := by
    have : CompactSpace ((𝓡∂ 3).boundary Y) := isCompact_iff_compactSpace.1
      ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
    let e : I × (𝓡∂ 3).boundary Y ≃ I × (𝓡∂ 3).boundary Y :=
      { toFun := fun p => (p.1, G p.1 p.2)
        invFun := fun p => (p.1, (G p.1).symm p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact continuous_snd.comp
      (Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_fst.prodMk hG)).symm.continuous
  obtain ⟨Φ, hΦ, hi, hd⟩ := exists_homeomorph_of_boundary_isotopy_regular o
    (fun s => (G s).symm) hinv (fun y => (G 0).symm_apply_eq.2 (hG0 y).symm)
  refine h.comp_homeomorph Φ hi (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) (fun x => ?_) hφ
  let y : (𝓡∂ 3).boundary Y :=
    ⟨φ x, hφ.isEmbedding_boundary.2 ▸ mem_range_self (f := φ) x⟩
  rw [← hG1 x y rfl, ← hΦ, Homeomorph.symm_apply_apply]

end AnalyticBorderedDiagram

end BorderedFloer
