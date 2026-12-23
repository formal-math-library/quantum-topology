/-
Smooth diagrams from systems of circles on a collared middle surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# Smooth diagrams from smooth systems of circles

A pointed system of smooth circles on a surface, a product neighbourhood of the surface in an
oriented three-manifold with the two handlebodies of a splitting on its sides, and discs for the
circles give a smooth diagram: the circles keep smooth parametrisations, and the crossing charts
of the system give the charts.

## Main results

* `FloerAnalysis.Diag.exists_isSmoothDiagram_of_system`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Near a point of one of finitely many disjoint compact sets their union is that set. -/
private theorem eventually_mem_iUnion_iff {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [Finite ι] {A : ι → Set X} (hA : ∀ i, IsCompact (A i)) (hd : Pairwise (Disjoint on A)) {i : ι}
    {p : X} (hp : p ∈ A i) : ∀ᶠ z in 𝓝 p, z ∈ A i ↔ z ∈ ⋃ j, A j := by
  have h : ∀ᶠ z in 𝓝 p, ∀ j, j ≠ i → z ∉ A j := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact Eventually.mono ((hA j).isClosed.isOpen_compl.mem_nhds
        (show p ∈ (A j)ᶜ from fun h => disjoint_left.1 (hd hj) h hp)) fun z hz _ => hz
  filter_upwards [h] with z hz
  refine ⟨mem_iUnion_of_mem i, fun hu => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hu
  by_contra hi
  exact hz j (fun e => hi (e ▸ hj)) hj

/-- A pointed system of smooth circles on a collared surface, whose circles bound discs on their
sides, is a smooth diagram. -/
theorem exists_isSmoothDiagram_of_system (o : Manifold.Orientation (𝓡 3) M)
    (P : PointedHeegaardDiagram) [ConnectedSpace P.surface] {C : P.surface × ℝ → M}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    {H₁ H₂ : Set M} (hH : Manifold3.IsHeegaardSplitting P.genus H₁ H₂)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    (hr : range (level C) = H₁ ∩ H₂)
    (hlow : ∀ i (γ : Circle → M), IsEmbedding γ → range γ = level C '' P.curves.alpha i →
      ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u)
    (hup : ∀ i (γ : Circle → M), IsEmbedding γ → range γ = level C '' P.curves.beta i →
      ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u) :
    ∃ (oX : Manifold.Orientation (𝓡 2) P.surface)
      (a b : Fin (P.genus + P.numBasepoints - 1) → Circle → P.surface),
      IsSmoothDiagram o P.genus P.numBasepoints oX C H₁ H₂ a b P.curves.base ∧
        (∀ i, range (a i) = P.curves.alpha i) ∧ ∀ j, range (b j) = P.curves.beta j := by
  obtain ⟨oX, hoX⟩ := exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther P.orientation) o hC
  have hι : IsEmbedding (level C) := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
  choose a ha har using P.alpha_circle
  choose b hb hbr using P.beta_circle
  have hra : ∀ i, range (level C ∘ a i) = level C '' P.curves.alpha i := fun i => by
    rw [range_comp, har]
  have hrb : ∀ j, range (level C ∘ b j) = level C '' P.curves.beta j := fun j => by
    rw [range_comp, hbr]
  have htype : Surface.IsOfType P.surface P.genus 0 0 := by
    obtain ⟨e₁⟩ := hH.nonempty_homeomorph_inter
    obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard P.genus
    exact Surface.isOfType_of_homeomorph_standard
      ((hι.toHomeomorph.trans (Homeomorph.setCongr hr)).trans (e₁.trans e₂))
  refine ⟨oX, a, b, ⟨htype, hC, hinj, hoX, h₁, h₂, hr, ha, hb, fun i j s t e => ?_,
    CurveSystem.isPointedHeegaardDiagram_image hH hι hr P.isTransverse P.alpha_disjoint
      P.beta_disjoint P.numBasepoints_pos P.base_mem_complement P.existsUnique_base_alpha
      P.existsUnique_base_beta hra hrb (fun i => hι.comp (ha i).isEmbedding)
      (fun j => hι.comp (hb j).isEmbedding) (fun i => hlow i _ (hι.comp (ha i).isEmbedding) (hra i))
      fun j => hup j _ (hι.comp (hb j).isEmbedding) (hrb j)⟩, har, hbr⟩
  have hpa : a i s ∈ P.curves.alpha i := har i ▸ mem_range_self s
  have hpb : a i s ∈ P.curves.beta j := hbr j ▸ e ▸ mem_range_self t
  obtain ⟨c⟩ := P.isTransverse (a i s) ⟨mem_iUnion_of_mem i hpa, mem_iUnion_of_mem j hpb⟩
  refine ⟨c.chart, c.isPositive.1, c.mem_source, c.apply_eq_zero, ?_, ?_⟩
  · filter_upwards [c.chart.open_source.mem_nhds c.mem_source,
      eventually_mem_iUnion_iff (fun i => har i ▸ isCompact_range (ha i).isEmbedding.continuous)
        P.alpha_disjoint hpa] with z hz hz'
    rw [har, hz']
    exact c.alpha_iff z hz
  · filter_upwards [c.chart.open_source.mem_nhds c.mem_source,
      eventually_mem_iUnion_iff (fun j => hbr j ▸ isCompact_range (hb j).isEmbedding.continuous)
        P.beta_disjoint hpb] with z hz hz'
    rw [hbr, hz']
    exact c.beta_iff z hz

end FloerAnalysis.Diag

end
