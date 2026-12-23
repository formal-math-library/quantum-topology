/-
Every knot in the three-sphere has an admissible Heegaard diagram with one pair of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleKnotExists
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Manifold3.LinkDiagram

/-!
# Doubly pointed diagrams of knots as diagrams of links

The admissible doubly pointed diagram of a knot in the three-sphere, seen in the sphere through
the inclusion of its surface, is an admissible diagram compatible with the knot as a link of one
component, with one pair of basepoints on it and a complex structure on its surface (Manolescu,
Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Grid.exists_admissible_linkDiagram_of_knot`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- A diagram of a knot is a diagram of it as a link of one component, and its basepoints lie on
the knot. -/
theorem isLinkDiagram_of_isKnotDiagram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsLinkDiagram g k H₁ H₂ α β w z K ∧
      ∀ i, w i ∈ range (K 0) ∧ z i ∈ range (K 0) := by
  refine ⟨⟨h.isPointed, fun i => ?_, h.disjoint_basepoints, h.carrier_inter, h.lower_arcs,
    h.upper_arcs⟩, fun i => ?_⟩
  · obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    exact ⟨0, 0, s, t, ε, hε, hs, ht, hu⟩
  · obtain ⟨s, t, ε, -, hs, ht, -⟩ := h.crosses i
    exact ⟨⟨s, hs⟩, t, ht⟩

/-- **Every knot in the three-sphere has an admissible diagram with one pair of basepoints and a
complex structure on its surface.** -/
theorem exists_admissible_linkDiagram_of_knot
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin (g + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsLinkDiagram g 1 H₁ H₂ α β w z K ∧
      (∀ i, w i ∈ range (K i) ∧ z i ∈ range (K i)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
        (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        HeegaardFloer.IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β w
          ι := by
  obtain ⟨D, z, hk, ⟨H₁, H₂, ι, hD, hK⟩, hA, -, -⟩ := Diag.exists_tauData K
  have hι := hD.complexStructure.isEmbedding
  have h := Manifold3.IsAdmissibleDiagram.image hι
    (hA : Manifold3.IsAdmissibleDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
  rw [image_univ, hD.complexStructure.range_eq, ← range_comp] at h
  have hc : ∀ γ : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => ι ∘ γ i) =
        Manifold3.circleSet (fun i => ι ∘ γ (Fin.cast D.genus_add_k_sub_one i)) := fun γ =>
    ((finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun j => range (ι ∘ γ j)).symm
  have hA' : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂)
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (range (ι ∘ D.w)) := by
    unfold Manifold3.IsAdmissibleDiagram at h ⊢
    rwa [← hc, ← hc]
  suffices key : ∀ {k : ℕ} (_ : k = 1) {α β : Fin (D.genus + k - 1) → Circle → _}
      {w z : Fin k → _}, HeegaardFloer.IsComplexHeegaardDiagram (Manifold.sphereOrientation 3)
        D.genus k H₁ H₂ α β w ι → Manifold3.IsKnotDiagram D.genus k H₁ H₂ α β w z K →
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) → _ from key hk hD hK hA'
  intro k hk' α β w z hD hK hA'
  subst hk'
  obtain ⟨hl, hmem⟩ := isLinkDiagram_of_isKnotDiagram hK
  exact ⟨D.genus, H₁, H₂, α, β, w, z, hl, fun i => Subsingleton.elim (0 : Fin 1) i ▸ hmem i, hA',
    D.Surface, inferInstance, inferInstance, inferInstance, ι, hD⟩

end FloerAnalysis.Grid
