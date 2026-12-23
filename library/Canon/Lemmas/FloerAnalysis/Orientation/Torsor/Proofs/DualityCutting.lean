/-
The handlebodies of a Heegaard diagram cut along discs of its circles are balls.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeSmoothing

/-!
# The cuts of the two handlebodies of a diagram

The circles of a Heegaard diagram, smoothed, are two cut systems of the surface.  Each of them is
null-homotopic in its handlebody, which is cut into a ball by discs on it, so each handlebody of the
diagram is a ball with pairs of discs on its boundary identified.

## Main results

* `FloerAnalysis.Orientation.exists_cuttingMaps`: the two identifications.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Both handlebodies of a Heegaard diagram are cut into balls along discs of their circles.** -/
theorem exists_cuttingMaps (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    {a b : Fin g → Circle → M} {w : M} (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcross : ∀ p ∈ (⋃ i, range (a i)) ∩ ⋃ i, range (b i), ∃ c : OpenPartialHomeomorph
      (H₁ ∩ H₂ : Set M) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (⋃ i, range (a i))
        (⋃ i, range (b i)) p c)
    (hw : w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) :
    Nonempty (CuttingMap H₁ (H₁ ∩ H₂) fun i => range (a i)) ∧
      Nonempty (CuttingMap H₂ (H₁ ∩ H₂) fun i => range (b i)) := by
  have : ConnectedSpace M := h.isHeegaardSplitting.connectedSpace
  obtain ⟨X, _, _, _, _, _, _, oX, C, K₁, K₂, a', b', w', ι, hs, hι, hr, ha, hb, -⟩ :=
    Surgery.exists_isSmoothDiagram_of_isHeegaardDiagram o h hcross hw
  -- the two cut systems
  let S : ClosedOrientedManifold 2 := { carrier := X, orientation := oX.toOther }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace X›
  have hT : IsSurfaceOfType g 0 S.carrier := hs.isOfType.isSurfaceOfType
  have hconn : ∀ {c : Fin g → Circle → M} {c' : Fin g → Circle → X},
      (∀ i, range (ι ∘ c' i) = range (c i)) → IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (c i)) →
      IsConnected (⋃ i, range (c' i))ᶜ := by
    intro c c' hc hC
    have himg : ι '' (⋃ i, range (c' i))ᶜ = (H₁ ∩ H₂) \ ⋃ i, range (c i) := by
      rw [image_compl_eq_range_sdiff_image hι.injective, hr, image_iUnion]
      simp only [← range_comp, hc]
    rw [← himg] at hC
    exact ⟨hC.nonempty.of_image, hι.isInducing.isPreconnected_image.1 hC.isPreconnected⟩
  obtain ⟨cA, hcA⟩ := Surface.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) X ∞)
    (α := fun i : Fin g => a' i) (fun i => hs.lower_isSmoothEmbedding i)
    (fun i j hij => (disjoint_image_iff hι.injective).1 (by
      rw [← range_comp, ← range_comp, ha, ha]
      exact h.lower_disjoint hij))
    (hconn ha h.lower_connected)
  obtain ⟨cB, hcB⟩ := Surface.exists_cutVertex_of_circles hT (Diffeomorph.refl (𝓡 2) X ∞)
    (α := fun i : Fin g => b' i) (fun i => hs.upper_isSmoothEmbedding i)
    (fun i j hij => (disjoint_image_iff hι.injective).1 (by
      rw [← range_comp, ← range_comp, hb, hb]
      exact h.upper_disjoint hij))
    (hconn hb h.upper_connected)
  replace hcA : ∀ i, ι '' (cA.curve i).range = range (a i) := fun i => by
    rw [← ha i, range_comp, hcA i, Diffeomorph.coe_refl, image_id]
  replace hcB : ∀ i, ι '' (cB.curve i).range = range (b i) := fun i => by
    rw [← hb i, range_comp, hcB i, Diffeomorph.coe_refl, image_id]
  -- the circles are null-homotopic in the handlebodies
  have hs' := Bridge.isHeegaardSplitting_toOther h.isHeegaardSplitting
  refine ⟨?_, ?_⟩
  · have P := cA.nonempty_cuttingMap_of_nullhomotopic hs'.isHandlebody_left
      hs'.inter_eq_boundary_left hι hr fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h.lower_bounds i
        obtain ⟨f, hf, hfi, hfa⟩ := exists_nullhomotopic_of_disc
          (D := ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩)
          (h.lower_isEmbedding i) hDb
        exact ⟨f, hf, hfi, ((hcA i).trans (congrArg range (funext hfa)).symm).subset⟩
    simpa only [hcA] using P
  · have P := cB.nonempty_cuttingMap_of_nullhomotopic hs'.isHandlebody_right
      hs'.inter_eq_boundary_right hι hr fun i => by
        obtain ⟨D, hD, hDU, -, hDb⟩ := h.upper_bounds i
        obtain ⟨f, hf, hfi, hfb⟩ := exists_nullhomotopic_of_disc
          (D := ⟨fun z => ⟨D z, hDU (mem_range_self z)⟩, hD.continuous.subtype_mk _⟩)
          (h.upper_isEmbedding i) hDb
        exact ⟨f, hf, hfi, ((hcB i).trans (congrArg range (funext hfb)).symm).subset⟩
    simpa only [hcB] using P

end FloerAnalysis.Orientation

end
