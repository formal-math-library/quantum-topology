/-
Every closed oriented three-manifold has a smooth diagram.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.FlowDiagram

/-!
# Smooth diagrams exist

The cores of a flow with one source and one sink, made transverse by an isotopy of the middle
surface, are the circles of a smooth diagram whose basepoint is any point off them.

## Main results

* `FloerAnalysis.Diag.exists_diagram_of_flow`: a pointed diagram with these circles.
* `FloerAnalysis.Diag.exists_isSmoothDiagram`: **smooth diagrams exist**.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard Canon.HeegaardFlow Canon.HeegaardFlow.MiddleSurface

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]

/-- The transverse cores of a flow, with a point off them, are the circles of a pointed diagram
read off from a flow with the same number of saddles. -/
theorem exists_diagram_of_flow (F : HeegaardFlow N) :
    ∃ (G : HeegaardFlow N) (m : G.MiddleSurface) (P : PointedHeegaardDiagram)
      (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (eα : Fin (P.genus + P.numBasepoints - 1) ≃ G.zeros 1)
      (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ G.reverse.zeros 1),
      P.genus = (F.zeros 1).card ∧ P.numBasepoints = 1 ∧
      (∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1) ∧
      ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1 := by
  classical
  obtain ⟨H, m, B, B', hcard, ht⟩ : ∃ (H : HeegaardFlow N) (m : H.MiddleSurface)
      (B : m.SaddleBands) (B' : m.reverse.SaddleBands), (H.zeros 1).card = (F.zeros 1).card ∧
        ∀ q q', (B.core q).IsTransverse (B'.core q') := by
    obtain ⟨m₀⟩ := F.nonempty_middleSurface
    obtain ⟨Φ, hΦ, hΦ', h0, -, B, B', ht⟩ :=
      m₀.exists_isotopy_isTransverse_cores finite_empty (fun _ h => h.elim)
    exact ⟨_, _, B, B', by rw [m₀.isotopyFlow_zeros], ht⟩
  let e : Fin (H.zeros 1).card ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  let e' : Fin (H.zeros 1).card ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  let γ : H.zeros 1 ⊕ H.reverse.zeros 1 → ℝ → m.surface.carrier :=
    fun x => x.elim (fun q => (B.core q).toFun) fun q => (B'.core q).toFun
  have hdense : Dense (⋃ x, range (γ x))ᶜ := interior_eq_empty_iff_dense_compl.1 <|
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := γ) (s := fun _ => univ) (by simp)
      (fun x t _ => by
        rcases x with q | q
        exacts [((B.core q).contMDiff_toFun t).of_le (by simp),
          ((B'.core q).contMDiff_toFun t).of_le (by simp)])
      (iUnion_mono fun x => image_univ.ge)
  have := m.connectedSpace
  obtain ⟨w, hw⟩ := hdense.nonempty
  refine ⟨H, m, CutVertex.diagram (B.cutVertex e) (B'.cutVertex e') (fun i j => ht _ _) w
    (fun h => hw (iUnion_subset (fun i => subset_iUnion (range <| γ ·) (.inl (e i))) h))
    (fun h => hw (iUnion_subset (fun j => subset_iUnion (range <| γ ·) (.inr (e' j))) h)),
    Diffeomorph.refl (𝓡 2) m.surface.carrier ∞, e, e', hcard, rfl,
    fun i => (image_id _).trans (B.range_core (e i)),
    fun j => (image_id _).trans (B'.range_core (e' j))⟩

/-- **Smooth diagrams exist**: every closed connected oriented three-manifold has one with one
basepoint. -/
theorem exists_isSmoothDiagram (o : Manifold.Orientation (𝓡 3) N.carrier) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → N.carrier) (H₁ H₂ : Set N.carrier)
      (a b : Fin (g + 1 - 1) → Circle → X) (w : Fin 1 → X),
      IsSmoothDiagram o g 1 oX C H₁ H₂ a b w := by
  obtain ⟨F⟩ := exists_heegaardFlow N
  obtain ⟨G, m, P, φ, eα, eβ, -, hk, hα, hβ⟩ := exists_diagram_of_flow F
  obtain ⟨oX, a, b, h, -⟩ :=
    exists_isSmoothDiagram_of_middleSurface o (Diffeomorph.refl (𝓡 3) N.carrier ∞) m P φ eα eβ hα hβ
  have h1 : ∃ a b w, IsSmoothDiagram o P.genus P.numBasepoints oX _ _ _ a b w := ⟨a, b, _, h⟩
  rw [hk] at h1
  exact ⟨_, _, _, _, _, _, _, _, _, h1⟩

end FloerAnalysis.Diag

end
