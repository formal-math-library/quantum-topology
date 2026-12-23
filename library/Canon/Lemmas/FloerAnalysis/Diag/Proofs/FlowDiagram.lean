/-
Smooth diagrams read off from a Morse flow.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.SystemDiagram
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# Smooth diagrams from flows

A middle surface of a flow with one source and one sink, with its product neighbourhood along the
flow, and a system of circles which goes to the cores of the two kinds of saddles give a smooth
diagram of every manifold diffeomorphic to that of the flow.

## Main results

* `FloerAnalysis.Diag.exists_isSmoothDiagram_of_middleSurface`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : ClosedOrientedManifold 3} {H : HeegaardFlow N}

/-- The collar of a middle surface, read on a diagram and carried to a diffeomorphic manifold. -/
abbrev flowCollar (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (m : H.MiddleSurface)
    (P : PointedHeegaardDiagram) (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) :
    P.surface × ℝ → M :=
  fun x => Φ (m.collar (φ x.1, x.2))

/-- A system which goes to the cores of a middle surface is a smooth diagram. -/
theorem exists_isSmoothDiagram_of_middleSurface (o : Manifold.Orientation (𝓡 3) M)
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (m : H.MiddleSurface) (P : PointedHeegaardDiagram)
    (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
    (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
    (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1)
    (hα : ∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1)
    (hβ : ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1) :
    ∃ (oX : Manifold.Orientation (𝓡 2) P.surface)
      (a b : Fin (P.genus + P.numBasepoints - 1) → Circle → P.surface),
      IsSmoothDiagram o P.genus P.numBasepoints oX (flowCollar Φ m P φ) (Φ '' m.sideBelow 0)
        (Φ '' m.reverse.sideBelow 0) a b P.curves.base ∧
        (∀ i, range (a i) = P.curves.alpha i) ∧ ∀ j, range (b j) = P.curves.beta j := by
  have := m.connectedSpace
  have : ConnectedSpace P.surface :=
    φ.toHomeomorph.symm.surjective.connectedSpace φ.toHomeomorph.symm.continuous
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (flowCollar Φ m P φ) :=
    Φ.isLocalDiffeomorph_diffeomorph_comp_iff.2
      ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
        m.isLocalDiffeomorph)
  have hinj : Injective (flowCollar Φ m P φ) := fun x y e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (m.injective (Φ.injective e))
    exact Prod.ext (φ.injective e1) e2
  have h₁ : ∀ p t, flowCollar Φ m P φ (p, t) ∈ Φ '' m.sideBelow 0 ↔ t ≤ 0 := fun p t =>
    Φ.injective.mem_set_image.trans m.collar_mem_sideBelow_iff
  have h₂ : ∀ p t, flowCollar Φ m P φ (p, t) ∈ Φ '' m.reverse.sideBelow 0 ↔ 0 ≤ t := fun p t => by
    refine Φ.injective.mem_set_image.trans ?_
    rw [show m.collar (φ p, t) = m.reverse.collar (φ p, -t) by rw [m.reverse_collar, neg_neg]]
    exact m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    simpa using m.sideBelow_inter_reverse 0
  have hr : range (level (flowCollar Φ m P φ)) =
      Φ '' m.sideBelow 0 ∩ Φ '' m.reverse.sideBelow 0 := by
    rw [← image_inter (f := Φ) Φ.injective, hmid, prod_singleton, image_image, image_image,
      show level (flowCollar Φ m P φ) = (fun y => Φ (m.collar (y, 0))) ∘ φ from rfl,
      (show Surjective φ from φ.surjective).range_comp, image_univ]
  have hg : P.genus = (H.zeros 1).card :=
    ((P.isSurfaceOfGenus.of_homeomorph φ.toHomeomorph).unique m.isSurfaceOfType).1
  have hsplit : Manifold3.IsHeegaardSplitting P.genus (Φ '' m.sideBelow 0)
      (Φ '' m.reverse.sideBelow 0) := by
    refine Manifold3.IsHeegaardSplitting.image (Bridge.isHeegaardSplitting_ofOther ?_)
      Φ.toHomeomorph
    have h := m.isHeegaardSplitting 0
    rw [neg_zero] at h
    exact hg ▸ h
  -- a disc in a side of the flow gives one in the manifold
  have hdisc : ∀ {U V F : Set N.carrier} {c : Fin (P.genus + P.numBasepoints - 1) → Set N.carrier},
      F = U ∩ V → BoundsDiscSystem U F c → ∀ i {s : Set P.surface},
      (fun p => m.collar (φ p, 0)) '' s = c i → ∀ γ : Circle → M, IsEmbedding γ →
      range γ = level (flowCollar Φ m P φ) '' s →
      ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ Φ '' U ∧
        (∀ z : closedBall (0 : ℂ) 1, D z ∈ Φ '' V ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u := by
    intro U V F c hF h i s hs γ hγ hγr
    subst hF
    obtain ⟨D, hD, hDU, hDF, hDb⟩ := Manifold3.exists_disc_of_boundsDiscSystem h i
      (α := Φ.symm ∘ γ) (Φ.symm.toHomeomorph.isEmbedding.comp hγ) (by
        rw [range_comp, hγr, ← hs, image_image]
        exact image_congr' fun p => Φ.symm_apply_apply _)
    refine ⟨Φ ∘ D, Φ.toHomeomorph.isEmbedding.comp hD,
      range_comp Φ D ▸ image_mono hDU, fun z => Φ.injective.mem_set_image.trans
        ⟨fun h => (hDF z).1 ⟨hDU (mem_range_self z), h⟩, fun h => ((hDF z).2 h).2⟩,
      fun z u hz => ?_⟩
    rw [comp_apply, hDb z u hz, comp_apply, Φ.apply_symm_apply]
  refine exists_isSmoothDiagram_of_system o P hC hinj hsplit h₁ h₂ hr (fun i => ?_) fun i => ?_
  · refine hdisc rfl (m.boundsDiscSystem_sideBelow eα) i ?_
    rw [← image_image (fun y => m.collar (y, 0)) φ, hα]
  · refine hdisc (inter_comm _ _) (m.boundsDiscSystem_sideBelow_reverse eβ) i ?_
    rw [← image_image (fun y => m.collar (y, 0)) φ, hβ]

end FloerAnalysis.Diag

end
