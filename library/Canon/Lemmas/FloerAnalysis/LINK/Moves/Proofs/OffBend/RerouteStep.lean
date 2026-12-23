/-
Reroutes of drawn axes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.States
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Reroute
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeGenus

/-!
# Reroutes of drawn axes

A system on the fixed surface is carried to the surface of each diagram drawn on it, so one drawn
axis off the system becomes any other axis off it and off the others of its side.

## Main results

* `FloerAnalysis.Link.IsDrawn.exists_reroute_lower`: a lower axis.
* `FloerAnalysis.Link.IsDrawn.exists_reroute_upper`: an upper axis.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {U : Set M.carrier} {X : OnComponents r}
  {L₀ : Knot.Link (𝓡 3) M.carrier r} {π : Equiv.Perm (Fin k)} {D₀ : PointedDiagram}
  {e₀ : D₀.Surface → M.carrier} {x y : Fin k → D₀.Surface} {ξ η : Fin k → ℂ → D₀.Surface}

/-- A system of the fixed surface on a surface identified with it. -/
private theorem exists_carried_system {D : PointedDiagram}
    (φ : D₀.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) {e : D.Surface → M.carrier}
    (hφe : ∀ p, e (φ p) = e₀ p) {G : Fin D₀.genus → Circle → D₀.Surface} (hG : IsSystem ∅ G)
    {W : Set M.carrier} (hnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ W ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G j u)) :
    ∃ G' : Fin D.genus → Circle → D.Surface, IsSystem ∅ G' ∧
      (∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ W ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G' j u)) ∧
      (⋃ j, range (G' j)) = φ '' ⋃ j, range (G j) := by
  have hg : D.genus = D₀.genus :=
    (D.isOfType.of_homeomorph φ.symm.toHomeomorph).genus_unique D₀.isOfType
  have hU : (⋃ j, range (φ ∘ G (Fin.cast hg j))) = φ '' ⋃ j, range (G j) := by
    simp only [range_comp, ← image_iUnion]
    exact congrArg _ ((finCongr hg).surjective.iUnion_comp fun i => range (G i))
  have hS := hG.map φ
  refine ⟨fun j => φ ∘ G (Fin.cast hg j), ⟨fun j => hS.isSmoothEmbedding _, fun i j hij =>
    hS.disjoint ((Fin.cast_injective hg).ne hij), fun j => disjoint_empty _, ?_⟩, fun j => ?_, hU⟩
  · rw [hU, ← image_compl_eq (f := ⇑φ) φ.bijective]
    exact hG.isPreconnected_compl.image _ φ.continuous.continuousOn
  · obtain ⟨F, hF, hFe⟩ := hnull (Fin.cast hg j)
    exact ⟨F, hF, fun ζ u h => (hFe ζ u h).trans (hφe _).symm⟩

/-- **A drawn lower axis is rerouted.** -/
theorem IsDrawn.exists_reroute_lower (h : IsDrawn X L₀ U e₀ π x y ξ η)
    {G : Fin D₀.genus → Circle → D₀.Surface} (hG : IsSystem ∅ G)
    (hnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G j u))
    (hξG : Disjoint (axisSet ξ) (⋃ j, range (G j))) {i : Fin k} {ζ : ℂ → D₀.Surface}
    (hζ : IsAxes x y (⋃ j, range (G j)) (update ξ i ζ)) :
    IsDrawn X L₀ U e₀ π x y (update ξ i ζ) η := by
  obtain ⟨Q, comp, L, e, φ, hs, hL, hQ, hφ, hφe, hx, hy, hξ, hη⟩ := h
  obtain ⟨G', hG', hnull', hGU⟩ := exists_carried_system φ hφe hG hnull
  have hupd : (fun m => φ ∘ update ξ i ζ m) = update (fun m => φ ∘ ξ m) i (φ ∘ ζ) :=
    funext fun m => by rcases eq_or_ne m i with rfl | hm <;> simp [*]
  have hζ' := hζ.map φ hφ
  rw [hx, hy, ← hGU, hupd] at hζ'
  obtain ⟨a, ha, hc, hsteps, hpl, -, hax⟩ := hQ.exists_reroute_lower hG' hnull'
    (ξ := fun m => φ ∘ ξ m) ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun m =>
      disjoint_union_right.2 ⟨hξ.avoids m, by
        rw [image_comp, hGU]
        exact disjoint_image_of_injective φ.injective
          (hξG.mono_left (subset_iUnion (fun l => ξ l '' axisSeg) m))⟩⟩ hζ'
  exact ⟨Q.withFamilies ha (INV.isPointedFamily_upper Q.D) hc, comp, L, e, φ, hs.trans hsteps, hL,
    hpl, hφ, hφe, hx, hy, hupd ▸ hax, hη⟩

/-- **A drawn upper axis is rerouted.** -/
theorem IsDrawn.exists_reroute_upper (h : IsDrawn X L₀ U e₀ π x y ξ η)
    {G : Fin D₀.genus → Circle → D₀.Surface} (hG : IsSystem ∅ G)
    (hnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G j u))
    (hηG : Disjoint (axisSet η) (⋃ j, range (G j))) {i : Fin k} {ζ : ℂ → D₀.Surface}
    (hζ : IsAxes y (x ∘ π) (⋃ j, range (G j)) (update η i ζ)) :
    IsDrawn X L₀ U e₀ π x y ξ (update η i ζ) := by
  obtain ⟨Q, comp, L, e, φ, hs, hL, hQ, hφ, hφe, hx, hy, hξ, hη⟩ := h
  obtain ⟨G', hG', hnull', hGU⟩ := exists_carried_system φ hφe hG hnull
  have hupd : (fun m => φ ∘ update η i ζ m) = update (fun m => φ ∘ η m) i (φ ∘ ζ) :=
    funext fun m => by rcases eq_or_ne m i with rfl | hm <;> simp [*]
  have hζ' := hζ.map φ hφ
  rw [← comp_assoc, hx, hy, ← hGU, hupd] at hζ'
  obtain ⟨b, hb, hc, hsteps, hpl, -, hax⟩ := hQ.exists_reroute_upper hG' hnull'
    (η := fun m => φ ∘ η m) ⟨hη.isDisc, hη.left, hη.right, hη.disjoint, fun m =>
      disjoint_union_right.2 ⟨hη.avoids m, by
        rw [image_comp, hGU]
        exact disjoint_image_of_injective φ.injective
          (hηG.mono_left (subset_iUnion (fun l => η l '' axisSeg) m))⟩⟩ hζ'
  exact ⟨Q.withFamilies (INV.isPointedFamily_lower Q.D) hb hc, comp, L, e, φ, hs.trans hsteps, hL,
    hpl, hφ, hφe, hx, hy, hξ, hupd ▸ hax⟩

end FloerAnalysis.Link

end
