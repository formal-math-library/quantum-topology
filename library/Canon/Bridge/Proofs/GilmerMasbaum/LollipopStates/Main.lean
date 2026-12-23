/-
The standard models of lollipop trees.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopLattice
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.ColouringSums
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DrawingVector
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DrawnGraph
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.SingleLoop

/-!
# Lollipop trees have standard models

A lollipop tree of genus at least two is, up to the parameters of its strips, a tree drawn below a
row of holes, where its skeins have the vectors of the sums of the stable tangles of their states:
the loop round the hole for one loop coloured `1`, the tree of forks for halved sticks.  A single
loop is a loop round the one hole.

## Main results

* `WRT.hasStandardModel_of_isLollipopTree`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace WRT

open Canon Canon.BHMVPlanar

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F}

/-- **Lollipop trees have standard models.** -/
theorem hasStandardModel_of_isLollipopTree {g nV nE m : ℕ} {G : Skein.StripGraph F nV nE}
    {loop : Fin g → Fin nE} (hG : IsClosedLollipopTree G loop) (hm : 1 ≤ m) {A : ℂˣ}
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) :
    HasStandardModel G loop o A m δ hδ0 := by
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := hδ.trans (by ring)
  rcases hG.2.2.2.2 with ⟨rfl, -, -⟩ | ⟨hg, -⟩
  · exact hasStandardModel_of_isLollipopTree_one hG A hδA hδ0
  obtain ⟨ψ, hψ, slot, L, R, π, X, Y, η, τ, rev, G', hI, hL, hR, hLR, hLu, hRu, hπ, hends, hrev₀,
    -, hup, hd, hiff⟩ := exists_drawnGraph hg hG o
  obtain ⟨E, hE⟩ := hI.exists_treeColourings hG.2.2 hm rfl hL hR hLR hπ
  have hsize : (Bracketing.node L.shape R.shape).size = g := by
    have := congrArg List.length hπ
    rw [List.length_append, List.length_ofFn] at this
    rwa [Bracketing.size, EdgeTree.size_shape, EdgeTree.size_shape]
  -- the skein of an admissible colouring is the sum of its states
  have hsum : ∀ c : Fin nE → ℕ, (∀ v, IsVertexColour G c v) →
      (∀ e, ∀ j : ℕ, j < c e →
        IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) →
      ∀ z, G.IsColouredSkein o A c z →
        transferVector ψ o hψ A z = ∑ D : ∀ e, TemperleyLiebB.Diagram (c e) (c e),
          (∏ e, (TemperleyLiebB.TL.basis ℂ δ (c e)).repr
            (TemperleyLiebB.jonesWenzl ℂ δ (c e)) (D e)) •
          rowVector A hδ0 (fun t => c (loop (π t))) (EdgeTree.rootState δ loop c D L R) := by
    intro c hc hΔ z hz
    have hhalf : ∀ v, ∑ h ∈ G'.halfEdges v, c h.1 = ∑ h ∈ G.halfEdges v, c h.1 := fun v =>
      Finset.sum_nbij' (fun h => (h.1, xor h.2 (rev h.1))) (fun h => (h.1, xor h.2 (rev h.1)))
        (fun h hh => by simpa [Skein.StripGraph.halfEdges, hends, Bool.xor_assoc] using hh)
        (fun h hh => by simpa [Skein.StripGraph.halfEdges, hends, Bool.xor_assoc] using hh)
        (fun h _ => by simp) (fun h _ => by simp) (fun h _ => rfl)
    exact transferVector_eq_sum_rootState o ψ hψ (by omega) hI hends hL hR hLR hLu hRu hrev₀ hup hπ
      hd A hδA hδ0 (fun v h hh => by
        rw [hhalf]
        exact (hc v).1 (h.1, xor h.2 (rev h.1))
          (by simpa [Skein.StripGraph.halfEdges, hends] using hh))
      (fun v => (hhalf v).symm ▸ (hc v).2)
      ((hiff A c (fun v => (hc v).1) (fun v => (hc v).2) hΔ z).2 hz)
  refine ⟨ψ, hψ, _, π, E, hsize, fun σ => ⟨(hE σ).1, (hE σ).2.2⟩, fun i z hz => ?_,
    fun σ y hy => ?_⟩
  · rw [hsum _ (isVertexColour_single hG.2.2 i) (isUnit_chebyshevS_single _ i) z hz]
    exact sum_smul_rowVector_rootState_single hδ hδ0 hI hL hR hLR π i rfl
  · rw [hsum _ (isVertexColour_halfStickColouring hG.2.2 σ.2)
      (isUnit_chebyshevS_halfStickColouring hG.2.2 hm hord σ.2) y hy]
    exact sum_smul_rowVector_rootState_halfStick hm hord hδ hδ0 hG.2.2 hI hL hR hLR π hπ E hE σ rfl

end WRT

end
