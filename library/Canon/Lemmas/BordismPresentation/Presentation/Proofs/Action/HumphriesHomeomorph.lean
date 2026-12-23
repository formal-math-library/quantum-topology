/-
Homeomorphisms of closed oriented surfaces between Humphries systems.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Configuration
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.Intersection
import Canon.Surface.Wajnryb.Proofs.Transport

/-!
# Humphries systems are carried onto one another

For genus at least two a Humphries system is, with the curve `c 0` moved by an isotopy, a
configuration of Wajnryb's presentation, and configurations of two surfaces are carried onto one
another by a homeomorphism which preserves orientation.  So the same holds of Humphries systems,
curve by curve up to isotopy.

## Main results

* `Surface.ClosedOriented.exists_homeomorph_humphries`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.ClosedOriented

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {g : ℕ}

/-- An orientation-preserving homeomorphism carries a Humphries system onto any other of the
same genus at least two, each curve up to isotopy. -/
theorem exists_homeomorph_humphries (Sg : ClosedOriented S g) (Sg' : ClosedOriented S' g)
    (hg : 2 ≤ g) {c : ℕ → Set S} {c' : ℕ → Set S'} (hc : IsHumphriesSystem g c)
    (hc' : IsHumphriesSystem g c') :
    ∃ h : S ≃ₜ S', Sg.orientation.HomeomorphPreserves Sg'.orientation h ∧
      ∀ i ∈ humphriesIndices g, IsotopicWithCompactSupport (h '' c i) (c' i) := by
  obtain ⟨C, d, N, hN, hiso⟩ :=
    BordismPresentation.Action.exists_isWajnrybNeighbourhood Sg hg hc
  obtain ⟨C', d', N', hN', hiso'⟩ :=
    BordismPresentation.Action.exists_isWajnrybNeighbourhood Sg' hg hc'
  have hs : (fun i : Fin (2 * g) => update c 0 C (i + 1)) = fun i : Fin (2 * g) => c (i + 1) :=
    funext fun i => update_of_ne (by omega) _ _
  have hs' : (fun i : Fin (2 * g) => update c' 0 C' (i + 1)) =
      fun i : Fin (2 * g) => c' (i + 1) := funext fun i => update_of_ne (by omega) _ _
  obtain ⟨h, hh, him, h0, -⟩ := Sg.exists_homeomorph_configuration Sg' hg
    (by rw [hs]; exact BordismPresentation.Action.isCurveChain_of_isHumphriesSystem hg hc) hN
    (by rw [hs']; exact BordismPresentation.Action.isCurveChain_of_isHumphriesSystem hg hc') hN'
  rw [update_self, update_self] at h0
  refine ⟨h, hh, fun i hi => ?_⟩
  have hi' : i ≤ 2 * g := by
    simp only [humphriesIndices, if_pos hg, Finset.mem_range] at hi
    omega
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact ((hiso.image_of_isOpenEmbedding h.isOpenEmbedding).symm.trans h0).trans hiso'
  · have := him i hpos hi'
    rw [update_of_ne hpos.ne', update_of_ne hpos.ne'] at this
    rw [this]
    exact .refl _

end Surface.ClosedOriented
