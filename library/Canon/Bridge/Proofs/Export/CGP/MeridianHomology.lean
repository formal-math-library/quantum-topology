/-
Meridians of a link with open tubes: the circle of a disc, and homology of any two of them.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink

/-!
# Meridians of a link off the link alone

Two meridians of one component of a link with open tubes are homologous in the complement of the
link, with nothing else removed.

## Main results

* `Export.loopHomologyClass_meridian_eq`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Two meridians of a component of a link with open tubes are homologous off the link. -/
theorem loopHomologyClass_meridian_eq {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) {γ₁ γ₂ : C(Circle, ↥(L.image)ᶜ)}
    (h₁ : Canon.IsMeridianLoop (Canon.standardOrientation 3) L.image (L.curve i) univ γ₁)
    (h₂ : Canon.IsMeridianLoop (Canon.standardOrientation 3) L.image (L.curve i) univ γ₂) :
    Canon.loopHomologyClass γ₁ = Canon.loopHomologyClass γ₂ := by
  have key : ∀ K : Set (EuclideanSpace ℝ (Fin 3)), K = L.image ∪ ∅ →
      ∀ {δ₁ δ₂ : C(Circle, ↥Kᶜ)},
        Canon.IsMeridianLoop (Canon.standardOrientation 3) K (L.curve i) univ δ₁ →
        Canon.IsMeridianLoop (Canon.standardOrientation 3) K (L.curve i) univ δ₂ →
        Canon.loopHomologyClass δ₁ = Canon.loopHomologyClass δ₂ := by
    rintro K rfl δ₁ δ₂ h h'
    exact hτ.loopHomologyClass_eq isClosed_empty (disjoint_empty _) h h'
  exact key _ (union_empty _).symm h₁ h₂

end Export

end
