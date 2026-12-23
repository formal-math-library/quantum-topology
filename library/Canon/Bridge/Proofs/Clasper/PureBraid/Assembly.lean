/-
Habiro's Theorem 5.12 assembled from one move and the models of claspers.
-/
import Canon.Bridge.Proofs.Clasper.BraidBall
import Canon.Bridge.Proofs.Clasper.PureBraid.ModelChange
import Canon.Bridge.Proofs.Clasper.PureBraid.TreeWordMove
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeEquivalence

/-!
# `C_k`-equivalence and pure braid commutators

Given that a single `C_k`-move gives `C_k`-equivalent links of the other part of the library and given the
maps between the two parts of the library' models of claspers, `C_k`-equivalence is `P'_k`-equivalence: the
moves of both sides are translated, and in a connected manifold the latter is an equivalence.

## Main results

* `Clasper.Link.cEquivalent_iff_pEquivalent_of_moves`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Clasper.Link

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M]
  {a c : ℕ} {P : Fin a × Bool → M}

section Euclidean

variable {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [IsManifold J ∞ M] [T2Space M]
  {o : Manifold.Orientation J M} {k : ℕ}

/-- If single `C_k`-moves become `C_k`-equivalences of the other part of the library, `C_k`-equivalent links
are `P'_k`-equivalent. -/
theorem pEquivalentUpToIsotopy_of_cEquivalent
    (hmove : ∀ δ δ' : Link J M P c, δ.IsCMove o k δ' →
      δ.toProperLink.IsCkEquivalent o.toOther k δ'.toProperLink)
    {γ γ' : Link J M P c} (h : γ.CEquivalent o k γ') : γ.PEquivalentUpToIsotopy k γ' := by
  refine (pEquivalentUpToIsotopy_iff_isPkPrimeEquivalent (o := o)).2
    (Canon.ProperLink.IsCkEquivalent.isPkPrimeEquivalent ?_)
  induction h with
  | rel A B hAB =>
    rcases hAB with hAB | hAB
    · exact hmove A B hAB
    · exact .rel _ _ (Or.inr hAB.isIsotopic_toProperLink)
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- **Habiro, Theorem 5.12**, from the translation of a single move over models on space and
from the maps between the models of claspers. -/
theorem cEquivalent_iff_pEquivalent_of_moves [Nonempty M] (T : Manifold3.Oriented I M)
    (γ γ' : Link I M P c) {k : ℕ} (hk : 1 ≤ k) (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel)
    (hmove : ∀ (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) [IsManifold J ∞ M] [T2Space M]
      (o : Manifold.Orientation J M) (δ δ' : Link J M P c), δ.IsCMove o k δ' →
        δ.toProperLink.IsCkEquivalent o.toOther k δ'.toProperLink) :
    γ.CEquivalent T.orientation k γ' ↔ γ.PEquivalentUpToIsotopy k γ' := by
  have := T.t2Space
  refine cEquivalent_iff_pEquivalent_of_euclidean T γ γ' fun J _ U δ δ' => ?_
  exact ⟨fun h => pEquivalentUpToIsotopy_of_cEquivalent (hmove J U.orientation) h, fun h =>
    cEquivalent_of_isPkPrimeEquivalent m hm haxis S hk
      ((pEquivalentUpToIsotopy_iff_isPkPrimeEquivalent (o := U.orientation)).1 h)⟩

end Clasper.Link
