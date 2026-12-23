import Canon.Bridge.Proofs.CraneYetter.Moves.Good
import Canon.Bridge.Proofs.CraneYetter.Moves.MoveSum

/-!
# The sum of signed 4-simplices along bistellar moves and starrings

A signed bistellar move of a coherent pseudo-manifold is an elementary move of the oriented
tuples, so the Crane–Yetter sum does not change along chains of moves, in particular when an edge
is starred.

## Main results

* `CraneYetter.Bridge.facetSum_orientedTuples_eq`: invariance along chains of moves.
* `CraneYetter.Bridge.facetSum_starFacets`: invariance under starring an edge.
-/

open CategoryTheory Canon Canon.StateSum Canon.Pachner

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [Nonempty ι] [DecidableEq ι] {J : ι → C} {V : Type t} [LinearOrder V]
  {F F' : Finset (Finset V)} {σ σ' : Finset V → ℤˣ}

/-- A signed move does not change the sum. -/
theorem facetSum_orientedTuples_signedMove (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hF : IsPseudoFacets F) (hσ : IsCoherent F σ)
    (h : SignedMove (F, σ) (F', σ')) :
    facetSum k J (orientedTuples F' σ') = facetSum k J (orientedTuples F σ) := by
  obtain ⟨hF', hσ'⟩ := hF.coherent_transGen hσ (Relation.TransGen.single h)
  obtain ⟨w, S, hc, he⟩ := h.exists_move hF
  rw [he]
  exact facetSum_move hJ hN (hF.isClosed_orientedTuples hσ)
    (he ▸ hF'.isClosed_orientedTuples hσ') hc

/-- A chain of signed moves does not change the sum. -/
theorem facetSum_orientedTuples_eq (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hF : IsPseudoFacets F) (hσ : IsCoherent F σ)
    (h : Relation.TransGen SignedMove (F, σ) (F', σ')) :
    facetSum k J (orientedTuples F' σ') = facetSum k J (orientedTuples F σ) := by
  suffices ∀ q, Relation.TransGen SignedMove (F, σ) q → ∀ G τ, q = (G, τ) →
      facetSum k J (orientedTuples G τ) = facetSum k J (orientedTuples F σ) from
    this _ h _ _ rfl
  intro q hq
  induction hq with
  | single h =>
    rintro G τ rfl
    exact facetSum_orientedTuples_signedMove hJ hN hF hσ h
  | @tail p q hp h ih =>
    rintro G τ rfl
    obtain ⟨G₀, τ₀⟩ := p
    obtain ⟨hpF, hpσ⟩ := hF.coherent_transGen hσ hp
    exact (facetSum_orientedTuples_signedMove hJ hN hpF hpσ h).trans (ih G₀ τ₀ rfl)

/-- Starring an edge at a new vertex does not change the sum. -/
theorem facetSum_starFacets (hJ : IsCompleteSimpleFamily k J) (hN : familyDimension k J ≠ 0)
    (hF : IsGoodFacets F) {u v w : V} (huv : u ≠ v) (hw : ∀ f ∈ F, w ∉ f)
    (hedge : ∃ f ∈ F, {u, v} ⊆ f) (hσ : IsCoherent F σ) :
    facetSum k J (orientedTuples (starFacets F u v w) (starSign σ u v w)) =
      facetSum k J (orientedTuples F σ) :=
  facetSum_orientedTuples_eq hJ hN hF.toPseudo hσ (hF.transGen_starFacets huv hw hedge hσ)

end CraneYetter.Bridge
