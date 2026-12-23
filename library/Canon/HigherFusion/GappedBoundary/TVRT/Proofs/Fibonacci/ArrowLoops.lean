/-
Double loops at an arrow, read in a fully faithful image of a space of arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopTransport

/-!
# Double loops at arrows between equivalent objects

Let the arrows from `a` to `b` map fully faithfully to a space `X`, and let `a'` and `b'` be
equivalent to `a` and `b`.  The double loops at an arrow from `a'` to `b'` are double loops at an
object of `X`.

## Main results

* `FurtherProofs.TVRT.exists_obj_loopComparisons`.
-/

open CategoryTheory MonoidalCategory HigherFusion HigherCat HigherCat.NUpleSimplicialSpace
  FusionFieldTheory.Core

universe u v w

noncomputable section

namespace FurtherProofs.TVRT

/-- Every arrow between objects equivalent to `a` and `b` has the double loops of an object of
`X`, if the arrows from `a` to `b` map fully faithfully to `X`. -/
theorem exists_obj_loopComparisons {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 4)}
    (hY : IsCompleteNFoldSegal Y) {X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {a a' b b' : Y.Obj} (ha : IsEquivalentObj Y a a')
    (hb : IsEquivalentObj Y b b') (i : Y.homSpace a b ⟶ X)
    (hi : ∀ f g, IsDwyerKanEquivalence (homSpaceMap i f g)) (f : (Y.homSpace a' b').Obj) :
    ∃ x : X.Obj, ∀ (B : Type w) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B],
      GridComparisons X x B → Nonempty (GridComparisons (Y.homSpace a' b') f B) := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_obj hY ha
  obtain ⟨δ, k₀, k₁⟩ := exists_pathUple_obj hY hb
  have hM := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_pathUple hY) γ δ
  have hA := isCompleteNFoldSegal_homSpace hY a b
  have hA' := isCompleteNFoldSegal_homSpace hY a' b'
  have w₀ := isWeakEquivalence_homSpaceMapOfEq_ev hY 0 h₀ k₀
  have w₁ := isWeakEquivalence_homSpaceMapOfEq_ev hY 1 h₁ k₁
  obtain ⟨g, hg⟩ := (objMap_bijective_of_isWeakEquivalence hM hA' _ (w₁ _)).2 f
  refine ⟨objMap i (objMap (homSpaceMapOfEq (pathUple.ev Y 0) h₀ k₀) g), fun B _ _ _ c => ?_⟩
  have := isEquivalence_loopMap_of_isDwyerKanEquivalence hA hX i (hi _ _)
    (rfl : objMap i (objMap (homSpaceMapOfEq (pathUple.ev Y 0) h₀ k₀) g) = _)
  have := isEquivalence_loopMap_of_isWeakEquivalence hM hA _ w₀ (rfl : objMap _ g = _)
  have := isEquivalence_loopMap_of_isWeakEquivalence hM hA' _ w₁ (rfl : objMap _ g = _)
  obtain ⟨c', -⟩ := exists_loopComparisons_map hM hA'
    (homSpaceMapOfEq (pathUple.ev Y 1) h₁ k₁) (rfl : objMap _ g = _)
    ((c.pullback i rfl).pullback (homSpaceMapOfEq (pathUple.ev Y 0) h₀ k₀) rfl)
  obtain ⟨-, -, -, c'', -⟩ := exists_loopComparisons_of_isEquivalentObj hA' hg c'
  exact ⟨c''⟩

end FurtherProofs.TVRT

end
