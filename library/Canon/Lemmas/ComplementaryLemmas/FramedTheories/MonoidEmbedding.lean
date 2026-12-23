import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# A commutative monoid as a full part of itself

A commutative monoid, as a symmetric monoidal 3-category with identity morphisms only, is a full
sub-3-category of itself: a target for framed theories whose values are elements of the monoid.

## Main definitions

* `ComplementaryLemmas.monoidEmbedding`: the embedding.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace ComplementaryLemmas

/-- A commutative monoid as a full part of itself. -/
def monoidEmbedding (M : Type) [AddCommMonoid M] :
    FullEmbedding ((gammaConst 3).obj (AddCommMonCat.of M))
      ((gammaConst 3).obj (AddCommMonCat.of M)) where
  model := (gammaConst 3).obj (AddCommMonCat.of M)
  model_complete := isSymmetricMonoidalComplete_gammaConst 3 M
  toBase := 𝟙 _
  toBase_weakEquivalence _ _ := isWeakEquivalence_id _
  incl := 𝟙 _
  fullyFaithful x y := by
    rw [NatTrans.id_app, homSpaceMap_id]
    exact isDwyerKanEquivalence_id_hom _

end ComplementaryLemmas

end
