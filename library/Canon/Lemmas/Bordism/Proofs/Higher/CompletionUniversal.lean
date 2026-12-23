import Canon.Bordism.Higher.Completion.Proofs
import Canon.Lemmas.HigherCat.Proofs.CompletionUniversal

/-!
# The completions of the bordisms are universal

Calaque and Scheimbauer define the `(∞, n)`-categories of bordisms and of framed bordisms as the
completions of the n-fold Segal spaces of bordisms.  By their Definition 2.14 the map to the
completion is, in the homotopy category, universal among the maps to complete n-fold Segal spaces.
The completions `CobordismLurie.IsCompletionOfGamma` of the `Γ`-objects of bordisms and of framed
bordisms are exactly the maps with this property.

## Main results

* `HigherBord.isCompletionOfGamma_pBordFrGamma_iff`
* `HigherBord.isCompletionOfGamma_pBordGamma_iff`
-/

open CategoryTheory HigherCat CobordismLurie

namespace HigherBord

variable {H : Type*} [Category* H]

/-- **The framed bordism category is the universal completion.**  Let `L` be any localisation of
the n-uple simplicial spaces at the levelwise weak homotopy equivalences.  A map `k` from the
`Γ`-object of `n`-framed bordisms to `B` exhibits `B` as its completion if and only if every `B⟨m⟩`
is a complete n-fold Segal space and every map from `L PBordFr⟨m⟩` to the image `L Z` of a complete
n-fold Segal space factors in exactly one way through `L k⟨m⟩`. -/
theorem isCompletionOfGamma_pBordFrGamma_iff {n : ℕ} (L : NUpleSimplicialSpace.{0} n ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ K, IsWeakEquivalence (f.app K)]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (k : PBordFrGamma n n ⟶ B) :
    IsCompletionOfGamma k ↔ ∀ m, IsCompleteNFoldSegal (B.obj m) ∧
      ∀ Z : NUpleSimplicialSpace.{0} n, IsCompleteNFoldSegal Z →
        Function.Bijective fun f : L.obj (B.obj m) ⟶ L.obj Z => L.map (k.app m) ≫ f :=
  isCompletionOfGamma_iff_universal L k fun P j hj kP =>
    ((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2.2.2.1 P j hj kP).1

/-- **The bordism category is the universal completion.**  Let `d ≤ n` and let `L` be any
localisation of the d-uple simplicial spaces at the levelwise weak homotopy equivalences.  A map `k`
from the `Γ`-object of `n`-dimensional bordisms, cut along `d` directions, to `B` exhibits `B` as
its completion if and only if every `B⟨m⟩` is a complete d-fold Segal space and every map from
`L PBord⟨m⟩` to the image `L Z` of a complete d-fold Segal space factors in exactly one way through
`L k⟨m⟩`. -/
theorem isCompletionOfGamma_pBordGamma_iff {n d : ℕ} (hd : d ≤ n)
    (L : NUpleSimplicialSpace.{0} d ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ K, IsWeakEquivalence (f.app K)]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (k : PBordGamma n d ⟶ B) :
    IsCompletionOfGamma k ↔ ∀ m, IsCompleteNFoldSegal (B.obj m) ∧
      ∀ Z : NUpleSimplicialSpace.{0} d, IsCompleteNFoldSegal Z →
        Function.Bijective fun f : L.obj (B.obj m) ⟶ L.obj Z => L.map (k.app m) ≫ f :=
  isCompletionOfGamma_iff_universal L k fun P j hj kP =>
    (((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).1 d hd).2.2.1 P j hj kP).1

end HigherBord
