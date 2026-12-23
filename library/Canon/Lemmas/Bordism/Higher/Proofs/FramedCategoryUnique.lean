import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FramedCategory
import Canon.Bridge.Proofs.HigherBord.FramedLoops.Invariant
import Canon.Lemmas.Checks.Proofs.HigherCat.CompletionUnique

/-!
# The `(∞, n)`-category of framed bordisms is unique

The completion of the framed bordisms exists in every dimension, and any two completions are
equivalent under the framed bordisms.  A closed framed manifold is one component of loops there.

## Main results

* `HigherBord.exists_isFramedBordismCategory_and_equivalences`
* `HigherBord.exists_isClosedFramedLoop_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat
open scoped Manifold ContDiff

universe u

namespace HigherBord

/-- **There is exactly one category of framed bordisms**, up to equivalence: there is a complete
`n`-fold Segal space, with disjoint unions, to which the framed bordisms are completed, and any two
such completions are joined by maps that are weak homotopy equivalences at every level of every
value, compatibly with the maps from the framed bordisms. -/
theorem exists_isFramedBordismCategory_and_equivalences (n : ℕ) :
    (∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
        B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k) ∧
    ∀ {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
      {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
      {k' : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B'},
      IsFramedBordismCategory k → IsFramedBordismCategory k' →
        ∃ (R C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (r : _ ⟶ R) (b : B ⟶ C) (c : R ⟶ C)
          (c' : R ⟶ C') (b' : B' ⟶ C'), k ≫ b = r ≫ c ∧ k' ≫ b' = r ≫ c' ∧
            (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
            (∀ m K, IsWeakEquivalence ((c.app m).app K)) ∧
            (∀ m K, IsWeakEquivalence ((c'.app m).app K)) ∧
            ∀ m K, IsWeakEquivalence ((b'.app m).app K) :=
  ⟨CobordismGeneral.Models.exists_isFramedBordismCategory n,
    Checks.CompletionUnique.exists_levelwise_equivalences⟩

/-- **A closed framed manifold as a loop.**  In every framed bordism category, at the image of every
empty tuple, the loops that are a given closed framed manifold are exactly one path component. -/
theorem exists_isClosedFramedLoop_iff {n : ℕ} [NeZero n]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) (M : Manifold.ClosedTangentFramed (𝓡∂ n))
    {b : (B.obj (0 : ℕ)).Obj}
    (hb : b ∈ Set.range (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌))) :
    ∃ γ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj,
      ∀ γ', PBordFrGamma.IsClosedFramedLoop k γ' M.carrier M.framing ↔
        SSet.π₀.mk γ' = SSet.π₀.mk γ := by
  obtain ⟨e, rfl⟩ := hb
  obtain ⟨⟨γ, hγ⟩, h⟩ := exists_unique_isClosedFramedLoop_of_isFramedBordismCategory k hk e M
  obtain ⟨-, δ, hδ, h'⟩ := hγ
  exact ⟨γ, fun γ' => ⟨fun hγ' => h γ' γ hγ' ⟨hk, δ, hδ, h'⟩, fun hγ' =>
    ⟨hk, δ, hδ, hγ'.trans h'⟩⟩⟩

end HigherBord
