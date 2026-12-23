import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CompletionInvariance
import Canon.Bordism.Higher.Completion.Proofs
import Canon.HigherCat.InftyCategory

/-!
# Bordisms as examples of higher categories

The notions of `Canon.HigherCat` are made for categories of bordisms.  This file shows that these
satisfy them.  For `n ≥ 1` the `n`-dimensional bordisms of Calaque and Scheimbauer, cut along `n`
directions, form a symmetric monoidal `n`-fold Segal space, and their completion is a symmetric
monoidal `(∞, n)`-category.  That of the `n`-framed bordisms has duals for objects and adjoints for
morphisms of every dimension below `n`.

The levels of the spaces of bordisms are not Kan complexes, so a Segal space of bordisms is a
diagram of Kan complexes that receives a levelwise weak equivalence from them.

## Main results

* `FurtherNotions.exists_bord`: the `(∞, n)`-category of bordisms, with its steps.
* `FurtherNotions.hasDuals_of_isFramedBordismCategory`: categories of framed bordisms have duals.
* `FurtherNotions.exists_framedBord`: the `(∞, n)`-category of framed bordisms, with its duals.
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherBord

namespace FurtherNotions

variable {n : ℕ}

/-- **The symmetric monoidal `(∞, n)`-category of bordisms**, `n ≥ 1`.  The `n`-dimensional
bordisms, cut along `n` directions, have a replacement `P` by Kan complexes, and `P` has a
completion `B` at every finite pointed set.  Both are symmetric monoidal under disjoint union.  The
value of `P` at `⟨1⟩` is an `n`-fold Segal space, so also an `n`-uple Segal space, and that of `B`
is complete: an `(∞, n)`-category. -/
theorem exists_bord (hn : 1 ≤ n) :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordGamma n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ (∀ m, IsCompletion (i.app m)) ∧
      IsSymmetricMonoidal P ∧ IsNUpleSegal (P.obj (1 : ℕ)) ∧ IsNFoldSegal (P.obj (1 : ℕ)) ∧
      IsSymmetricMonoidal B ∧ IsCompleteNFoldSegal (B.obj (1 : ℕ)) ∧
      IsInftyNCategory (B.obj (1 : ℕ)) := by
  obtain ⟨-, -, hS, ⟨B, k, P, j, i, hk, hj, hi⟩, hB⟩ :=
    (isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).1 n le_rfl
  obtain ⟨hs, hc⟩ := hB B k ⟨P, j, i, hk, hj, hi⟩
  obtain ⟨n, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  exact ⟨P, B, j, i, hj, hi, hS P j hj fun m K => (hi m).1.1.kanComplex_obj 0 K.unop, (hi _).1.1,
    (hi _).1, hs, hc _, hc _⟩

/-- A category of framed bordisms is a completion of a replacement of the framed bordisms, also
without the change of universe. -/
theorem exists_of_isFramedBordismCategory {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordFrGamma n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  refine ⟨P, CobordismGeneral.Models.uliftUnit _ ≫ j, i, fun m K => ?_, hi⟩
  have : IsIso (((CobordismGeneral.Models.uliftUnit (PBordFrGamma n n)).app m).app K) :=
    ⟨{ app := fun _ => ↾ULift.down }, rfl, rfl⟩
  exact (isWeakEquivalence_of_isIso _).comp (hj m K)

/-- **Categories of framed bordisms have duals.**  For `n ≥ 1` every symmetric monoidal
`(∞, n)`-category of `n`-framed bordisms has duals for objects and adjoints for morphisms of every
dimension below `n`. -/
theorem hasDuals_of_isFramedBordismCategory (hn : 1 ≤ n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) : HasDuals B := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, j, i, hj, hi⟩ := exists_of_isFramedBordismCategory hk
  exact hasDuals_of_comparison (framedComparison (d + 1))
    (isWeakEquivalence_framedComparison_app (d + 1)) j i hj hi

/-- **The symmetric monoidal `(∞, n)`-category of framed bordisms**, `n ≥ 1`, exists.  It has duals:
every object is fully dualizable, and the `j`-morphisms have adjoints for `0 < j < n`. -/
theorem exists_framedBord (hn : 1 ≤ n) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B),
      IsFramedBordismCategory k ∧ IsSymmetricMonoidalComplete B ∧ HasDuals B ∧
      (∀ x : (B.obj (1 : ℕ)).Obj, IsFullyDualizable B x) ∧
      HasAdjoints (B.obj (1 : ℕ)) ∧ ∀ j, 0 < j → j < n → AdmitsAdjoints j (B.obj (1 : ℕ)) := by
  obtain ⟨P, B, j, i, hj, hi⟩ := exists_isCompletion_pBordFrGamma_ulift.{0} n
  have hk : IsFramedBordismCategory (j ≫ i) := ⟨P, j, i, rfl, hj, hi⟩
  obtain ⟨P', j', i', hj', hi'⟩ := exists_of_isFramedBordismCategory hk
  obtain ⟨hs, hd, hx⟩ := (isFullyDualizable_of_isCompletion_pBordFrGamma_proved n hn).2 B (j' ≫ i')
    ⟨P', j', i', rfl, hj', hi'⟩
  exact ⟨B, j ≫ i, hk, hs, hd, hx, hd.2, hd.2⟩

end FurtherNotions
