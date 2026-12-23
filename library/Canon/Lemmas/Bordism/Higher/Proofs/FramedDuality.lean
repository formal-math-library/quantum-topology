import Canon.Bridge.Proofs.HigherBord.BordismCategories
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.RecursiveAdjoints.Proofs

/-!
# Objects of the category of framed bordisms are `n`-dualizable

Calaque and Scheimbauer call an object `2`-dualizable when it has a dual and the evaluation and
coevaluation have adjoints; `n`-dualizable objects go on like this, with the units and counits of
these adjunctions, up to the `(n - 1)`-morphisms.  In the completion of the `n`-framed bordisms all
objects have duals in the homotopy category, and all morphisms of dimensions `1, …, n - 1` have left
and right adjoints in homotopy 2-categories, in particular these.

## Main results

* `HigherBord.exists_hasDualsRec_of_isCompletionOfGamma`
-/

open CategoryTheory HigherCat CobordismLurie

namespace HigherBord

variable {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A completion of the framed bordisms is a category of framed bordisms, also after the change of
universe. -/
theorem exists_isFramedBordismCategory_of_isCompletionOfGamma {k : PBordFrGamma n n ⟶ B}
    (hk : IsCompletionOfGamma k) :
    ∃ k' : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B,
      IsFramedBordismCategory k' := by
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  let e : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
      PBordFrGamma n n :=
    { app := fun m => { app := fun K => { app := fun _ => ↾ULift.down } } }
  refine ⟨_, P, e ≫ j, i, rfl, fun m K => ?_, hi⟩
  have : IsIso ((e.app m).app K) := ⟨{ app := fun _ => ↾ULift.up }, rfl, rfl⟩
  exact (isWeakEquivalence_of_isIso _).comp (hj m K)

/-- **The objects of the `(∞, n)`-category of `n`-framed bordisms are `n`-dualizable.**  Every
completion `B` of the framed bordisms, `n ≥ 1`, is a symmetric monoidal `(∞, n)`-category in which
every object has a dual in the homotopy category and every `j`-morphism, `0 < j < n`, has a left and
a right adjoint in a homotopy 2-category.  So the evaluation and the coevaluation of an object have
adjoints, the units and counits of these have adjoints, and so on. -/
theorem exists_hasDualsRec_of_isCompletionOfGamma (hn : 1 ≤ n) {k : PBordFrGamma n n ⟶ B}
    (hk : IsCompletionOfGamma k) :
    ∃ hB : IsSymmetricMonoidalComplete B, HasDualsRec B hB := by
  obtain ⟨k', hk'⟩ := exists_isFramedBordismCategory_of_isCompletionOfGamma hk
  have hB := (isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2.2.2.2.2 B k hk
  exact ⟨hB, (adjoints_and_duals_are_recursive_proved.2 n hn B hB).1
    (FurtherNotions.hasDuals_of_isFramedBordismCategory hn hk')⟩

end HigherBord
