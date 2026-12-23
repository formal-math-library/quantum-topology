import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.AlgebraObject
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingComparison
import Canon.HigherCat.MoritaObject
import Canon.Lemmas.HigherCat.AlgUpleVertex
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# An algebra as an object of the Morita category

A completion of the underlying fold Segal space of a space linked to the uple space of composite
algebras of `p` maps by a Dwyer–Kan equivalence to a Morita category of `p`, in which every algebra
that is composite over the terminal shape gives an object.

## Main results

* `HigherBord.exists_isAlgebraObject_of_link`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace HigherBord

/-- An algebra gives an object of a Morita category equivalent to a given completion. -/
theorem exists_isAlgebraObject_of_link {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)
    [hp : IsDeltaMonoidal n p]
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {Y₀ : NUpleSimplicialSpace.{u} (n + 1)} (hY₀ : IsAlgUple p Y₀) (sY₀ : IsNUpleSegal Y₀)
    {Y B : NUpleSimplicialSpace.{u} (n + 1)} (i : (underlyingSegal (n + 1)).obj Y ⟶ B)
    (hi : IsCompletion i)
    (hlink : Relation.EqvGen (fun A A' : NUpleSimplicialSpace.{u} (n + 1) =>
        (∀ K, SSet.KanComplex (A.obj K)) ∧ (∀ K, SSet.KanComplex (A'.obj K)) ∧
          ∃ f : A ⟶ A', ∀ K, IsWeakEquivalence (f.app K)) Y Y₀)
    {A : NDelta.{u} n ⟶ C}
    (hA : DeltaAlg.IsComposite p (fun _ => ⦋0⦌) (NDelta.overProj.{u} (fun _ => ⦋0⦌) ≫ A)) :
    ∃ (X : NUpleSimplicialSpace.{u} (n + 1)) (c : B ⟶ X) (a : X.Obj),
      IsDwyerKanEquivalence c ∧ IsAlgebraObject p X A a := by
  obtain ⟨X, i₀, -, hi₀, hc⟩ := HigherCat.Bridge.exists_completion_with_comparisons Y₀ sY₀
  obtain ⟨c, hc⟩ := hc Y hlink B i hi
  obtain ⟨ι, hι⟩ := hY₀
  obtain ⟨y₀, hy₀⟩ := exists_vertex_of_isComposite p hι (zeroIndex (n + 1))
    (NDelta.overProj.{u} (zeroIndex n) ≫ A) hA
  obtain ⟨y, hy⟩ := objMap_underlyingSegalCounit_surjective (n + 1) Y₀ y₀
  refine ⟨X, c, _, hc, hp, hgood, Y₀, i₀, ι, y, hι, sY₀, hi₀, rfl, ?_⟩
  exact (congrArg (fun t => (ι.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t) hy).trans hy₀

end HigherBord
