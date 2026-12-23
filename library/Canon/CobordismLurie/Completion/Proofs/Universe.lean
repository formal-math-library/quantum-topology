import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.Completion.Proofs.Diagram

/-!
# Completions in any universe

A `Γ`-object with a levelwise weak equivalence to a symmetric monoidal `n`-fold Segal space with
Kan levels has a completion, and every completion of it is a symmetric monoidal complete `n`-fold
Segal space, in every universe. The lift of a small such object is one again.

## Main results

* `CobordismLurie.Completion.exists_isCompletionOfGamma_of_symmetricMonoidal`
* `CobordismLurie.Completion.exists_isCompletionOfGamma_liftGamma`
* `CobordismLurie.Completion.isSymmetricMonoidalComplete_of_isCompletionOfGamma_liftGamma`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge

namespace CobordismLurie.Completion

variable {n : ℕ} {A S : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (c : A ⟶ S)
  (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K)) (hS : IsSymmetricMonoidal S)
  (kS : ∀ m K, SSet.KanComplex ((S.obj m).obj K))

include hc hS kS

omit hS kS in
/-- The comparison with the diagram is a levelwise weak equivalence. -/
theorem isWeakEquivalence_comp_toDiagramAndBack (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((c ≫ toDiagramAndBack S).app m).app K) :=
  (hc m K).comp (isWeakEquivalence_of_isIso ((toGammaSpaceLevel S m).inv.app K))

/-- A `Γ`-object with a levelwise weak equivalence to a symmetric monoidal `n`-fold Segal space
with Kan levels has a completion. -/
theorem exists_isCompletionOfGamma_of_symmetricMonoidal :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : A ⟶ B), IsCompletionOfGamma k := by
  obtain ⟨P, B, j, i, hj, hi⟩ := exists_isCompletion_of_comparison (c ≫ toDiagramAndBack S)
    (isWeakEquivalence_comp_toDiagramAndBack c hc) (isSymmetricMonoidal_toGammaSpace hS kS)
  exact ⟨B, j ≫ i, P, j, i, rfl, hj, hi⟩

/-- Every completion of such a `Γ`-object is a symmetric monoidal complete `n`-fold Segal
space. -/
theorem isSymmetricMonoidalComplete_of_isCompletionOfGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B} (hk : IsCompletionOfGamma k) :
    IsSymmetricMonoidalComplete B := by
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  exact isSymmetricMonoidalComplete_of_isCompletion (c ≫ toDiagramAndBack S)
    (isWeakEquivalence_comp_toDiagramAndBack c hc) (isSymmetricMonoidal_toGammaSpace hS kS)
    j i hj hi

omit hc hS kS

variable {A₀ S₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (c₀ : A₀ ⟶ S₀)
  (hc₀ : ∀ m K, IsWeakEquivalence ((c₀.app m).app K)) (hS₀ : IsSymmetricMonoidal S₀)
  (kS₀ : ∀ m K, SSet.KanComplex ((S₀.obj m).obj K))

include hc₀ hS₀ kS₀

/-- The lift of a small `Γ`-object with a levelwise weak equivalence to a symmetric monoidal one
with Kan levels has such an equivalence. -/
theorem exists_lifted_comparison :
    ∃ (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (c : liftGamma.{u} A₀ ⟶ S),
      (∀ m K, IsWeakEquivalence ((c.app m).app K)) ∧ IsSymmetricMonoidal S ∧
        ∀ m K, SSet.KanComplex ((S.obj m).obj K) := by
  refine ⟨liftGamma.{u} S₀,
    Functor.whiskerRight c₀ ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}),
    fun m K => CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (hc₀ m K),
    AnyUniverse.isSymmetricMonoidal_liftGamma hS₀, fun m K => ?_⟩
  have := kS₀ m K
  exact CobordismGeneral.Localisation.kanComplex_ulift.{u} _

/-- The lift of such a small `Γ`-object has a completion in every universe. -/
theorem exists_isCompletionOfGamma_liftGamma :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : liftGamma.{u} A₀ ⟶ B),
      IsCompletionOfGamma k := by
  obtain ⟨S, c, hc, hS, kS⟩ := exists_lifted_comparison.{u} c₀ hc₀ hS₀ kS₀
  exact exists_isCompletionOfGamma_of_symmetricMonoidal c hc hS kS

/-- Every completion of the lift of such a small `Γ`-object is symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_of_isCompletionOfGamma_liftGamma
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : liftGamma.{u} A₀ ⟶ B}
    (hk : IsCompletionOfGamma k) : IsSymmetricMonoidalComplete B := by
  obtain ⟨S, c, hc, hS, kS⟩ := exists_lifted_comparison.{u} c₀ hc₀ hS₀ kS₀
  exact isSymmetricMonoidalComplete_of_isCompletionOfGamma c hc hS kS hk

end CobordismLurie.Completion
