import Mathlib.CategoryTheory.CodiscreteCategory
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.EquivalenceInvariance
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory

/-!
# Stable ∞-categories with several zero objects

The nerve of a codiscrete category is equivalent to the zero stable ∞-category.  It has many
endofunctors, and each of them is exact.

## Main results

* `ComplementaryLemmas.isExactFunctor_of_isEquivalence`: equivalences are exact.
* `ComplementaryLemmas.isStableCategory_codiscrete`, `ComplementaryLemmas.isIdempotentComplete_codiscrete`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace ComplementaryLemmas

/-- An equivalence is an exact functor. -/
theorem isExactFunctor_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F) :
    IsExactFunctor F := by
  have := hF.1
  have := hF.2.1
  refine ⟨fun _ hz => hF.isZeroVertex_app hz, fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h => ?_⟩
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have hz := (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
    (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2.2.2 h
  exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (z ≫ F))
    (τ₂ := (unitSquareTriangle 1 0).map (z ≫ F)) (σ₁ := τ₁.map F) (σ₂ := τ₂.map F)
    (congrArg (F.app _) h₁) (congrArg (F.app _) h₂)).2.2.1 (hF.isPushoutSquare_comp hz)

/-- The nerve of a codiscrete category with one object is terminal. -/
noncomputable def isTerminalCodiscrete : IsTerminal (nerve (Codiscrete PUnit.{u + 1})) :=
  .ofUniqueHom (fun _ => SSet.const (nerveEquiv.symm ⟨PUnit.unit⟩)) fun _ _ => by ext

variable {T : Type u} (t : T)

/-- The codiscrete categories that have an object are equivalent. -/
def codiscreteEquivalence : Codiscrete PUnit.{u + 1} ≌ Codiscrete T where
  functor := Codiscrete.functor fun _ => t
  inverse := Codiscrete.functor fun _ => PUnit.unit
  unitIso := Codiscrete.natIso
  counitIso := Codiscrete.natIso

include t

/-- The nerve of a codiscrete category that has an object is a stable ∞-category. -/
theorem isStableCategory_codiscrete : IsStableCategory (nerve (Codiscrete T)) :=
  isStableCategory_of_isEquivalence
    (CoherentNerve.isEquivalence_nerveMap (codiscreteEquivalence t))
    (SSet.ZeroCategory.isStableCategory_of_isTerminal isTerminalCodiscrete)

/-- The nerve of a codiscrete category that has an object is idempotent complete. -/
theorem isIdempotentComplete_codiscrete : IsIdempotentComplete (nerve (Codiscrete T)) :=
  (FoundationalLemmas.exists_isColimitCocone_iff_of_isEquivalence
    (CoherentNerve.isEquivalence_nerveMap (codiscreteEquivalence t)) _).1 fun p =>
      ⟨SSet.yonedaEquiv ((SSet.ZeroCategory.isTerminalCoconeSpace isTerminalCodiscrete p).from _),
        (SSet.ZeroCategory.isZeroVertex_of_isTerminal
          (SSet.ZeroCategory.isTerminalCoconeSpace isTerminalCodiscrete p) _).1⟩

end ComplementaryLemmas
