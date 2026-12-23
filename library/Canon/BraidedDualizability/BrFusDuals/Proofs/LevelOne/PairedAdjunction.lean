/-
2-morphisms into and out of composites that are free along one factor.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Loops
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.MateComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.Lemmas.BraidedDualizability.AdjointAlongBase
import Canon.Lemmas.BraidedDualizability.FreeHComposite

/-!
# Free cells into and out of composites

A 2-morphism into (out of) a composite `f ≫ g` is free of rank one along a factor when a centered
bimodule category representing it is generated freely by one object over that factor.

* `BraidedDualizability.LevelOne.FreeIntoFst`, `FreeIntoSnd`, `FreeOutOfFst`, `FreeOutOfSnd`: the
  four properties.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

section FactorFree

variable {i j l : (oneLabels P).Bicat C₀} {r : i ⟶ l} {f : i ⟶ j} {g : j ⟶ l}

/-- A 2-morphism into a composite free of rank one on the right along the first factor. -/
def FreeIntoFst (φ : r ⟶ f ≫ g) : Prop :=
  ∃ (M : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r) (labelProduct f g))
    (m : M.1.carrier), twoMor P C₀ (f := r) (g := f ≫ g) M = φ ∧
      ((labelComposite f g).balanced.functor.flip.obj (𝟙_ _) ⋙
        (MonoidalRightAction.curriedAction (labelProduct f g).1.carrier
          M.1.carrier).flip.obj m).IsEquivalence

/-- A 2-morphism into a composite free of rank one on the right along the second factor. -/
def FreeIntoSnd (φ : r ⟶ f ≫ g) : Prop :=
  ∃ (M : S.Two (X := i.val) (Y := l.val) ((oneLabels P).label C₀ r) (labelProduct f g))
    (m : M.1.carrier), twoMor P C₀ (f := r) (g := f ≫ g) M = φ ∧
      ((labelComposite f g).balanced.functor.obj (𝟙_ _) ⋙
        (MonoidalRightAction.curriedAction (labelProduct f g).1.carrier
          M.1.carrier).flip.obj m).IsEquivalence

/-- A 2-morphism out of a composite free of rank one on the left along the first factor. -/
def FreeOutOfFst (φ : f ≫ g ⟶ r) : Prop :=
  ∃ (M : S.Two (X := i.val) (Y := l.val) (labelProduct f g) ((oneLabels P).label C₀ r))
    (m : M.1.carrier), twoMor P C₀ (f := f ≫ g) (g := r) M = φ ∧
      ((labelComposite f g).balanced.functor.flip.obj (𝟙_ _) ⋙
        (MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier
          M.1.carrier).flip.obj m).IsEquivalence

/-- A 2-morphism out of a composite free of rank one on the left along the second factor. -/
def FreeOutOfSnd (φ : f ≫ g ⟶ r) : Prop :=
  ∃ (M : S.Two (X := i.val) (Y := l.val) (labelProduct f g) ((oneLabels P).label C₀ r))
    (m : M.1.carrier), twoMor P C₀ (f := f ≫ g) (g := r) M = φ ∧
      ((labelComposite f g).balanced.functor.obj (𝟙_ _) ⋙
        (MonoidalLeftAction.curriedAction (labelProduct f g).1.carrier
          M.1.carrier).flip.obj m).IsEquivalence

end FactorFree

end BraidedDualizability.LevelOne

end
