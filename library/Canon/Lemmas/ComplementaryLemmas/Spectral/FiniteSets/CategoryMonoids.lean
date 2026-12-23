import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AdditiveMonoids
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.CategoryStacks
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Commutative monoid objects of a small category
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet ComplementaryLemmas.NerveMonoids

noncomputable section

namespace ComplementaryLemmas.Spectral.CategoryStacks

variable {D : Type w} [Category.{w} D]

instance [Preadditive D] : Preadditive (Stack D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.object ⟶ Y.object))
  add_comp X Y Z f f' g := Preadditive.add_comp X.object Y.object Z.object f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add X.object Y.object Z.object f g g'

end ComplementaryLemmas.Spectral.CategoryStacks
