import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscretePoints
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.Values

/-!
# Spectral points
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.Spectral

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] (spec : Jᵒᵖ ⥤ C)

/-- The functor of points `X ↦ (A ↦ Hom(Spec A, X))`. -/
def spectralPoints : C ⥤ J ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft J Cᵒᵖ (Type u)).obj spec.rightOp

variable [spec.Full] [spec.Faithful]

end ComplementaryLemmas.Spectral

end
