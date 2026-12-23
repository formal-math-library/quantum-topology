import Canon.CobordismSingularities.Collar.Proofs.ConeProduct
import Canon.CobordismSingularities.Collar.Proofs.Export
import Canon.CobordismSingularities.Collar.Proofs.PhiValid
import Canon.CobordismSingularities.Proofs.Looping.Export

/-!
# Functors are pairs, given an encoding with models at the labels

At every label of the greatest codimension the products with the link are bordisms of the datum,
and targets with duals see the standard end and half cell as equivalences; the products take
them to the link and the cone.  So functors out of the bordisms of a datum are pairs as soon as
there are an encoding of the datum and of the shorter one and, for each label, a model of the
products.

## Main results

* `CobordismSingularities.Collar.isWeakEquivalence_evalPairs_of_isLabelModel`: functors are
  pairs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityDatum n (k + 1)}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {F : Diagram n} {U W : Sub F}
  {g : Functor.uncurry.obj X.below.bord ⟶ U.toDiagram}
  {f : Functor.uncurry.obj X.bord ⟶ W.toDiagram}
  {V : X.Label (Fin.last (k + 1)) → Sub F}

/-- **Functors are pairs**: given an encoding of the bordisms of the datum and of the shorter one
in which the parts of different labels meet in that of the shorter datum and each part is a model
of the products with the link, for targets with duals. -/
theorem isWeakEquivalence_evalPairs_of_isLabelModel (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (hg : IsEquivFor C g) (hf : IsEquivFor C f)
    (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U) (hW : attached U V ≤ W)
    (he : IsEquivFor C (Sub.homOfLE hW))
    (wι : Functor.uncurry.map X.inclusion ≫ f = g ≫ Sub.homOfLE ((le_attached U V).trans hW))
    (h : ∀ x, IsLabelModel C g f ((part_le_attached U V x).trans hW)
      (phiBelow (isProductLabel X x)) (sourcePhi (isProductLabel X x))
      (toSource (n - (k + 1)) n)) :
    IsWeakEquivalence (X.evalPairs C) :=
  have hd : k + (n - (k + 1) + 1) = n := by have := X.length_le; omega
  isWeakEquivalence_evalPairs (isTarget_of_isSymmetricMonoidalComplete hC)
    (fun x => isProductLabel X x) hg hf hmeet hW he wι h
    (Looping.isEquivFor_cellNat_endCell hC hD hd) (Looping.isEquivFor_cellNat_halfCell hC hD hd)
    (targetCells_halfCell hd) (fun x => phiBelow_endCell X x (isProductLabel X x) hd)
    fun x => sourcePhi_halfCell X x (isProductLabel X x) hd

end CobordismSingularities.Collar

end
