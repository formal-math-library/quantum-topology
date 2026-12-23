import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Levelwise equivalences of essentially constant spaces of functors

A map of essentially constant n-uple simplicial spaces is a levelwise weak equivalence as soon as
it is one on the spaces of objects.  Restriction of symmetric monoidal functors along a map of
`Γ`-objects is compatible with evaluation at an object and at its image.

## Main results

* `CobordismLurie.Framed.isWeakEquivalence_app_of_core`
* `CobordismLurie.Framed.precomp_app_evalObj`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.Framed

variable {n : ℕ}

/-- A map of essentially constant spaces that is a weak equivalence on the spaces of objects is
one at every level. -/
theorem isWeakEquivalence_app_of_core {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (hX : IsEssentiallyConstant X) (hY : IsEssentiallyConstant Y)
    (hf : IsWeakEquivalence (f.app (op (zeroIndex n)))) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (f.app K) := by
  have h := hf.comp (hY K.unop)
  rw [← f.naturality (toZero K.unop).op] at h
  exact IsWeakEquivalence.of_comp_left (hX K.unop) h

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Evaluation at an object after restriction along a map of `Γ`-objects is evaluation at the
image of the object. -/
theorem precomp_app_evalObj (f : A ⟶ A') (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.precomp f C).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalObj C p =
      symmMonoidalFun.evalObj C (NUpleSimplicialSpace.objMap (f.app (1 : ℕ)) p) := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt _ _ _

end CobordismLurie.Framed
