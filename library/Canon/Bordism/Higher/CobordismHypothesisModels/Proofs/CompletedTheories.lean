import Canon.Bordism.Higher.BordFrGamma
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismLurie.Framed.Proofs.Levelwise
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.InftyNCat

/-!
# The framed theorem for the category of framed bordisms

The framed cobordism hypothesis speaks of coherent maps out of the framed bordisms before
completion. This file moves it to every category of framed bordisms: evaluation at the image of
the point takes its values in the fully dualizable objects and is a weak homotopy equivalence
onto them.

## Main results

* `CobordismGeneral.Models.exists_weakEquivalence_fullyDualizableCore_of_framed`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- If the framed cobordism hypothesis holds for a target `D`, then, for every category `B` of
framed bordisms, evaluation at the image of the point is a weak equivalence from the symmetric
monoidal functors from `B` to `D` onto the fully dualizable objects of `D`. -/
theorem exists_weakEquivalence_fullyDualizableCore_of_framed
    (B : SegalGamma ⥤ InftyNCat.{u} n)
    (k : HigherBord.PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj
      SSet.uliftFunctor.{u, 0} ⟶ B ⋙ ObjectProperty.ι _)
    (hk : HigherBord.IsFramedBordismCategory k)
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hD : IsSymmetricMonoidalComplete D)
    (hCH : ∃ φ : (symmMonoidalFun (CobordismLurie.liftGamma.{u}
          (HigherBord.PBordFrGamma n n)) D).core ⟶ (fullyDualizableCore D hD : SSet.{u}),
      φ ≫ (fullyDualizableCore D hD).ι = CobordismLurie.liftedEvalPoint n D ∧
        IsWeakEquivalence φ) :
    let b : (B.obj (1 : ℕ)).obj.Obj := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
      (ULift.up (HigherBord.PBordFrGamma.point n))
    ∃ ψ : (symmMonoidalFun (B ⋙ ObjectProperty.ι _) D).core ⟶
        (fullyDualizableCore D hD : SSet.{u}),
      ψ ≫ (fullyDualizableCore D hD).ι =
          symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _) D b ∧
        IsWeakEquivalence ψ := by
  intro b
  obtain ⟨φ, hφ, hW⟩ := hCH
  obtain ⟨P, j, i, hji, hj, hi⟩ := hk
  exact ⟨(symmMonoidalFun.precomp k D).app (op (zeroIndex n)) ≫ φ,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans
      (CobordismLurie.Framed.precomp_app_evalObj k D _)),
    (CobordismLurie.Completion.isWeakEquivalence_symmMonoidalFun_precomp_app j i hji hj hi hD
      (op (zeroIndex n))).comp hW⟩

end CobordismGeneral.Models
