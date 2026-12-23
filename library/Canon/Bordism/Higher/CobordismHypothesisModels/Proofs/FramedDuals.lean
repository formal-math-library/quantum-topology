import Canon.Bordism.Higher.BordFrGamma
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.CobordismLurie.Completion.Proofs.Universe
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.InftyNCat

/-!
# The point of a category of framed bordisms is fully dualizable

In every universe a category of framed bordisms is a symmetric monoidal complete `n`-fold Segal
space. The map that exhibits it is a field theory with values in it, whose value at the point is
the image of the point; so, if the framed cobordism hypothesis holds for it as a target, this
image is fully dualizable.

## Main results

* `CobordismGeneral.Models.isSymmetricMonoidalComplete_of_isFramedBordismCategory`
* `CobordismGeneral.Models.isFullyDualizable_point_of_isFramedBordismCategory`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Models

variable {n : ℕ} {B : SegalGamma ⥤ InftyNCat.{u} n}
  {k : HigherBord.PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj
    SSet.uliftFunctor.{u, 0} ⟶ B ⋙ ObjectProperty.ι _}

/-- A category of framed bordisms is a symmetric monoidal complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_of_isFramedBordismCategory
    (hk : HigherBord.IsFramedBordismCategory k) :
    IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _) :=
  CobordismLurie.Completion.isSymmetricMonoidalComplete_of_isCompletionOfGamma_liftGamma
    (HigherBord.framedComparison n) (HigherBord.isWeakEquivalence_framedComparison_app n)
    (Bridge.isSymmetricMonoidal_ofGammaSpace (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n))
    (fun _ _ => Canon.kanComplex_pBordFr _) hk

/-- The image of the point in a category of framed bordisms is fully dualizable, when the framed
cobordism hypothesis holds for that category as a target. -/
theorem isFullyDualizable_point_of_isFramedBordismCategory
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hCH : ∃ φ : (symmMonoidalFun (CobordismLurie.liftGamma.{u}
          (HigherBord.PBordFrGamma n n)) (B ⋙ ObjectProperty.ι _)).core ⟶
        (fullyDualizableCore (B ⋙ ObjectProperty.ι _) hB : SSet.{u}),
      φ ≫ (fullyDualizableCore (B ⋙ ObjectProperty.ι _) hB).ι =
          CobordismLurie.liftedEvalPoint n (B ⋙ ObjectProperty.ι _) ∧ IsWeakEquivalence φ) :
    IsFullyDualizable (B ⋙ ObjectProperty.ι _)
      (((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (ULift.up (HigherBord.PBordFrGamma.point n))) := by
  obtain ⟨φ, hφ, -⟩ := hCH
  let Z : (symmMonoidalFun (CobordismLurie.liftGamma.{u} (HigherBord.PBordFrGamma n n))
    (B ⋙ ObjectProperty.ι _)).Obj := symmMonoidalFun.ofNatTrans k
  have h := CobordismLurie.AnyUniverse.isFullyDualizable_ι_app hB (φ.app (op ⦋0⦌) Z)
  have e : (fullyDualizableCore (B ⋙ ObjectProperty.ι _) hB).ι.app (op ⦋0⦌) (φ.app (op ⦋0⦌) Z) =
      ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (ULift.up (HigherBord.PBordFrGamma.point n)) :=
    (congrArg (fun t => t.app (op ⦋0⦌) Z) hφ).trans
      ((congrArg (fun t => t.app (op ⦋0⦌) Z) (symmMonoidalFun.evalObj_eq _ _)).trans
        (coherentNat.evalAt_ofNatTrans _ _ _))
  rwa [e] at h

end CobordismGeneral.Models
