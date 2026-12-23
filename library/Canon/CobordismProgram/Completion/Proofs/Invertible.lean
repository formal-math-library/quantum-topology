import Canon.CobordismProgram.Excision.Proofs.ConstantTarget
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.InvertibleObj

/-!
# Images of objects with duals in Γ-spaces

An object of a symmetric monoidal higher category with duals is sent to an invertible object by
every map into a `Γ`-space, regarded as a constant diagram: a unit of an adjunction becomes a
path.

## Main results

* `CobordismProgram.isInvertibleObj_app_of_hasDuals`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {G : SegalGamma ⥤ SSet.{0}}

/-- The cells of the bar construction of a constant diagram do not depend on the dimension. -/
def cellsDeloopingConstMap (n : ℕ) (G : SegalGamma ⥤ SSet.{0}) :
    (deloopingSpace (constantTarget n G)).cells 1 ⟶
      (deloopingSpace (constantTarget 0 G)).cells 1 where
  app _ :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A map to a constant diagram sends an object with duals to an invertible object. -/
theorem isInvertibleObj_app_of_hasDuals {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (F : D ⟶ constantTarget n G) (hD : HasDuals D)
    (x : (D.obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constantTarget 0 G)
      (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  let K : Fin n → SimplexCategory :=
    fun j => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) j.succ
  obtain ⟨r, hr⟩ := (hD.1 (((D.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌) x)).2
  have key := isInvertibleObj_of_isAdjointPair (constantTarget 0 G)
    ((hr.map (cellsMap 1 ((deloopingSpaceFunctor n).map F))).map (cellsDeloopingConstMap n G))
  refine (congrArg (IsInvertibleObj _) ?_).mp key
  exact congrArg (fun t => t.app (op ⦋0⦌) x) ((F.app (1 : ℕ)).naturality (toZero K).op)

end CobordismProgram
