import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.CategoryTheory.Bicategory.Basic
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal
import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Duality

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace CategoryTheory.SpecialSegalGammaObject

def gammaOfSimplexOp : SimplexCategoryᵒᵖ ⥤ Γᵒᵖ where
  obj m := m.unop.len
  map φ := InducedCategory.homMk ⟨SimplexCategory.edgePullback φ.unop.toOrderHom, rfl⟩
  map_id m := InducedCategory.hom_ext (Pointed.Hom.ext
    (congrArg (fun g => g.hom.toFun) (FinBasedSet.ofSimplexOp.map_id m)))
  map_comp φ ψ := InducedCategory.hom_ext (Pointed.Hom.ext
    (congrArg (fun g => g.hom.toFun) (FinBasedSet.ofSimplexOp.map_comp φ ψ)))

variable {n : ℕ}

def delooping (C : SpecialSegalGammaObject.{u} n) :
    NFoldSimplicialObject (n + 1) DeltaGenerated.{u} :=
  (NFoldSimplicialObject.insertCoordinateEquivalence n).inverse ⋙
    Functor.uncurry.obj (gammaOfSimplexOp ⋙ C.toGamma)

theorem delooping_obj_objects (C : SpecialSegalGammaObject.{u} n) :
    C.delooping.obj (fun i => if i = 0 then op ⦋1⦌ else op ⦋0⦌) =
      (C.toGamma.obj (1 : ℕ)).obj fun _ => op ⦋0⦌ := by
  change (C.toGamma.obj (gammaOfSimplexOp.obj
      (if (0 : Fin (n + 1)) = 0 then op ⦋1⦌ else op ⦋0⦌))).obj
      (fun j : Fin n => if j.succ = 0 then op ⦋1⦌ else op ⦋0⦌) = _
  rw [if_pos rfl]
  congr 1

def objectEquiv (C : SpecialSegalGammaObject.{u} n) :
    ((C.toGamma.obj (1 : ℕ)).obj fun _ => op ⦋0⦌) ≃
      C.delooping.obj (fun i => if i = 0 then op ⦋1⦌ else op ⦋0⦌) :=
  Equiv.cast (congrArg (fun X : DeltaGenerated.{u} => (X : Type u))
    C.delooping_obj_objects.symm)

end CategoryTheory.SpecialSegalGammaObject
