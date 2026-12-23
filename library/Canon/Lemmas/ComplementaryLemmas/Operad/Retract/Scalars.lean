import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.Square
import Canon.Lemmas.Links3.SimplicialSet.InvertiblePaths

/-!
# Restriction of scalars for objects of the category with a retract

In the product of the associative operad with the nerve of `0` and `X`, the modules over no algebra
are the objects, and restriction of scalars is the identity.

## Main definition and results

* `ComplementaryLemmas.Retract.moduleOf`: the module of an object.
* `ComplementaryLemmas.Retract.scalarArrow`: the identity of a module.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

variable (A : (assocAlgebras assFst : SSet.{0}) _⦋0⦌)

/-- The module of an object. -/
def moduleOf : underlyingCategory (assFst ≫ assProj) ⟶ modulesOverNone A := inv (forgetOf A)

/-- The value of the module of an object. -/
theorem moduleOf_objectOf : moduleOf A ≫ objectOf A = under := by
  rw [moduleOf, IsIso.inv_comp_eq, forgetOf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The identity of the module of an object. -/
def scalarArrow : underlyingCategory (assFst ≫ assProj) ⟶ (ihom Δ[1]).obj (modules : SSet.{0}) :=
  (moduleOf A ≫ pullback.fst _ _) ≫ constArrow _

/-- The source of the identity of a module. -/
theorem scalarArrow_src : scalarArrow A ≫ evalArrow _ 0 = moduleOf A ≫ pullback.fst _ _ := by
  rw [scalarArrow, Category.assoc, Published3.constArrow_comp_evalArrow, Category.comp_id]

/-- The object of the module of an object is that object. -/
theorem moduleOf_comp : moduleOf A ≫ pullback.fst _ _ ≫ modules.ι ≫ pullback.fst _ _ ≫
    evalAt _ (assVertex 1) = underlyingι (assFst ≫ assProj) := by
  rw [← forgetOf_comp, moduleOf, IsIso.inv_hom_id_assoc]

/-- The object of the identity of a module is an identity. -/
theorem scalarArrow_at : scalarArrow A ≫ (ihom Δ[1]).map (modules.ι ≫ pullback.fst _ _ ≫
    evalAt _ (assVertex 1)) = underlyingι (assFst ≫ assProj) ≫ constArrow _ := by
  rw [scalarArrow, Category.assoc, Published3.constArrow_comp_map, ← moduleOf_comp A]
  simp only [Category.assoc]

/-- Both ends of the identity of an algebra are the algebra. -/
theorem evalArrow_constArrow (i : Fin 2) :
    (evalArrow (assocAlgebras assFst : SSet.{0}) i).app _ ((constArrow _).app _ A) = A :=
  congrArg (fun φ => φ.app (op ⦋0⦌) A) (Published3.constArrow_comp_evalArrow _ i)

/-- The identity of an algebra is an augmentation: every algebra is trivial. -/
def augmentation (x : (nerve Obj) _⦋0⦌) : (augmentedAlgebras assFst assProj : SSet.{0}) _⦋0⦌ :=
  ⟨(constArrow _).app _ (algebraOf x), fun f => by
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    exact (congrArg (fun z => IsTrivialAlgebra assFst assProj (relativeFunctorSpace.toHom
      ((assocAlgebras assFst).ι.app _ z))) (evalArrow_constArrow (algebraOf x) 1)).mpr
        (isTrivialAlgebra_algebraOf x)⟩

end ComplementaryLemmas.Retract
