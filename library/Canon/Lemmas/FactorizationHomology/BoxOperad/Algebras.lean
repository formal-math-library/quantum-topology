/-
Algebras over families of boxes that invert renumberings.
-/
import Canon.FactorizationHomology.LocallyConstant
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FactorizationHomology.BoxOperad.Readings

/-!
# The infinity-category between opens and little cubes

The nerve of families of boxes lies over pointed finite sets, compatibly with its readings in the
operad of opens of `ℝⁿ` and in the little cubes.  Its algebras that send the renumbering morphisms
to invertible edges are compared with locally constant factorization algebras on one side and with
`E_n`-algebras on the other.

## Main definitions

* `FactorizationHomology.boxTuplesProj`, with `boxTupleToCubes_comp_liftProj`.
* `FactorizationHomology.boxTupleAlgebras n C`: the algebras that invert the renumberings.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace Opposite
open InfinityCat

noncomputable section

namespace FactorizationHomology

/-- The edge of a morphism of families of boxes. -/
def boxTuplesEdge {n : ℕ} {U V : BoxTuple n} (f : U ⟶ V) : (boxTuples.{u} n) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

/-- The structure map of families of boxes to pointed finite sets. -/
def boxTuplesProj (n : ℕ) : boxTuples.{u} n ⟶ NFin.{u} :=
  boxTupleToOpens n ≫ OpenFam.proj _

/-- Reading boxes in little cubes respects the maps to pointed finite sets. -/
theorem boxTupleToCubes_comp_liftProj (n : ℕ) :
    boxTupleToCubes.{u} n ≫ LittleCubesOperad.liftProj n = boxTuplesProj n := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have hx := CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n)
    m.unop.len (x.down ⋙ BoxTuple.toCubeFam n)
  refine (congrArg (· ⋙ LittleCubesOperad.liftFinPtd.{u}) hx).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
  exact BoxTuple.index_toCubeFam_map (x.down.map g)

/-- The algebras over families of boxes that send the renumbering morphisms to invertible edges:
the infinity-category between locally constant factorization algebras and `E_n`-algebras. -/
def boxTupleAlgebras (n : ℕ) (C : SymmetricMonoidalInfinityCategory.{u}) :
    ((ihom (boxTuples.{u} n)).obj C.total).Subcomplex :=
  operadAlgebras (boxTuplesProj n) C.proj ⊓
    fullSubcomplex ((ihom (boxTuples.{u} n)).obj C.total)
      {x | ∀ ⦃U V : BoxTuple n⦄ (f : U ⟶ V), BoxTuple.reindexing f →
        IsInvertibleEdge (Edge.mk' (((homVertexEquiv _ C.total).symm x).app _ (boxTuplesEdge f)))}

end FactorizationHomology

end
