import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.InfinityCat.RelativeNerveArrows

/-!
# Strict diagrams of modules as sections of the family of modules

A diagram of semifree algebras with dg modules gives, through the semifree resolution, a map from
the nerve of its index to the family of modules over the algebras and over the set with one
point.  A map of the index goes to a coCartesian edge when the resolved map of modules extends to
a quasi-isomorphism from the base change.

## Main definitions and results

* `DerivedGeometry.DGModulePair.sectionMap D`, with `sectionMap_proj`;
* `DerivedGeometry.DGModulePair.isCoCartesianEdge_sectionMap`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace DerivedGeometry.DGModulePair

variable {k : Type u} [Field k] {J : Type (u + 1)} [SmallCategory J] (D : J ⥤ DGModulePair k)

/-- A diagram of algebras and modules, as a map to the family of modules. -/
def sectionMap : nerve J ⟶ moduleFamily k :=
  CoherentNerve.nerveToCoherent (D ⋙ model k)

/-- It lies over the algebras of the diagram. -/
theorem sectionMap_algebra :
    sectionMap D ≫ moduleFamilyToAlgebra k =
      CoherentNerve.nerveToCoherent ((D ⋙ toAlgebra k) ⋙ algebraConstantForms k) := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact tupleExtension_algHom _ n

/-- It lies over the set with one point. -/
theorem sectionMap_toNFin :
    sectionMap D ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
  exact tupleExtension_indexHom _ (op ⦋0⦌)

/-- Its image in semifree algebras and pointed finite sets. -/
theorem sectionMap_proj :
    sectionMap D ≫ moduleFamilyProj k =
      lift (CoherentNerve.nerveToCoherent ((D ⋙ toAlgebra k) ⋙ algebraConstantForms k))
        (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [moduleFamilyProj, comp_lift, sectionMap_algebra, sectionMap_toNFin]
  rfl

/-- Its edges are the edges of the resolved maps. -/
theorem sectionMap_app_one (e : ComposableArrows J 1) :
    (sectionMap D).app (op ⦋1⦌) e =
      SemifreeTuples.edge ((resolution k ⋙ SemifreePair.toTuples k).map (D.map e.hom)) :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ (F := e ⋙ D ⋙ model k) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **A map goes to a coCartesian edge when the resolved map of modules extends to a
quasi-isomorphism from the base change.** -/
theorem isCoCartesianEdge_sectionMap [CharZero k] (e : ComposableArrows J 1)
    (h : DGModule.quasiIsomorphisms _
      (DGModule.baseChangeLift _ ((resolution k).map (D.map e.hom)).map)) :
    IsCoCartesianEdge (moduleFamilyProj k) ((sectionMap D).app _ e) := by
  rw [sectionMap_app_one]
  exact SemifreeTuples.isCoCartesianEdge_edge
    (R := ((resolution k).obj (D.obj (e.obj' 0))).alg)
    (S := ((resolution k).obj (D.obj (e.obj' 1))).alg)
    (fun _ => ((resolution k).obj (D.obj (e.obj' 0))).module)
    (fun _ => ((resolution k).obj (D.obj (e.obj' 1))).module)
    _ rfl (fun _ => DGModule.baseChangeLift _ ((resolution k).map (D.map e.hom)).map) (fun _ => h)
    fun a x => (congrArg (fun φ => φ.toLinearMap (x a).val)
      (DGModule.toBaseChangeHom_baseChangeLift _ ((resolution k).map (D.map e.hom)).map)).symm

end DerivedGeometry.DGModulePair
