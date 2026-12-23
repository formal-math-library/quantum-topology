import Canon.DerivedGeometry.DG.EdgeMap
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundEdge

/-!
# The edge of a map of tuples of semifree modules

The edge that the constant forms give to a map `F` of tuples of semifree modules over one algebra is
computed at level zero on the elements `x ⊗ 1`: they go to `F x ⊗ 1`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {X Y : SemifreeOperators R.1}

/-- The edge of a map `F` of tuples of semifree modules sends `x ⊗ 1` to `F x ⊗ 1`. -/
theorem moduleEdgeMap_constantForms (F : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((moduleEdgeMap ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)).1).maps j).toFun
        (baseChangeElements X.obj ((constIncl R.1).app (op ⦋0⦌)).hom x) =
      (Y.obj j).toBaseChange ((constIncl R.1).app (op ⦋0⦌)).hom ((F.1.maps j).toFun x) :=
  (congrArg (fun g : (constantFormsFunctor R).obj X ⟶ (constantFormsFunctor R).obj Y =>
      ((g.1.app (op ⦋0⦌)).maps j).toFun
        (baseChangeElements X.obj ((constIncl R.1).app (op ⦋0⦌)).hom x))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ F ⋙ constantFormsFunctor R) ⟨0⟩ ⟨1⟩
      (Fin.zero_le (1 : Fin 2)))).trans
    (levelExtension_baseChangeElements F (op ⦋0⦌) j x)

end DerivedGeometry
