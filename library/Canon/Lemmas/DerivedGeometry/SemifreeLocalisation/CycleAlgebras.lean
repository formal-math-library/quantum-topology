import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionModelsDiagrams

/-!
# The animated algebra of a dg algebra from its simplicial algebra

The animated algebra of a semifree algebra `R` is that of the simplicial algebra of degree-zero
cycles of `R ⊗ Ω(Δ^•)`, naturally in `R`.

## Main definitions and results

* `DerivedGeometry.cycleAlgebras k`: the simplicial algebras of cycles, as a functor.
* `DerivedGeometry.areNaturallyEquivalent_cycleAlgebras_toAnimated`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat LanglandsSpectral
  CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The simplicial algebras of degree-zero cycles, as a functor on dg algebras. -/
def cycleAlgebras : CommDGAlgCat.{u} k ⥤ SimplicialObject (CommAlgCat.{u} k) where
  obj := cycleAlgebra
  map := cycleAlgebraMap
  map_id := cycleAlgebraMap_id
  map_comp := cycleAlgebraMap_comp

/-- The comparison of dg algebras with animated algebras, on strict chains. -/
theorem ofNerve_toAnimated :
    CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k =
      nerveMap semifreeDiagrams ≫ ProductDiagram.toAnimated k := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
  refine (cancel_mono (animatedAlgebras.ι k)).1 (ofNerve_toAnimated_ι.trans ?_)
  exact (congrArg (nerveMap semifreeDiagrams ≫ ·) (diagramToAnimated_ι (k := k))).symm

/-- The tuples of cycles of semifree algebras are their points, naturally. -/
def cyclesToDiagrams :
    (inducedFunctor _ ⋙ cycleAlgebras k) ⋙ ProductDiagram.ofSimplicialAlgebra k ⟶
      algebraConstantForms k ⋙ semifreeDiagrams where
  app R := ObjectProperty.homMk (tuplesToPoints R.1)
  naturality _ _ f := ObjectProperty.hom_ext _ (cyclePointsMap_tuplesToPoints f.hom)

/-- **The two constructions of the animated algebra agree.**  The animated algebra of a semifree
algebra is that of its simplicial algebra of cycles, naturally. -/
theorem areNaturallyEquivalent_cycleAlgebras_toAnimated :
    AreNaturallyEquivalent
      (nerveMap (inducedFunctor _ ⋙ cycleAlgebras k) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫
        toAnimated k) := by
  have := animatedAlgebras.quasicategory k
  have h : SSet.NatEquiv
      (nerveMap ((inducedFunctor _ ⋙ cycleAlgebras k) ⋙ ProductDiagram.ofSimplicialAlgebra k) ≫
        ProductDiagram.toAnimated k)
      (nerveMap (algebraConstantForms k ⋙ semifreeDiagrams) ≫ ProductDiagram.toAnimated k) := by
    refine natEquiv_nerveMap_comp_of_app (T := ProductDiagram.weakEquivalences k) (fun e he => ?_)
      (cyclesToDiagrams k) fun R a => ?_
    · obtain ⟨G, G', η, rfl⟩ := ComposableArrows.mk₁_surjective e
      let f := (nerve.edgeMk η).map (ProductDiagram.toAnimated k)
      exact (invertsEdge_iff _ _).1 (isInvertibleEdge_of_edge_eq (f := f) (SSet.Edge.map_edge _ _)
        ((isInvertibleEdge_iff_isIso_class f).2 (isIso_diagramClasses_map η he)))
    · exact @isHomotopyEquivalence_of_isIso _ _ _ (isIso_tuplesToPoints_app R.1 a)
  rw [ofNerve_toAnimated, ← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  exact areNaturallyEquivalent_of_natEquiv h

end DerivedGeometry

end
