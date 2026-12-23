import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraLocalization
import Canon.Bridge.Proofs.InfinityCat.CopowerLocalization
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramCofibrant
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Invertible
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# Cofibrant simplicial algebras as a model of animated algebras

The algebra of the elements of the tuples of a simplicial algebra is a functorial cofibrant
replacement, so cofibrant algebras localise to animated algebras at the weak equivalences, as
they do to their coherent nerve, having copowers by simplices.  So the coherent nerve of cofibrant
simplicial algebras is equivalent to animated algebras under the cofibrant algebras.

See more: Lurie, *Higher topos theory*, 5.5.9.3; *Higher algebra*, 1.3.4.7.

## Main results

* `DerivedGeometry.SimplicialAlgebra.exists_cofibrant_equivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable (k : Type u) [CommRing k]

/-- The functorial cofibrant replacement. -/
def replacement : SimplicialObject (CommAlgCat.{u} k) ⥤ Cofibrant k :=
  ObjectProperty.lift _ (simplicialPoints k ⋙ elementsAlgebra k)
    fun B => isCofibrant_diagramAlgebra (elementsDiagram ((simplicialPoints k).obj B))

/-- Cofibrant simplicial algebras localise to animated algebras at their weak equivalences. -/
theorem isLocalizationAt_cofibrant_ofSimplicialAlgebraFunctor :
    SSet.IsLocalizationAt
      (nerveEdges ((ProductDiagram.simplicialWeakEquivalences k).inverseImage (isCofibrant k).ι))
      (nerveMap (isCofibrant k).ι ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have h := isLocalizationAt_ofSimplicialAlgebraFunctor k
  let η : replacement k ⋙ (isCofibrant k).ι ⟶ 𝟭 _ := elementsCounit k
  let α : (isCofibrant k).ι ⋙ replacement k ⟶ 𝟭 (Cofibrant k) :=
    { app := fun X => ObjectProperty.homMk ((elementsCounit k).app X.obj)
      naturality := fun X Y f => InducedCategory.hom_ext ((elementsCounit k).naturality f.hom) }
  refine isLocalizationAt_nerveMap_comp_of_natEquiv h (isCofibrant k).ι (replacement k)
    (fun _ _ _ hf => hf) (fun X Y f hf => ?_) (fun L _ i hi => ?_) ?_
  · exact ProductDiagram.simplicialWeakEquivalences_map
      ((ProductDiagram.ofSimplicialAlgebra k).map f) hf
  · have e := natEquiv_nerveMap_comp_of_app (loc := i) hi α fun X =>
      ProductDiagram.simplicialWeakEquivalences_counit X.obj
    exact CobordismGeneral.Localisation.natEquiv_symm e
  · have e := natEquiv_nerveMap_comp_of_app h.1 η ProductDiagram.simplicialWeakEquivalences_counit
    exact CobordismGeneral.Localisation.natEquiv_symm e

/-- The coherent nerve of cofibrant simplicial algebras is equivalent to animated algebras,
compatibly with the maps from the cofibrant algebras. -/
theorem exists_cofibrant_equivalence :
    ∃ Φ : SimplicialNerve (Cofibrant k) ⟶ animatedAlgebras k,
      InfinityCat.IsEquivalence Φ ∧ InfinityCat.AreNaturallyEquivalent
        (CoherentNerve.ofNerve (Cofibrant k) ≫ Φ)
        (nerveMap (isCofibrant k).ι ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have : ∀ X Y : Cofibrant k, SSet.KanComplex (sHom X Y) := kanComplex_sHom_cofibrant k
  have h := CoherentNerve.isLocalizationAt_ofNerve_of_copowers (copowers k)
    ((ProductDiagram.simplicialWeakEquivalences k).inverseImage (isCofibrant k).ι)
    (fun Y m t => simplicialWeakEquivalences_proj k Y m t)
    (fun X Y f hf => CobordismGeneral.Localisation.isInvertibleEdge_mk'
      (isInvertibleEdge_of_weakEquivalence f hf))
  obtain ⟨T, hT, e⟩ := exists_isEquivalence_of_isLocalizationAt h
    (isLocalizationAt_cofibrant_ofSimplicialAlgebraFunctor k)
  exact ⟨T, hT, CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv e⟩

end DerivedGeometry.SimplicialAlgebra

end
