import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Strict product-preserving diagrams of spaces on polynomial algebras

A strict diagram of Kan complexes gives a functor to spaces, functorially in the diagram.  The
diagrams on polynomial algebras that preserve finite products up to homotopy thus map to animated
algebras, and the map from simplicial algebras to animated algebras factors strictly through
them by the tuples.

## Main definitions

* `DerivedGeometry.diagramsToSpaces C`: the evaluation of strict diagrams, in spaces.
* `DerivedGeometry.ProductDiagram k`, with `DerivedGeometry.ProductDiagram.toAnimated k` and its
  pointwise homotopy equivalences `DerivedGeometry.ProductDiagram.weakEquivalences k`.
* `DerivedGeometry.ProductDiagram.ofSimplicialAlgebra k`: the diagram of tuples, and
  `DerivedGeometry.ProductDiagram.simplicialWeakEquivalences k`.

## Main results

* `DerivedGeometry.nerveMap_ofSimplicialAlgebra_comp_toAnimated`: the factorisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

section Diagrams

variable (C : Type) [Category.{u} C]

/-- The map to spaces that evaluates strict diagrams of Kan complexes on the opposite of `C`. -/
noncomputable def diagramsToSpaces :
    opIndex C ⊗ (nerve (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) ⟶
      SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) d.unop.len ×
      ComposableArrows (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) d.unop.len) =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙
      AsSmall.down.prod (𝟭 _) ⋙ Functor.uncurry.obj (𝟭 (Cᵒᵖ ⥤ InfinityCat.Kan.{u})).flip)
  naturality d d' g := by
    ext p
    exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙
        AsSmall.down.prod (𝟭 _) ⋙ Functor.uncurry.obj (𝟭 (Cᵒᵖ ⥤ InfinityCat.Kan.{u})).flip)

/-- At a fixed diagram the evaluation is the functor to spaces of that diagram. -/
theorem diagramsToSpaces_const (G : Cᵒᵖ ⥤ InfinityCat.Kan.{u}) :
    lift (𝟙 (opIndex C)) (SSet.const (X := opIndex C) (ComposableArrows.mk₀ G :
        (nerve (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) : SSet.{u + 1}) _⦋0⦌)) ≫ diagramsToSpaces C =
      spacesOfFunctor G := by
  ext d x
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_
  simp [Functor.prod', Functor.uncurry]
  rfl

end Diagrams

variable (k : Type u) [CommRing k]

/-- The strict diagrams of Kan complexes on polynomial algebras that preserve finite products up
to homotopy. -/
abbrev ProductDiagram : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} =>
    IsProductPreservingAlgebra k (spacesOfFunctor G)

namespace ProductDiagram

/-- The maps of product-preserving diagrams that are homotopy equivalences at every object. -/
def weakEquivalences : MorphismProperty (ProductDiagram k) := fun _ _ φ =>
  ∀ a, InfinityCat.IsHomotopyEquivalence (φ.hom.app a).hom

/-- Product-preserving diagrams as animated algebras. -/
noncomputable def toAnimated :
    (nerve (ProductDiagram k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  Subfunctor.lift
    (nerveMap (ObjectProperty.ι _) ≫ curry (diagramsToSpaces (PolynomialAlgebraCat k))) (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize (nerve (ProductDiagram k)).map v.op x = a
    obtain ⟨G, rfl⟩ : ∃ G, a = ComposableArrows.mk₀ G := ⟨_, ComposableArrows.ext₀ rfl⟩
    have e : (nerveMap (ObjectProperty.ι _)).app (op ⦋0⦌) (ComposableArrows.mk₀ G) =
        ComposableArrows.mk₀ G.obj :=
      ComposableArrows.ext₀ rfl
    change IsProductPreservingAlgebra k (SSet.homOfVertex
      ((curry (diagramsToSpaces (PolynomialAlgebraCat k))).app (op ⦋0⦌)
        ((nerveMap (ObjectProperty.ι _)).app (op ⦋0⦌) (ComposableArrows.mk₀ G))))
    rw [e]
    exact Eq.subst (motive := fun q => IsProductPreservingAlgebra k q)
      ((homOfVertex_curry (diagramsToSpaces _) _).trans (diagramsToSpaces_const _ G.obj)).symm
      G.property)

/-- The product-preserving diagram of tuples in a simplicial algebra. -/
noncomputable def ofSimplicialAlgebra :
    SimplicialObject (CommAlgCat.{u} k) ⥤ ProductDiagram k :=
  ObjectProperty.lift _ (simplicialPoints k) isProductPreserving_simplicialPoints

/-- The maps of simplicial algebras whose maps of tuples are homotopy equivalences. -/
abbrev simplicialWeakEquivalences : MorphismProperty (SimplicialObject (CommAlgCat.{u} k)) :=
  (weakEquivalences k).inverseImage (ofSimplicialAlgebra k)

end ProductDiagram

/-- The animated algebra of a simplicial algebra is that of its diagram of tuples. -/
theorem nerveMap_ofSimplicialAlgebra_comp_toAnimated :
    nerveMap (ProductDiagram.ofSimplicialAlgebra k) ≫ ProductDiagram.toAnimated k =
      animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  change nerveMap (simplicialPoints k) ≫ curry (diagramsToSpaces (PolynomialAlgebraCat k)) =
    curry (simplicialPointsMap k)
  rw [← curry_natural_left]
  refine congrArg curry ?_
  ext d p
  rfl

end DerivedGeometry
