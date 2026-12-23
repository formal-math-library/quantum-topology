import Canon.DerivedGeometry.InvariantAlgebra
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams

/-!
# Invariants along chains of diagrams of Kan complexes

A chain of product-preserving diagrams of Kan complexes gives a simplex of animated algebras, along
which the values of an invariant act through the maps of the diagrams.

## Main results

* `DerivedGeometry.valuesFunctor_diagrams_map`: the action on morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

/-- Along a chain of diagrams the values of an invariant act through the maps of the diagrams. -/
theorem valuesFunctor_diagrams_map {P : Kan.{u} ⥤ Type u} (hP : CoherentNerve.IsConstantOnEdges P)
    (s : ComposableArrows (ProductDiagram k) m.unop.len)
    {x y : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ} (f : x ⟶ y) :
    (valuesFunctor hP (simplexValues ((ProductDiagram.toAnimated k).app m s))).map f =
      P.map ((s.obj x.1).obj.map f.2 ≫ (s.map f.1).hom.app y.2 :
        (s.obj x.1).obj.obj x.2 ⟶ (s.obj y.1).obj.obj y.2) := by
  obtain ⟨l, hl, hl'⟩ := exists_kanHom (simplexValues ((ProductDiagram.toAnimated k).app m s)) f
  refine (hl P hP).trans (congrArg P.map (ObjectProperty.hom_ext _ (eq_of_heq (hl'.trans ?_))))
  let e : ComposableArrows
      (AsSmall.{u + 1} (Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ)) 1 :=
    (nerve.edgeMk ((AsSmall.up
      (C := Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ)).map f)).edge
  show SSet.infinityCategoryOfSpaces.edgeMap
    ((simplexValues ((ProductDiagram.toAnimated k).app m s)).app (op ⦋1⦌) e) ≍ _
  rw [SSet.infinityCategoryOfSpaces.edgeMap]
  refine heq_of_eq (congrArg InducedCategory.Hom.hom ?_)
  let c : ComposableArrows (Fin (m.unop.len + 1)) 1 :=
    e ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _
  let g : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1 :=
    e ⋙ AsSmall.down ⋙ CategoryTheory.Prod.snd _ _ ⋙ AsSmall.up
  let F := CoherentNerve.down.{u} 1 ⋙
    Functor.prod' g (c ⋙ s ⋙ ObjectProperty.ι _) ⋙ AsSmall.down.prod (𝟭 _) ⋙
      Functor.uncurry.obj (𝟭 ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})).flip
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath F
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [CoherentNerve.underlying_map] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun p => (homEquiv' _ _).symm p) ?_
    refine congrArg (((CoherentNerve.ofOrderFunctor F).map _ _).app (op ⦋0⦌)) ?_
    exact ComposableArrows.ext₀ (CoherentNerve.path_eq_edgePath SSet.edgePath)
  · with_unfolding_all rfl

end DerivedGeometry
end
