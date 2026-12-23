import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Points

/-!
# Simplicial commutative algebras as animated algebras

A simplicial commutative `k`-algebra `B` takes a polynomial algebra in `n` variables to the Kan
complex of `n`-tuples in `B`.  This is a product-preserving functor, natural in `B`, so it gives a
map from the nerve of the category of simplicial commutative algebras to the infinity-category of
animated algebras.

## Main definitions

* `DerivedGeometry.animatedAlgebras.ofSimplicialAlgebraFunctor`: this map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The tuples in a simplicial algebra, as a functor of the polynomial algebra and the simplicial
algebra. -/
noncomputable def simplicialPointsPair :
    AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ × SimplicialObject (CommAlgCat.{u} k) ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  AsSmall.down.prod (𝟭 _) ⋙ Functor.uncurry.obj (simplicialPoints k).flip

/-- The map from pairs of simplices of the index and of the nerve of simplicial algebras to
spaces that is given by the tuples. -/
noncomputable def simplicialPointsMap :
    opIndex (PolynomialAlgebraCat k) ⊗
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶
      SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      ComposableArrows (SimplicialObject (CommAlgCat.{u} k)) d.unop.len) =>
    CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ simplicialPointsPair k)
  naturality d d' g := by
    ext p
    exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ simplicialPointsPair k)

/-- At a fixed simplicial algebra the map of tuples is the functor of points of that algebra. -/
theorem simplicialPointsMap_const (B : SimplicialObject (CommAlgCat.{u} k)) :
    lift (𝟙 (opIndex (PolynomialAlgebraCat k)))
        (SSet.const (X := opIndex (PolynomialAlgebraCat k))
          (ComposableArrows.mk₀ B : (nerve (SimplicialObject (CommAlgCat.{u} k)) :
            SSet.{u + 1}) _⦋0⦌)) ≫
      simplicialPointsMap k = spacesOfFunctor ((simplicialPoints k).obj B) := by
  ext d x
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_
  simp [simplicialPointsPair, Functor.prod', Functor.uncurry]
  rfl

/-- The map from the nerve of simplicial commutative `k`-algebras to animated `k`-algebras: an
algebra `B` goes to the functor that takes the polynomials in `n` variables to the Kan complex of
`n`-tuples in `B`, and a map of algebras acts on tuples.

See more: ben-zvi-francis-nadler-integral-transforms p.14 ; lurie-sag, Remark 25.1.1.3
Convention: the functor from the category itself, no map being inverted; that it is the localisation at the weak equivalences is a theorem. -/
noncomputable def animatedAlgebras.ofSimplicialAlgebraFunctor :
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  Subfunctor.lift (curry (simplicialPointsMap k)) (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize (nerve (SimplicialObject (CommAlgCat.{u} k))).map v.op x = a
    obtain ⟨B, rfl⟩ : ∃ B, a = ComposableArrows.mk₀ B := ⟨_, ComposableArrows.ext₀ rfl⟩
    change IsProductPreservingAlgebra k (SSet.homOfVertex
      ((curry (simplicialPointsMap k)).app (op ⦋0⦌) (ComposableArrows.mk₀ B)))
    refine Eq.subst (motive := fun q => IsProductPreservingAlgebra k q)
      ((homOfVertex_curry (simplicialPointsMap k) _).trans (simplicialPointsMap_const k B)).symm ?_
    exact isProductPreserving_simplicialPoints B)

end DerivedGeometry
