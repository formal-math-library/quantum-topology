import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Constant simplicial algebras give discrete animated algebras

The tuples in a constant simplicial algebra are the algebra maps out of polynomial algebras,
naturally in both, so on constant simplicial algebras the two maps to animated algebras agree up
to natural equivalence.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_ofAlgebraFunctor_const`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The diagrams of algebra maps out of polynomial algebras. -/
def algebraDiagrams : CommAlgCat.{u} k ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y where
  obj A := pointsFunctor (k := k) A
  map g := Functor.whiskerRight
    ({ app := fun _ => ↾fun φ => g.hom.comp φ } :
      PolynomialAlgebraCat.points (k := k) _ ⟶ PolynomialAlgebraCat.points (k := k) _)
    discreteKanComplex

/-- The product-preserving diagram of algebra maps into an algebra. -/
def ProductDiagram.ofAlgebra : CommAlgCat.{u} k ⥤ ProductDiagram k :=
  ObjectProperty.lift _ (algebraDiagrams k) fun _ =>
    ⟨takesToPoint_pointsFunctor _, takesToProduct_pointsFunctor _⟩

/-- The animated algebra of an algebra is that of its diagram of algebra maps. -/
theorem nerveMap_ofAlgebra_comp_toAnimated :
    nerveMap (ProductDiagram.ofAlgebra k) ≫ ProductDiagram.toAnimated k =
      animatedAlgebras.ofAlgebraFunctor k := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  change nerveMap (algebraDiagrams k) ≫
      MonoidalClosed.curry (diagramsToSpaces (PolynomialAlgebraCat k)) =
    MonoidalClosed.curry (algebraPointsMap k)
  rw [← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  ext d p
  refine congrArg CoherentNerve.ofOrderFunctor (CategoryTheory.Functor.ext (fun _ => rfl)
    fun a b h => ?_)
  simp [algebraPoints, algebraDiagrams, Functor.uncurry, Functor.prod']
  rfl

/-- The tuples in a constant simplicial algebra are the algebra maps out of polynomials. -/
def constPointsIso : algebraDiagrams k ≅ Functor.const SimplexCategoryᵒᵖ ⋙ simplicialPoints k :=
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun R => ObjectProperty.isoMk _
    (NatIso.ofComponents (fun _ => Equiv.toIso
      { toFun := fun (g : R.unop.Ring →ₐ[k] A) i => g (MvPolynomial.X i)
        invFun := MvPolynomial.aeval
        left_inv := fun g => MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
        right_inv := fun v => funext fun i => MvPolynomial.aeval_X v i })
      fun _ => rfl))
    fun {R S} f => InducedCategory.hom_ext (NatTrans.ext (funext fun _ => by
      ext (g : R.unop.Ring →ₐ[k] A)
      funext i
      exact AlgHom.congr_fun (MvPolynomial.aeval_unique g) _)))
    fun {A B} g => NatTrans.ext (funext fun R => InducedCategory.hom_ext (NatTrans.ext
      (funext fun _ => rfl)))

/-- **On constant simplicial algebras the animated algebra of tuples is the discrete one**, up to
natural equivalence. -/
theorem areNaturallyEquivalent_ofAlgebraFunctor_const :
    InfinityCat.AreNaturallyEquivalent (animatedAlgebras.ofAlgebraFunctor k)
      (nerveMap (Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have h {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} E] (F : C ⥤ D)
      (G : D ⥤ E) : nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := rfl
  rw [← nerveMap_ofAlgebra_comp_toAnimated, ← nerveMap_ofSimplicialAlgebra_comp_toAnimated,
    ← Category.assoc, h]
  exact (CoherentNerve.areNaturallyEquivalent_nerveMap
    (NatIso.ofComponents (fun A => ObjectProperty.isoMk _ ((constPointsIso k).app A))
      fun g => InducedCategory.hom_ext ((constPointsIso k).hom.naturality g) :
    ProductDiagram.ofAlgebra k ≅
      Functor.const SimplexCategoryᵒᵖ ⋙ ProductDiagram.ofSimplicialAlgebra k)).comp_right _

end DerivedGeometry
