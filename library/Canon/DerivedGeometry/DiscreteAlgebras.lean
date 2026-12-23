import Canon.DerivedGeometry.AnimatedAlgebra
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Commutative algebras as animated algebras

The discrete animated algebra of a commutative `k`-algebra depends functorially on it: it gives a
map from the nerve of the category of commutative algebras to the infinity-category of animated
algebras, whose value at each algebra is `DerivedGeometry.animatedAlgebras.ofAlgebra`.

## Main definitions

* `DerivedGeometry.algebraPoints`: the algebra maps out of a polynomial algebra, in both
  variables.
* `DerivedGeometry.animatedAlgebras.ofAlgebraFunctor`: the discrete embedding.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

/-- The value at a vertex of the transpose of a map out of a product names the restriction of the
map to that vertex. -/
theorem homOfVertex_curry {K X S : SSet.{u}} (g : K ⊗ X ⟶ S) (a : X _⦋0⦌) :
    SSet.homOfVertex ((curry g).app _ a) = lift (𝟙 K) (SSet.const a) ≫ g := by
  rw [← SSet.homOfVertex_diagramVertex_eq (lift (𝟙 K) (SSet.const a) ≫ g)]
  congr 1
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.diagramVertex, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    ← curry_natural_left]
  congr 1

variable (k : Type u) [CommRing k]

/-- The discrete space of algebra maps from a polynomial algebra to a commutative algebra, as a
functor of both. -/
noncomputable def algebraPoints : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ × CommAlgCat.{u} k ⥤
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  { obj := fun p => (AsSmall.down.obj p.1).unop.Ring →ₐ[k] p.2
    map := fun f => ↾fun φ => f.2.hom.comp (φ.comp (AsSmall.down.map f.1).unop) :
      AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ × CommAlgCat.{u} k ⥤ Type u } ⋙
    discreteKanComplex

/-- The map from pairs of simplices of the index and of the nerve of algebras to spaces given by
the algebra maps. -/
noncomputable def algebraPointsMap :
    opIndex (PolynomialAlgebraCat k) ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
      SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      ComposableArrows (CommAlgCat.{u} k) d.unop.len) =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ algebraPoints k)
  naturality d d' g := by
    ext p
    exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ algebraPoints k)

/-- At a fixed algebra the map of algebra maps is the functor of points of that algebra. -/
theorem algebraPointsMap_const (A : CommAlgCat.{u} k) :
    lift (𝟙 (opIndex (PolynomialAlgebraCat k)))
        (SSet.const (X := opIndex (PolynomialAlgebraCat k))
          (ComposableArrows.mk₀ A : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ≫
      algebraPointsMap k = spacesOfFunctor (pointsFunctor (k := k) A) := by
  ext d x
  rfl

/-- The embedding of commutative `k`-algebras as discrete animated algebras, as a map from the
nerve of their category: an algebra goes to the functor on polynomial algebras of the algebra
maps into it, and a map of algebras to composition with it.

See more: lurie-sag, Remark 25.1.1.3 -/
noncomputable def animatedAlgebras.ofAlgebraFunctor :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  Subfunctor.lift (curry (algebraPointsMap k)) (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize (nerve (CommAlgCat.{u} k)).map v.op x = a
    obtain ⟨A, rfl⟩ : ∃ A, a = ComposableArrows.mk₀ A := ⟨_, ComposableArrows.ext₀ rfl⟩
    change IsProductPreservingAlgebra k (SSet.homOfVertex
      ((curry (algebraPointsMap k)).app (op ⦋0⦌) (ComposableArrows.mk₀ A)))
    refine Eq.subst (motive := fun q => IsProductPreservingAlgebra k q)
      ((homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k A)).symm ?_
    exact ⟨takesToPoint_pointsFunctor _, takesToProduct_pointsFunctor _⟩)

end DerivedGeometry
