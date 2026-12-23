import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.InfinityCat.CoherentStrictCoconeMaps
import Canon.Lemmas.InfinityCat.FunctorColimit

/-!
# The points of semifree algebras at one polynomial algebra

The value of the restricted Yoneda functor at a polynomial algebra is a simplicial functor on
semifree algebras.

## Main definitions and results

* `DerivedGeometry.enrichedPointsAt a`: the simplicial functor.
* `DerivedGeometry.toPresheaves_evalAt`, `DerivedGeometry.toPresheaves_evalAt_vertexOf`: it gives
  the values at `a`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The points at a polynomial algebra, as a simplicial functor on semifree algebras. -/
def enrichedPointsAt (a : PolynomialAlgebraCat k) :
    EnrichedFunctor SSet.{u} (SemifreeObj k)
      (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) where
  obj X := (cyclePoints X.1).obj (op a)
  map X Y :=
    { app := fun d => ↾fun φ => pointsMap φ.1 (𝟙 (op a))
      naturality := fun d d' g => by
        ext φ
        rfl }
  map_id X := by
    apply (SSet.unitHomEquiv _).injective
    rfl
  map_comp X Y Z := by
    ext d ⟨φ, ψ⟩
    rfl

/-- The values of the pairing on a chain of equal polynomial algebras are the points at it. -/
theorem pairingFunctor_const {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (SemifreeObj k))
    (a : PolynomialAlgebraCat k) :
    pairingFunctor k S ((Functor.const J).obj (op a)) = EnrichedFunctor.comp SSet.{u} S (enrichedPointsAt a) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  rfl

theorem toPresheaves_evalAt (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ)
    (y : (DGAlgebra k).obj d) :
    (toPresheaves k ≫ SSet.evalAt _ (opVertex a)).app d y =
      EnrichedFunctor.comp SSet.{u}
        (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
          (SemifreeObj k) from y) (enrichedPointsAt a) := by
  rw [InfinityCat.comp_evalAt, toPresheaves, MonoidalClosed.uncurry_curry]
  exact pairingFunctor_const _ a

/-- The value at a polynomial algebra of the presheaf of an algebra is its vertex of points. -/
theorem toPresheaves_evalAt_vertexOf (a : PolynomialAlgebraCat k) (S : SemifreeObj k) :
    (SSet.evalAt _ (opVertex a)).app (op ⦋0⦌)
        ((toPresheaves k).app (op ⦋0⦌) (CoherentNerve.vertexOf S)) =
      CoherentNerve.vertexOf ((enrichedPointsAt a).obj S) := by
  refine (toPresheaves_evalAt a (op ⦋0⦌) (CoherentNerve.vertexOf S)).trans
    (CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_)
  refine Eq.trans ?_ (CoherentNerve.vertexOf_sigma _ i j w).symm
  refine Eq.trans (congrArg (fun m : Σ X Y : SemifreeObj k, (sHom X Y).obj d =>
    (⟨(enrichedPointsAt a).obj m.1, (enrichedPointsAt a).obj m.2.1,
      ((enrichedPointsAt a).map m.1 m.2.1).app d m.2.2⟩ : Σ P Q, (sHom P Q).obj d))
    (CoherentNerve.vertexOf_sigma S i j w)) ?_
  exact congrArg (fun z => (⟨_, _, z⟩ : Σ P Q, (sHom P Q).obj d))
    (CoherentNerve.enrichedFunctor_sId (enrichedPointsAt a) S d)

end DerivedGeometry

end
