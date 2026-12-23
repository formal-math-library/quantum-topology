import Canon.Lemmas.DerivedGeometry.AnimatedDG.PrismCocone

/-!
# Maps out of an algebra with a family of points

A family of points in an algebra `R` sends each simplex of maps from `R` to `S` to a simplex of
strict families in `S`. For semifree algebras the cocone of that simplex is the strict cocone of
the family composed with the simplex of maps.

## Main definitions and results

* `DerivedGeometry.mapsToPoints c S`: the map to the strict families.
* `DerivedGeometry.prismCocone_mapsToPoints`: its cocones.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}

/-- The image of a family of points under the simplices of maps out of its algebra. -/
def mapsToPoints {R : CommDGAlgCat.{u} k} (c : PointsFamily p (cycleAlgebra R))
    (S : CommDGAlgCat.{u} k) : (mapsUnderForms R S : SSet.{u}) ⟶ strictPoints p S where
  app d := ↾fun f => c.postcomp (cycleAlgebraMap (mapsUnderFormsEquiv R S d f))
  naturality d d' θ := by
    ext f
    change c.postcomp (cycleAlgebraMap (mapsUnderFormsEquiv R S d'
        ((mapsUnderForms R S : SSet.{u}).map θ f))) =
      (c.postcomp (cycleAlgebraMap (mapsUnderFormsEquiv R S d f))).postcomp
        (cycleAlgebraMap ((tensorForms S).map θ))
    rw [mapsUnderFormsEquiv_map, cycleAlgebraMap_comp, PointsFamily.postcomp_comp]

variable {X Y Z : SemifreeObj k}

/-- The map underlying a composite of simplices of maps. -/
theorem mapsUnderFormsEquiv_sComp {d : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj d)
    (g : (sHom Y Z).obj d) :
    mapsUnderFormsEquiv X.1 Z.1 d (CoherentNerve.sComp f g) =
      mapsUnderFormsEquiv X.1 Y.1 d f ≫ g.1.app d (𝟙 d) :=
  ((Category.assoc _ _ _).symm.trans rfl :
    constants X.1 d ≫ f.1.app d (𝟙 d) ≫ g.1.app d (𝟙 d) = _)

/-- A point followed by a simplex of maps is the image of the point. -/
theorem simplexOfPoint_sComp {a : PolynomialAlgebraCat k} {d : SimplexCategoryᵒᵖ}
    (x : a.Ring →ₐ[k] (cycleAlgebra Y.1).obj d) (g : (sHom Y Z).obj d) :
    CoherentNerve.sComp (simplexOfPoint x) g =
      simplexOfPoint ((CommDGAlgCat.degreeZeroCycles.map (g.1.app d (𝟙 d))).hom.comp x) := by
  apply (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 Z.1 d).injective
  refine (mapsUnderFormsEquiv_sComp (X := polynomialDGAlgebra k a.arity) (Y := Y)
    (simplexOfPoint x) g).trans ?_
  refine (congrArg (fun h => h ≫ g.1.app d (𝟙 d))
    ((mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 Y.1 d).apply_symm_apply _)).trans
      (Eq.trans ?_ ((mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 Z.1 d).apply_symm_apply
        _).symm)
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext rfl)

/-- The cocone of the image of a family under a simplex of maps is the strict cocone of the family
composed with the simplex. -/
theorem prismCocone_mapsToPoints {R S : SemifreeObj k} (c : PointsFamily p (cycleAlgebra R.1))
    {m : SimplexCategory} (f : (sHom R S).obj (op m)) :
    prismCocone (S := S) ((mapsToPoints c S.1).app (op m) f) =
      CoherentNerve.StrictCocone.prismCylinder ((pointsStrictCocone c).postcompPrism f) := by
  refine congrArg CoherentNerve.StrictCocone.prismCylinder
    (CoherentNerve.StrictCocone.ext_app fun e σ j d s => ?_)
  refine Eq.trans ?_ (CoherentNerve.sComp_assoc _ _ _).symm
  refine congrArg (CoherentNerve.sComp _) ?_
  refine Eq.trans (congrArg simplexOfPoint ?_) (simplexOfPoint_sComp _ _).symm
  have key : ∀ (β : op m ⟶ d),
      ((sHom R S).map β f).1.app d (𝟙 d) =
        (tensorFormsHom (mapsUnderFormsEquiv R.1 S.1 (op m) f)).app d ≫ collapseForms S.1 β := by
    intro β
    rw [tensorFormsHom_collapseForms, show simplexOfMap (mapsUnderFormsEquiv R.1 S.1 (op m) f) =
      f.1 from simplexOfMap_underlyingMap f.2]
    exact congrArg (f.1.app d) (Category.comp_id β)
  refine Eq.trans ?_ (congrArg (fun h => (CommDGAlgCat.degreeZeroCycles.map h).hom.comp _)
    (key _)).symm
  exact (AlgHom.comp_assoc _ _ _).symm.trans (congrArg (fun h => AlgHom.comp h _)
    (congrArg CommAlgCat.Hom.hom (CommDGAlgCat.degreeZeroCycles.map_comp _ _)).symm)

end DerivedGeometry
