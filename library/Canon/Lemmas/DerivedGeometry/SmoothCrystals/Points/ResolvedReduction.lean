import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.DeRhamLine.FinitePointClasses
import Canon.Lemmas.InfinityCat.ElementsBaseNaturality
import Canon.Lemmas.InfinityCat.NerveComposite

/-!
# Points in reductions and resolved algebras

A classical point of the de Rham prestack of a scheme `X` is an algebra `A` of finite type with a
point of `X` in its reduction.  The reduction of the components of the resolution of `A` is that
reduction, functorially.

## Main definitions

* `DerivedGeometry.ReductionPoint X`, with `forget` and `map`: the classical points;
* `DerivedGeometry.resolvedReduction k`, with `resolvedReductionIso`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The reduced components of the resolutions of algebras. -/
def resolvedReduction : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  resolvedSemifree k ⋙ RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k

variable (k) in
/-- The reduced components of the resolution of an algebra are the reduction of the algebra. -/
def resolvedReductionIso : resolvedReduction k ≅ CommAlgCat.nilradicalReduction k :=
  Functor.isoWhiskerRight (resolvedPiZeroIso k) (CommAlgCat.nilradicalReduction k) ≪≫
    Functor.leftUnitor _

variable (k) in
/-- On nerves the reduced components of the resolutions are those of the animated algebras. -/
theorem resolvedPoints_reducedPiZero :
    resolvedPoints k ≫ ClosedSupport.dgReducedPiZero k = nerveMap (resolvedReduction k) := by
  rw [resolvedReduction, nerveMap_comp, nerveMap_comp, ← RanContractible.ofNerve_piZero,
    resolvedPoints, ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ CoherentNerve.ofNerve _ ≫ ·) (Category.assoc _ _ _).symm)

/-- The classical points of the de Rham prestack of a scheme: algebras of finite type with a
point of the scheme in their reductions. -/
abbrev ReductionPoint (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  (((finiteTypeAlgebras k).ι ⋙ CommAlgCat.nilradicalReduction k) ⋙
    (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements

namespace ReductionPoint

variable {X X' : Over (Spec (CommRingCat.of k))}

/-- The algebra of a classical point. -/
abbrev forget (X : Over (Spec (CommRingCat.of k))) : ReductionPoint X ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _ ⋙ (finiteTypeAlgebras k).ι

/-- The classical points along a map of schemes. -/
abbrev map (f : X ⟶ X') : ReductionPoint X ⥤ ReductionPoint X' :=
  CategoryOfElements.map (Functor.whiskerLeft ((finiteTypeAlgebras k).ι ⋙
    CommAlgCat.nilradicalReduction k) ((Scheme.schemePoints (CommRingCat.of k)).map f))

variable (X) in
/-- Classical points, read in the reduced components of the resolutions. -/
def toResolved : ReductionPoint X ⥤ (((finiteTypeAlgebras k).ι ⋙ resolvedReduction k) ⋙
    (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  CategoryOfElements.map (Functor.whiskerRight
    (Functor.whiskerLeft (finiteTypeAlgebras k).ι (resolvedReductionIso k).inv)
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))

variable (X) in
/-- The point of the scheme of a classical point. -/
def toSchemePoint :
    ReductionPoint X ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  toResolved X ⋙ elementsBaseMap ((finiteTypeAlgebras k).ι ⋙ resolvedReduction k)
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The point of the scheme is natural. -/
theorem map_toSchemePoint (f : X ⟶ X') :
    map f ⋙ toSchemePoint X' =
      toSchemePoint X ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f) :=
  map_elementsBaseMap (Functor.whiskerLeft (finiteTypeAlgebras k).ι (resolvedReductionIso k).inv)
    ((Scheme.schemePoints (CommRingCat.of k)).map f)

end ReductionPoint

end DerivedGeometry

end
