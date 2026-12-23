/-
The classes up to homotopy of the chain maps of movies, and their action on homology.
-/
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.Homology
import Canon.ClarkMorrisonWalker.StepMap
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Classes of chain maps of movies

The chain map of a movie matters up to homotopy.  Its class is a morphism of the homotopy category
of complexes over the disoriented cobordism category; on homology it acts through one of its
chain maps, whichever is taken.

## Main definitions

* `ClarkMorrisonWalker.khHomologyFunctor`: disoriented Khovanov homology of classes.
* `ClarkMorrisonWalker.IsHomogeneousClass`: classes with a homogeneous chain map.
* `ClarkMorrisonWalker.IsMovieValue`: the class of the chain maps of a movie.
-/

open CategoryTheory BarNatan

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

variable (R ω) in
/-- The homology functor in homological degree `r` on the homotopy category of complexes over
the disoriented cobordism category: the tautological functor of the empty smoothing, extended to
formal direct sums, is applied to a complex, and the class of a chain map goes to the map that it
induces on the `r`-th homology.

See more: bar-natan-tangles-cobordisms p.27 ; bar-natan-tangles-cobordisms p.39 ; clark-morrison-walker-functoriality p.15
Convention: the values are modules, the source's case of a target without grading; for complexes with shifts their parts of one quantum degree are `homologyPart`, which only homogeneous classes respect. -/
noncomputable def khHomologyFunctor (r : ℤ) :
    HomotopyCategory (Mat_ (DisCob R ω)) (ComplexShape.up ℤ) ⥤ ModuleCat.{1} R :=
  CategoryTheory.Quotient.lift _ (khFunctor R ω r) fun _ _ _ _ ⟨h⟩ =>
    khFunctor_map_eq_of_homotopy h r

variable (R ω) in
/-- The quantum shifts of the summands of the disoriented complex of a diagram: a state stands
shifted by `stateShift`. -/
noncomputable def recordShifts (X : OrientedTangleDiagram []) (r : ℤ)
    (p : ((recordComplex R ω X).X r).ι) : ℤ :=
  (X.toCode.1.disorientedComplex X.toCode.2 R ω).2 r p

/-- A class of chain maps up to homotopy is **homogeneous of degree `n`**, the summands of the two
complexes being shifted by `s` and `s'`, if it is the class of a homogeneous chain map of that
degree.

See more: clark-morrison-walker-functoriality p.15
Convention: a class may also hold chain maps that are not homogeneous, so one homogeneous representative is asked. -/
def IsHomogeneousClass {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (Φ : (HomotopyCategory.quotient _ _).obj C ⟶ (HomotopyCategory.quotient _ _).obj C')
    (s : ∀ r, (C.X r).ι → ℤ) (s' : ∀ r, (C'.X r).ι → ℤ) (n : ℤ) : Prop :=
  ∃ φ : C ⟶ C', (HomotopyCategory.quotient _ _).map φ = Φ ∧ IsHomogeneous φ s s' n

/-- The class `Φ` is **the value of a movie** of link diagrams: the movie has chain maps, and
each of them is in the class `Φ`.

See more: clark-morrison-walker-functoriality p.17
Convention: the source has `ω = i` over the Gaussian integers; at other parameters the same rule is used, and with `ω ^ 2 ≠ -1` a movie with a Reidemeister move has no chain map, hence no value. -/
def IsMovieValue {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω Y)) : Prop :=
  (∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y, IsMovieMap m φ) ∧
    ∀ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsMovieMap m φ → (HomotopyCategory.quotient _ _).map φ = Φ

end ClarkMorrisonWalker
