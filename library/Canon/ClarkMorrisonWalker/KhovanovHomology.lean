/-
Disoriented Khovanov homology of link diagrams and the maps of movies on it.
-/
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.BarNatan.MovieCode

/-!
# Disoriented Khovanov homology

The complex of disoriented smoothings of an oriented link diagram becomes a complex of modules
over the Gaussian integers under the tautological functor at the empty smoothing.  Its homology is
bigraded by the height and the quantum degree, and a movie acts on it through the class of its
chain maps up to homotopy.

## Main definitions

* `ClarkMorrisonWalker.disorientedKhovanovHomology`: the part of one bidegree.
* `ClarkMorrisonWalker.IsDisorientedKhovanovHomology`: the bigraded homology of the two diagrams
  of a movie, with the maps that the movie induces on complexes up to homotopy and on homology.
-/

open CategoryTheory BarNatan

namespace ClarkMorrisonWalker

/-- **Disoriented Khovanov homology `Kh^{r,j}` of an oriented link diagram**, over the Gaussian
integers with `ω = i`: the disoriented complex of the diagram, whose states stand shifted in
quantum degree by their height plus the writhe, is taken to modules by the tautological functor at
the empty smoothing; this is the part of quantum degree `j` of its homology in height `r`.

See more: clark-morrison-walker-functoriality p.17
Convention: the tautological functor at the empty smoothing is the TQFT; a link is given by a code without end points of one of its diagrams, and the same rule applies to every such code; crossings are tensored in the order of their numbers, another order gives an isomorphic homology. -/
noncomputable def disorientedKhovanovHomology (X : OrientedTangleDiagram []) (r j : ℤ) :
    Submodule GaussianInt ((khHomologyFunctor GaussianInt gaussianI r).obj
      ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X))) :=
  homologyPart (recordComplex GaussianInt gaussianI X) (recordShifts GaussianInt gaussianI X) r j

/-- The sum of the Euler characteristics of the changes of a movie: a birth and a death of a
circle count one, a saddle minus one, an isotopy and a Reidemeister move nothing. -/
def IsDisorientedKhovanovHomology.degree :
    {X Z : Σ P : Diagram.PD, P.Orientation} → Knot.Movie X Z → ℤ
  | _, _, @Quiver.Path.nil _ Knot.movieQuiver _ => 0
  | _, _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s =>
    IsDisorientedKhovanovHomology.degree m +
      if s.1 = .birth ∨ s.1 = .death then 1 else if s.1 = .saddle then -1 else 0

/-- The families `H₀` and `H₁` are **the bigraded disoriented Khovanov homology of the two
diagrams of the movie `m`, with the maps `Φ` and `f` that the movie induces**: `H₀ r j` and
`H₁ r j` are the parts of bidegree `(r, j)` of the homology of the first and of the last diagram,
`Φ` is the composite, in the homotopy category, of the chain maps of the steps of the movie, and
`f r j` is what `Φ` induces from the bidegree `(r, j)` to the bidegree `(r, j + χ)`, the number
`χ` being the sum of the Euler characteristics of the steps.

See more: standard; clark-morrison-walker-functoriality p.17
Convention: a bigraded module is the family of its parts; a movie's value is the one class up to homotopy to which every choice of its steps' chain maps composes, so unique where it exists, and with it the induced map; `χ` is read off the movie: one for a birth or death, minus one for a saddle, zero otherwise. -/
def IsDisorientedKhovanovHomology {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (H₀ : ∀ r : ℤ, ℤ → Submodule GaussianInt ((khHomologyFunctor GaussianInt gaussianI r).obj
      ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X))))
    (H₁ : ∀ r : ℤ, ℤ → Submodule GaussianInt ((khHomologyFunctor GaussianInt gaussianI r).obj
      ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI Y))))
    (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI Y))
    (f : ∀ r j, H₀ r j →ₗ[GaussianInt]
      H₁ r (j + IsDisorientedKhovanovHomology.degree m.toKnot)) : Prop :=
  H₀ = disorientedKhovanovHomology X ∧ H₁ = disorientedKhovanovHomology Y ∧ IsMovieValue m Φ ∧
    ∀ r j x, (f r j x).1 = ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom x.1

end ClarkMorrisonWalker
