/-
The maps of the Clark–Morrison–Walker functor on cobordisms between links.
-/
import Canon.ClarkMorrisonWalker.KhovanovHomology
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.CobordismCategory

/-!
# The Khovanov functor of Clark, Morrison and Walker

With a diagram chosen for every oriented link of `ℝ³`, a link is sent to the disoriented complex
of its diagram and to the bigraded family of its homology modules, and a cobordism to the class up
to homotopy computed from a movie that presents it and to the maps of bidegree `(0, χ)` that this
class induces, `χ` being the sum of the Euler characteristics of the steps of the movie.

## Main definitions

* `ClarkMorrisonWalker.IsKhovanovFunctor`: the functor, for chosen diagrams and movies.
-/

open CategoryTheory BarNatan
open scoped Manifold

namespace ClarkMorrisonWalker

section Movie

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The class `Φ` and the maps `f` are computed for the cobordism `S` by the movie `m`: the movie
runs between the chosen diagrams and presents `S` continued by the tracks of the chosen isotopies,
`Φ` is the class up to homotopy of the composite of the chain maps of its steps, and `f r j` is
the map that `Φ` induces from the homology of bidegree `(r, j)` to that of bidegree `(r, j + χ)`,
the number `χ` being the Euler characteristic of the movie. -/
def IsKhovanovFunctor.IsComputedBy (D : DiagramChoice L) (D' : DiagramChoice L')
    (S : Knot.LinkCobordism L L') (m : Movie D.diagram D'.diagram)
    (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI D.diagram) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI D'.diagram))
    (f : ∀ r j, disorientedKhovanovHomology D.diagram r j →ₗ[GaussianInt]
      disorientedKhovanovHomology D'.diagram r (j + IsDisorientedKhovanovHomology.degree m.toKnot)) : Prop :=
  IsPresentedBy D D' S m ∧ IsDisorientedKhovanovHomology m
    (disorientedKhovanovHomology D.diagram) (disorientedKhovanovHomology D'.diagram) Φ f

end Movie

/-- **The Khovanov functor of Clark, Morrison and Walker**: with the diagram `D L` chosen for
every oriented link `L` of `ℝ³` and the movie `M S` for every cobordism `S`, the assignments `Kh`
and `kh` are the functor.  On objects it takes `L` to the disoriented complex of `D L` over the
Gaussian integers, with `ω = i`, and to the bigraded module whose part in the bidegree `(r, j)`
is its disoriented Khovanov homology there; on a cobordism, `Kh` is the class up to homotopy
computed by the chosen movie and `kh` the map of bigraded modules that this class induces, which
keeps the height and raises the quantum degree by the Euler characteristic of the cobordism.

See more: standard; clark-morrison-walker-functoriality p.15 ; clark-morrison-walker-functoriality p.17
Convention: given on cobordisms with a chosen movie, as constructed; isotopy invariance and composition are the functoriality theorem, not part; Kh is the class of the composite of the steps' maps, any chosen; a bigraded module is its family of parts; χ(Σ): 1 for a birth or death, -1 for a saddle, else 0. -/
def IsKhovanovFunctor (D : ∀ L : Knot.LinkCob, DiagramChoice L.2)
    (M : ∀ (L L' : Knot.LinkCob) (_S : Knot.LinkCobordism L.2 L'.2),
      Movie (D L).diagram (D L').diagram)
    (Kh : ∀ (L L' : Knot.LinkCob) (_S : Knot.LinkCobordism L.2 L'.2),
      (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI (D L).diagram) ⟶
        (HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI (D L').diagram))
    (kh : ∀ (L L' : Knot.LinkCob) (S : Knot.LinkCobordism L.2 L'.2) (r j : ℤ),
      disorientedKhovanovHomology (D L).diagram r j →ₗ[GaussianInt]
        disorientedKhovanovHomology (D L').diagram r (j + IsDisorientedKhovanovHomology.degree (M L L' S).toKnot)) :
    Prop :=
  ∀ (L L' : Knot.LinkCob) (S : Knot.LinkCobordism L.2 L'.2),
    IsKhovanovFunctor.IsComputedBy (D L) (D L') S (M L L' S) (Kh L L' S) (kh L L' S)

end ClarkMorrisonWalker
