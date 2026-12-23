/-
Functoriality of disoriented Khovanov homology: the statement.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Algebra.GradedEulerChar
import Canon.BarNatan.KhovanovGroup
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.CobordismCategory
import Canon.LinkPoly.UnnormalizedJones
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Functoriality of disoriented Khovanov homology

The statement that the disoriented Khovanov complex over the Gaussian integers, with the seam
relations at `ω = i`, is an exact functor on oriented link cobordisms in `ℝ³ × [0, 1]` and on
isotopies of oriented links in the 3-sphere, with its homology, its Euler characteristic and its
comparison with Khovanov homology.
-/

open CategoryTheory BarNatan
open scoped Manifold TensorProduct
open Metric

namespace ClarkMorrisonWalker

/-- **Functoriality of Khovanov homology after Clark, Morrison and Walker.**  Over the Gaussian
integers, with `ω = i`, the following hold of the disoriented complexes of the link diagrams `X`,
`C X` with the shifts `s X` of its states; `K X` is `C X` up to homotopy.

(1) Every oriented link of `ℝ³` has a chosen diagram.  For any choice `D` of one for each link
there are morphisms `Kh L M f : K (D L) → K (D M)`, one for each morphism `f` of the category of
link cobordisms, that send identities to identities and composites to composites, with no sign or
unit left over.  Every cobordism is presented by a movie, and `Kh` of its class is the value of
every movie that presents it; it has a homogeneous chain map of degree `χ`, the Euler
characteristic, and for the track of an isotopy it is an isomorphism of degree zero.

(1a) Every oriented link of the 3-sphere has a chosen diagram.  For any choice of them there are
isomorphisms of degree zero for the isotopies between links, which see an isotopy only up to
isotopy and respect rest and composition; they are the values of the movies that present the
isotopy, and every isotopy is presented.

(2) On homology, through `khHomologyFunctor`, the functor of (1) has values in bigraded modules:
a cobordism maps the part of bidegree `(r, j)` into that of bidegree `(r, j + χ)`, and for a
diagram that a link shows the homology is the direct sum of its parts.

(3) For such a diagram finitely many parts are nonzero, each is finitely generated, and their
graded Euler characteristic is the unnormalized Jones polynomial.

(4) The homology of each such diagram is Khovanov homology tensored with the Gaussian integers, by
isomorphisms that keep both degrees and carry the map of every movie of an isotopy to Khovanov's
map of that movie, up to one sign.

Catalogue: qt-thm-newst-075
First proved or stated (we believe): Clark, Morrison, Walker (2009), Fixing the functoriality of Khovanov homology; Morrison, Walker, Wedrich (2019), Invariants of 4-manifolds from Khovanov-Rozansky link homology [functoriality in the 3-sphere].
See more: clark-morrison-walker-functoriality p.4 ; clark-morrison-walker-functoriality p.3
Convention: crossings are ordered by their numbers; the orders `so` of the states enter only Khovanov's groups, as in the functoriality up to sign; a chosen diagram carries any isotopy into general position, and in the 3-sphere an isotopy moves the link off the deleted point. -/
theorem disorientedKhovanov_functorial :
    ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
    let C := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt gaussianI).1
    let s := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt gaussianI).2
    let K := fun X => (HomotopyCategory.quotient _ _).obj (C X)
    let P := khHomologyFunctor GaussianInt gaussianI
    (∀ L : Knot.LinkCob, Nonempty (DiagramChoice L.2)) ∧
    (∀ D : ∀ L : Knot.LinkCob, DiagramChoice L.2,
      let X := fun L => (D L).diagram
      ∃ Kh : ∀ L M : Knot.LinkCob, (L ⟶ M) → (K (X L) ⟶ K (X M)),
        (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
        (∀ L M N f g, Kh L N (f ≫ g) = Kh L M f ≫ Kh M N g) ∧
        ∀ L M (S : Knot.LinkCobordism L.2 M.2),
          let F := Kh L M (Quot.mk _ S : L ⟶ M)
          let χ := AlgebraicTopology.eulerCharacteristic S.surface
          (∃ m, IsPresentedBy (D L) (D M) S m) ∧
          (∀ m, IsPresentedBy (D L) (D M) S m → IsMovieValue m F) ∧
          IsHomogeneousClass F (s (X L)) (s (X M)) χ ∧
          (∀ r j, (homologyPart (C (X L)) (s (X L)) r j).map ((P r).map F).hom ≤
            homologyPart (C (X M)) (s (X M)) r (j + χ)) ∧
          (S.IsTrack → IsIso F ∧ IsHomogeneousClass F (s (X L)) (s (X M)) 0)) ∧
    (∀ n (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Nonempty (SphereDiagramChoice L)) ∧
    (∀ n, let Lk := Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n
      ∀ D : ∀ L : Lk, SphereDiagramChoice L,
      let X := fun L : Lk => (D L).diagram
      ∃ Kh : ∀ L M : Lk, Knot.Link.Isotopy L M → (K (X L) ⟶ K (X M)),
        (∀ (L M : Lk) f g, Knot.Link.Isotopy.IsIsotopic f g → Kh L M f = Kh L M g) ∧
        (∀ L : Lk, Kh L L (.refl L) = 𝟙 _) ∧
        (∀ (L M N : Lk) f g, Kh L N (f.trans g) = Kh L M f ≫ Kh M N g) ∧
        ∀ (L M : Lk) f,
          (∃ m, IsSpherePresentedBy (D L) (D M) f m) ∧
          (∀ m, IsSpherePresentedBy (D L) (D M) f m → IsMovieValue m (Kh L M f)) ∧
          IsIso (Kh L M f) ∧ IsHomogeneousClass (Kh L M f) (s (X L)) (s (X M)) 0) ∧
    (∀ X, Knot.Frame (OrientedTangleDiagram.toCode X) →
      (∀ r, DirectSum.IsInternal fun j => homologyPart (C X) (s X) r j) ∧
      {p : ℤ × ℤ | homologyPart (C X) (s X) p.1 p.2 ≠ ⊥}.Finite ∧
      (∀ r j, Module.Finite GaussianInt (homologyPart (C X) (s X) r j)) ∧
      Module.gradedEulerChar GaussianInt (fun r j => homologyPart (C X) (s X) r j) =
        LinkPoly.unnormalizedJones X.toCode.1 X.toCode.2) ∧
    ∃ E : ∀ X, Knot.Frame (OrientedTangleDiagram.toCode X) → ∀ r, (P r).obj (K X) ≃ₗ[GaussianInt]
        GaussianInt ⊗[ℤ] (khovanovHomology X Fin.instLinearOrder (so X) r).carrier,
      (∀ X F r j, (homologyPart (C X) (s X) r j).map (E X F r).toLinearMap =
        (khovanovHomologyPart X Fin.instLinearOrder (so X) r j).baseChange GaussianInt) ∧
      ∀ X Y F G (m : Movie X Y) J (S : Knot.LinkCobordism F.link G.link),
        m.toKnot.Represents F J G S → S.IsTrack → ∀ Φ : K X ⟶ K Y, IsMovieValue m Φ →
          ∃ ε : ℤˣ, ∀ r (x : (P r).obj (K X)), E Y G r (((P r).map Φ).hom x) =
            (ε : ℤ) • ((m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
              r).hom.baseChange GaussianInt) (E X F r x) := sorry

end ClarkMorrisonWalker
