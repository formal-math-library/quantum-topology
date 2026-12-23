/-
Functoriality of the link homology of Khovanov and Rozansky under link cobordisms: statement.
-/
import Canon.Knot.CobordismCategory
import Canon.Knot.Cobordism
import Canon.KhovanovRozansky.CobordismMap
import Canon.KhovanovRozansky.LinkHomology
import Canon.Algebra.GradedModuleProjCat
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Diagram.Presents

/-!
# Link homology is a functor on link cobordisms

The maps `C(S)` of link cobordisms, each read off a movie of `S`, make the link homology `Hₙ` of
Khovanov and Rozansky a functor from the category of oriented links and link cobordisms to the
category of bigraded rational vector spaces and graded linear maps up to nonzero rational factors;
`C(S)` shifts the second degree by `(1 - n) χ(S)`.
-/

open scoped Manifold
open CategoryTheory

namespace KhovanovRozansky

/-- **Functoriality of the `sl(n)` link homology under link cobordisms** (Khovanov–Rozansky,
Section 10, Proposition 37 and what follows it).  Let `n` be a positive integer.  The maps `C(S)`
form a functor `F` from the category of oriented links and link cobordisms to the category of
bigraded rational vector spaces with the linear maps homogeneous of some bidegree up to nonzero
rational factors:

* `F` sends a link `L` to its homology: for every oriented diagram `(D, o)` of `L`, the object
  `F(L)` is isomorphic in bidegree `(0, 0)` to the space with the parts `Hₙ^{i,j}(D)`, and for a
  frame `G` of `L`, a link in general position with its code `X`, such an isomorphism `e_G` from
  `F(L)` to `Hₙ(X)` is fixed;
* every link cobordism `S` between the links of frames `F₀` and `F₁` has a map `C(S)`, the common
  class up to nonzero factors of the maps `C(z)` of all movies `z` presenting `S`, and through
  `e` the morphism `F(S)` is `C(S)`; in particular `C(z)` does not depend on the movie up to a
  nonzero factor;
* for every link cobordism `S` from `L₀` to `L₁` the morphism `F(S)` has bidegree
  `(0, (1 - n) χ(S))`, that is, it carries `Hₙ^{i,j}(L₀)` into `Hₙ^{i,j+(1-n)χ(S)}(L₁)`, where
  `χ(S)` is the Euler characteristic of the surface `S`.

Catalogue: qt-thm-functoriality-of-khovanov-rozansky-sl-n-link-homology-under

First proved or stated (we believe): Khovanov, Rozansky (2004), Matrix factorizations and link homology [published 2008].
See more: khovanov-rozansky-matrix-factorizations-i p.101
See more: khovanov-rozansky-matrix-factorizations-i p.100

Convention: links are given by diagrams, here frames; `Hₙ(L)` is the homology of any diagram of `L`, identified by `e` up to factors; cobordisms are taken up to isotopy relative to the ends, as morphisms of the category of link cobordisms.
-/
theorem exists_functor_linkCob_projCat (n : ℕ) (hn : 0 < n) :
    ∃ (F : Knot.LinkCob ⥤ GradedModule.ProjCat.{0} ℚ (ℤ × ℤ))
      (e : ∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        F.obj ⟨G.n, G.link⟩ ≅
          (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
            fun p => ModuleCat.of ℚ (linkHomology n X.1 X.2 p.1 p.2))),
      (∀ (X : Knot.LinkCob) (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o X.2 →
        ∃ e' : F.obj X ≅ (fun p : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n D o p.1 p.2)),
          GradedModule.ProjCat.HasDegree e'.hom 0) ∧
      (∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        GradedModule.ProjCat.HasDegree (e X G).hom 0) ∧
      (∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F₀ : Knot.Frame X) (F₁ : Knot.Frame Y)
          (S : Knot.LinkCobordism F₀.link F₁.link),
        ∃ φ : (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
              fun p => ModuleCat.of ℚ (linkHomology n X.1 X.2 p.1 p.2)) ⟶
            (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
              fun p => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 p.1 p.2)),
          IsCobordismMap n F₀ F₁ S φ ∧
          F.map (X := ⟨F₀.n, F₀.link⟩) (Y := ⟨F₁.n, F₁.link⟩) (Quot.mk _ S) =
            (e X F₀).hom ≫ φ ≫ (e Y F₁).inv) ∧
      ∀ (X Y : Knot.LinkCob) (S : Knot.LinkCobordism X.2 Y.2),
        GradedModule.ProjCat.HasDegree (F.map (X := X) (Y := Y) (Quot.mk _ S))
          (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) :=
  sorry

end KhovanovRozansky
