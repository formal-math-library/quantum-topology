/-
Functoriality of Khovanov homology under link cobordisms, up to sign.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieMap
import Canon.BarNatan.MovieCode
import Canon.Knot.CobordismCategory
import Canon.AlgebraicTopology.EulerCharacteristic

/-!
# Functoriality of Khovanov homology up to sign

The statement that the homomorphism which a movie presentation of a link cobordism induces on
the bigraded Khovanov homology shifts the second degree by the Euler characteristic of the
cobordism, depends, up to an overall sign, only on the cobordism up to isotopy, and is functorial
up to sign for the category of link cobordisms.
-/

open CategoryTheory

namespace BarNatan

/-- **Functoriality of Khovanov homology up to sign.**  Let `X` and `Y` be oriented link
diagrams, `F₀` and `F₁` links in general position with the codes of `X` and `Y` placed on their
diagrams, and `S` a link cobordism in `ℝ³ × [0, 1]`, a compact oriented surface, from the first
link to the second.  A movie from `X` to `Y`, a finite sequence of Reidemeister moves, births,
deaths, saddles and relabellings of the code, induces on Khovanov homology the homomorphisms
`Hⁱ(X) → Hⁱ(Y)` of its chain map: the composite of the chain maps of its steps, which are the
homotopy equivalence of the invariance proof for a Reidemeister move, and the unit, the counit
and the saddle map, applied in every smoothing, for a birth, a death and a saddle.

1. The homomorphism of a movie that presents `S` maps the group `H^{i,j}(X)` into the group
   `H^{i,j+χ(S)}(Y)`, for all integers `i` and `j`, where `χ(S)` is the Euler characteristic of
   the surface `S`.
2. The homomorphisms of any two movies that present `S` up to isotopy relative to the boundary
   agree up to one overall sign: they are equal in all degrees `i`, or they are opposite in all
   degrees `i`.  So the homomorphism of `S`, that of any movie presenting it, is well defined up
   to sign.
3. A movie that presents a cobordism in the class of the product cobordism, the identity of the
   category of link cobordisms, induces the identity or its negative.
4. If `m`, `m'` and `m''` present `S`, `S'` and a cobordism in the class of the stack of `S` and
   `S'`, their composite in the category of link cobordisms, then the homomorphism of `m''` is
   the composite of those of `m` and `m'`, or the negative of this composite.

Catalogue: qt-thm-functoriality-of-khovanov-homology-under-link-cobordisms-up
Convention: homology of the complex of abelian groups which Khovanov's field theory (Section 7) makes of the bracket; `H^{i,j}` is the subgroup of `Hⁱ` of the classes of the cycles of degree `j`; a representation of `S` is a movie that presents it, with some frames of its diagrams between the two given ones.
First proved or stated (we believe): Jacobsson (2004), An invariant of link cobordisms from Khovanov homology; Khovanov (2006), An invariant of tangle cobordisms. -/
theorem khovanovHomology_functorial_up_to_sign
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    let H := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism F₀.link F₁.link),
      (∀ (m : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → ∀ i j : ℤ,
        (khovanovHomologyPart X Fin.instLinearOrder (so X) i j).map (H m i).hom ≤
          khovanovHomologyPart Y Fin.instLinearOrder (so Y) i
            (j + AlgebraicTopology.eulerCharacteristic S.surface)) ∧
      ∀ (m m' : Movie X Y) (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S →
        (∀ i : ℤ, H m i = H m' i) ∨ ∀ i : ℤ, H m i = -H m' i) ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ →
        (∀ i : ℤ, H m i = 𝟙 _) ∨ ∀ i : ℤ, H m i = -𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        (∀ i : ℤ, H m'' i = H m i ≫ H m' i) ∨ ∀ i : ℤ, H m'' i = -(H m i ≫ H m' i) :=
  sorry

end BarNatan
