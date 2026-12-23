/-
Functoriality of the Khovanov bracket under link cobordisms, up to sign.
-/
import Canon.BarNatan.MovieMap
import Canon.BarNatan.MovieCode
import Canon.BarNatan.Projectivization
import Canon.Knot.CobordismCategory

/-!
# Functoriality of the Khovanov bracket up to sign

The statement of Bar-Natan's functoriality theorem in the closed case: the chain maps that the
Khovanov bracket attaches to the movies of link diagrams, taken in the projectivization of the
category of formal complexes modulo homotopy, depend only on the isotopy class of the link
cobordism that a movie presents, and they respect the identities and the composition of link
cobordisms.
-/

open CategoryTheory

namespace BarNatan

/-- **Functoriality of the Khovanov bracket up to sign (closed case).**  A movie `m` from the
oriented link diagram `X` to the oriented link diagram `Y`, a sequence of Reidemeister moves,
births, deaths, saddles and relabellings, has a chain map between the Khovanov brackets of `X`
and `Y`, a morphism of `Kob(∅)`, the formal complexes over `Cob3l 0`.  Write `Kh m` for its
image under the quotient functor onto `Kob/h(∅)`, the formal complexes modulo homotopy, followed
by the functor onto its projectivization `Kob/±h(∅)`: the chain map up to homotopy and up to an
overall sign.  A placement `F` of the code of `X` is a link in general position with that code
placed on its diagram.

1. Every link cobordism is presented by some movie.  Precisely, a placement of the code of `X`
   does not show the regions of `X`, so one chooses, for every diagram `X` and every placement
   `F` of its code, a diagram `R X F` with the same code, on which `F` is placed as well, the
   placement being written `Φ X F`: the diagram of the link of `F` with its regions.  The choice
   can be made so that every link cobordism in `ℝ³ × [0, 1]` between the links of two placements
   is presented by a movie between the two chosen diagrams.
2. Two movies from `X` to `Y` that present link cobordisms `S` and `S'` from the link of `F₀`
   to the link of `F₁` which are isotopic relative to the boundary have the same `Kh`; the
   frames that show the diagrams of the two movies between the first and the last are any
   sequences `J` and `J'`.  So `Kh` takes the same value on isotopic cobordisms.
3. A movie that presents a cobordism in the class of the product cobordism, the identity of the
   category of link cobordisms modulo isotopy, has `Kh` the identity.
4. If `m`, `m'` and `m''` present `S`, `S'` and a cobordism in the class of the stack of `S` and
   `S'`, their composite in the category of link cobordisms modulo isotopy, then `Kh m''` is the
   composite of `Kh m` and `Kh m'`.

So `Kh` descends to a functor from the link diagrams and the isotopy classes of the cobordisms
between them to `Kob/±h(∅)`: it sends a link with a diagram to the bracket of the chosen diagram,
and the class of a cobordism to `Kh` of any movie that presents it between the chosen diagrams.

The cobordisms of the category `Cob3l 0` are those of `BarNatan.Cobordism`, surfaces known by
their boundary and the genera of their components: the choice of morphisms that Section 11.3 of
the source describes and for which it says that all its results hold.

Catalogue: qt-thm-kh-descends-to-a-functor-on-cobordisms-between-tangle-diagra
Convention: an object of the source's category is a link in general position with a code on its diagram (`Knot.Frame`), a morphism a `Knot.LinkCobordism`, presented by movies, possibly of one frame (`Knot.Movie.Represents`); a frame shows no regions, so its image is the bracket of a chosen diagram and code.
First proved or stated (we believe): Jacobsson (2004), An invariant of link cobordisms from Khovanov homology; Khovanov (2006), An invariant of tangle cobordisms [independent proof, preprint 2002]; Bar-Natan (2005), Khovanov's homology for tangles and cobordisms [simplified proof, extension to Kob]. -/
theorem movie_map_eq_of_represents
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) =>
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∃ (R : ∀ X : OrientedTangleDiagram [], Knot.Frame X.toCode → OrientedTangleDiagram [])
        (Φ : ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
          Knot.Frame (R X F).toCode),
      (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
        (⟨(R X F).toCode, Φ X F⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) =
          ⟨X.toCode, F⟩) ∧
      ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism (Φ X F₀).link (Φ Y F₁).link),
        ∃ (m : Movie (R X F₀) (R Y F₁))
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents (Φ X F₀) J (Φ Y F₁) S) ∧
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
        (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
        Kh m = Kh m') ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ → Kh m = 𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        Kh m'' = Kh m ≫ Kh m' :=
  sorry

end BarNatan
