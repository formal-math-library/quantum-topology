/-
Ribbon concordances and Khovanov homology: statements.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.KhovanovGroup
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.CobordismReverse
import Canon.Knot.RibbonConcordance

/-!
# Ribbon concordances and Khovanov homology

The statements of the theorem of Levine and Zemke: the map that a ribbon concordance induces on
Khovanov homology is injective, and the map of the reversed concordance is a left inverse of it.
-/

open CategoryTheory BarNatan
open scoped Manifold TensorProduct

namespace KhovanovB

/-- **The reversed ribbon concordance gives a left inverse on Khovanov homology** (Levine and
Zemke).  Let `C` be a ribbon concordance from the oriented link `L₀` to the oriented link `L₁`,
in the sense that it is isotopic relative to the boundary to one on which the time has critical
points of index `0` and `1` only, and let `Kh` of a movie be the homomorphism that its chain map
induces on Khovanov homology over the integers, in each homological degree `i`.  All movies that
present one cobordism between diagrams of its ends have one map `Kh` up to sign, of bidegree
`(0, 0)` for a concordance.  The two links have diagrams; let `D₀` and `D₁` be any diagrams of
them.

1. `C` and its reverse `C̄` are presented by movies between the two diagrams, in the two
   directions.
2. For every movie `m` that presents `C` and every movie `m'` that presents `C̄`, the map `Kh m`
   has bidegree `(0, 0)`, and so has `Kh m'`; `Kh m` followed by `Kh m'` is the identity, in
   every degree, or is the negative of the identity, in every degree; and `Kh m` is injective and
   carries every `Kh^{i,j}` of `D₀` onto a direct summand of that of `D₁`.
3. With the sign-definite, functorial maps of Clark, Morrison and Walker, those of disoriented
   Khovanov homology over the Gaussian integers, the sign is `+1`.  Isomorphisms `E₀`, `E₁` make
   this homology of the two diagrams `ℤ[i] ⊗ Kh`, keeping both degrees; the two movies have values;
   every value of `m` is carried to `Kh m` or to its negative, every value of `m'` likewise, and
   the value of `m` followed by that of `m'` is the identity on homology.

Catalogue: qt-thm-w-levinezemke-the-reversed-ribbon-concordance-give
First proved or stated (we believe): Levine, Zemke (2019), Khovanov homology and ribbon concordances (left inverse, injectivity and direct summand); Jacobsson (2002), An invariant of link cobordisms from Khovanov homology (induced maps unique up to sign); Clark, Morrison, Walker (2007), Fixing the functoriality of Khovanov homology (disoriented maps, Khovanov's up to sign).
See more: levine-zemke-khovanov-homology-ribbon p.3
Convention: cobordisms lie in `ℝ³ × [0, 1]`, as the source's footnote allows; a cobordism acts through any movie that presents it between chosen diagrams of its ends, and `so` orders the states of each diagram; the normalisation of the sign is that of Clark, Morrison and Walker. -/
theorem reverse_leftInverse_of_isRibbonConcordance
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    (C : Knot.LinkCobordism L₀ L₁)
    (hC : ∃ C' : Knot.LinkCobordism L₀ L₁, C.IsotopicB C' ∧ C'.IsRibbonConcordance) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
    let part := fun (X : OrientedTangleDiagram []) (i j : ℤ) =>
      khovanovHomologyPart X Fin.instLinearOrder (so X) i j
    let disC := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1
    let shift := fun X : OrientedTangleDiagram [] =>
      (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).2
    let K := fun X : OrientedTangleDiagram [] => (HomotopyCategory.quotient _ _).obj (disC X)
    let P := ClarkMorrisonWalker.khHomologyFunctor GaussianInt ClarkMorrisonWalker.gaussianI
    (∀ {k k' : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
      {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'} (S : Knot.LinkCobordism A B)
      (DA : ClarkMorrisonWalker.DiagramChoice A) (DB : ClarkMorrisonWalker.DiagramChoice B)
      (m₁ m₂ : Movie DA.diagram DB.diagram), ClarkMorrisonWalker.IsPresentedBy DA DB S m₁ →
      ClarkMorrisonWalker.IsPresentedBy DA DB S m₂ →
      ((∀ i : ℤ, Kh m₁ i = Kh m₂ i) ∨ ∀ i : ℤ, Kh m₁ i = -Kh m₂ i) ∧
        (S.IsConcordance → ∀ i j : ℤ,
          (part DA.diagram i j).map (Kh m₁ i).hom ≤ part DB.diagram i j)) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₀) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₁) ∧
    ∀ (D₀ : ClarkMorrisonWalker.DiagramChoice L₀) (D₁ : ClarkMorrisonWalker.DiagramChoice L₁),
    let X₀ := D₀.diagram
    let X₁ := D₁.diagram
    (∃ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m) ∧
    (∃ m', ClarkMorrisonWalker.IsPresentedBy D₁ D₀ C.reverse m') ∧
    ∃ (E₀ : ∀ r, (P r).obj (K X₀) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (khovanovHomology X₀ Fin.instLinearOrder (so X₀) r).carrier)
      (E₁ : ∀ r, (P r).obj (K X₁) ≃ₗ[GaussianInt] GaussianInt ⊗[ℤ]
        (khovanovHomology X₁ Fin.instLinearOrder (so X₁) r).carrier),
    (∀ r j : ℤ, (ClarkMorrisonWalker.homologyPart (disC X₀) (shift X₀) r j).map
        (E₀ r).toLinearMap = (part X₀ r j).baseChange GaussianInt) ∧
    (∀ r j : ℤ, (ClarkMorrisonWalker.homologyPart (disC X₁) (shift X₁) r j).map
        (E₁ r).toLinearMap = (part X₁ r j).baseChange GaussianInt) ∧
    ∀ (m : Movie X₀ X₁) (m' : Movie X₁ X₀), ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m →
      ClarkMorrisonWalker.IsPresentedBy D₁ D₀ C.reverse m' →
      (∀ i j : ℤ, (part X₀ i j).map (Kh m i).hom ≤ part X₁ i j ∧
        (part X₁ i j).map (Kh m' i).hom ≤ part X₀ i j) ∧
      ((∀ i : ℤ, Kh m i ≫ Kh m' i = 𝟙 _) ∨ ∀ i : ℤ, Kh m i ≫ Kh m' i = -𝟙 _) ∧
      (∀ i : ℤ, Function.Injective (Kh m i).hom) ∧
      (∀ i j : ℤ, ∃ W,
        Disjoint ((part X₀ i j).map (Kh m i).hom) W ∧
          (part X₀ i j).map (Kh m i).hom ⊔ W = part X₁ i j) ∧
      (∃ Φ : K X₀ ⟶ K X₁, ClarkMorrisonWalker.IsMovieValue m Φ) ∧
      (∃ Φ' : K X₁ ⟶ K X₀, ClarkMorrisonWalker.IsMovieValue m' Φ') ∧
      ∀ (Φ : K X₀ ⟶ K X₁) (Φ' : K X₁ ⟶ K X₀),
        ClarkMorrisonWalker.IsMovieValue m Φ → ClarkMorrisonWalker.IsMovieValue m' Φ' →
        (∃ ε : ℤˣ, ∀ r x, E₁ r (((P r).map Φ).hom x) =
          (ε : ℤ) • ((Kh m r).hom.baseChange GaussianInt) (E₀ r x)) ∧
        (∃ ε : ℤˣ, ∀ r x, E₀ r (((P r).map Φ').hom x) =
          (ε : ℤ) • ((Kh m' r).hom.baseChange GaussianInt) (E₁ r x)) ∧
        ∀ r : ℤ, (P r).map Φ ≫ (P r).map Φ' = 𝟙 _ :=
  sorry

/-- **Ribbon concordance maps are injective on Khovanov homology** (Levine and Zemke).  Let `C`
be a ribbon concordance from the oriented link `L₀` to the oriented link `L₁`.  The two links
have diagrams, and for any diagrams `D₀` and `D₁` of them some movie between the diagrams
presents `C`, and for every such movie the homomorphism that its chain map induces on Khovanov
homology over the integers, which is the map `Kh(C)` and is the same for all such movies up to
sign, is injective in every homological degree and carries the part of every bidegree onto a
direct summand of that part.

Catalogue: qt-thm-w-ribbon-concordance-maps-are-injective-on-khovano
First proved or stated (we believe): Levine, Zemke (2019), Khovanov homology and ribbon concordances (injectivity); Jacobsson (2002), An invariant of link cobordisms from Khovanov homology (uniqueness of the induced maps up to sign).
See more: levine-zemke-khovanov-homology-ribbon p.3
Convention: cobordisms lie in `ℝ³ × [0, 1]`, as the source's footnote allows; `Kh(C)` is the map of any movie that presents `C` between chosen diagrams of its ends, and `so` orders the states of each diagram. -/
theorem homologyMap_injective_of_isRibbonConcordance
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    (C : Knot.LinkCobordism L₀ L₁) (hC : C.IsRibbonConcordance) :
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₀) ∧
    Nonempty (ClarkMorrisonWalker.DiagramChoice L₁) ∧
    ∀ (D₀ : ClarkMorrisonWalker.DiagramChoice L₀) (D₁ : ClarkMorrisonWalker.DiagramChoice L₁),
    (∃ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m) ∧
      ∀ m, ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m →
        let f := fun i : ℤ =>
          m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
        (∀ m', ClarkMorrisonWalker.IsPresentedBy D₀ D₁ C m' →
          (∀ i : ℤ, m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
              f i) ∨
            ∀ i : ℤ, m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
              -f i) ∧
        (∀ i : ℤ, Function.Injective (f i).hom) ∧
        ∀ i j : ℤ, ∃ W,
          Disjoint ((khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j).map
              (f i).hom) W ∧
            (khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j).map
                (f i).hom ⊔ W =
              khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) i j :=
  sorry

end KhovanovB
