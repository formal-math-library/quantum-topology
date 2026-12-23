/-
Ribbon concordances and direct summands of Khovanov homology: statement.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Khovanov.Homology
import Canon.Knot.RibbonConcordance

/-!
# Ribbon concordances and direct summands of Khovanov homology: statement

* `FurtherTheorems.RibbonConcordance.exists_prod_addEquiv_khovanovHomologyPart`: in every bidegree the
  map of a ribbon concordance is the inclusion of a direct summand of Khovanov homology.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker
open scoped Manifold

namespace FurtherTheorems.RibbonConcordance

universe u

/-- **A ribbon concordance embeds Khovanov homology as a direct summand** (Levine and Zemke).  Let
`C` be a ribbon concordance from the oriented link `L₀` to the oriented link `L₁`.  The two links
have diagrams, and for any diagrams `D₀` and `D₁` of them there are movies between the diagrams
that present `C`.  All of these movies induce one homomorphism `Kh(C)` on Khovanov homology over the
integers, up to sign, and for every bidegree `(i, j)`:

1. there are an abelian group `M` and an isomorphism from `Kh^{i,j}(D₀) ⊕ M` to `Kh^{i,j}(D₁)` that
   is `Kh(C)` on the first summand;
2. with coefficients in any commutative ring `R`, too, `Kh^{i,j}(D₁; R)` is isomorphic to the sum
   of `Kh^{i,j}(D₀; R)` and a further module.

Catalogue: qt-thm-w-part-levine-zemke-ribbon-khovanov-1
Convention: cobordisms lie in `ℝ³ × [0, 1]`, as the source's footnote allows; `Kh(C)` is the map of any movie that presents `C` between chosen diagrams of its ends, and `so` orders the states of each diagram. -/
theorem exists_prod_addEquiv_khovanovHomologyPart
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {n₀ n₁ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    (C : Knot.LinkCobordism L₀ L₁) (hC : C.IsRibbonConcordance) :
    Nonempty (DiagramChoice L₀) ∧ Nonempty (DiagramChoice L₁) ∧
    ∀ (D₀ : DiagramChoice L₀) (D₁ : DiagramChoice L₁),
      let Kh := fun (m : Movie D₀.diagram D₁.diagram) (i : ℤ) =>
        m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i
      let H := fun (D : OrientedTangleDiagram []) (i j : ℤ) =>
        khovanovHomologyPart D Fin.instLinearOrder (so D) i j
      (∃ m, IsPresentedBy D₀ D₁ C m) ∧
      (∀ m m', IsPresentedBy D₀ D₁ C m → IsPresentedBy D₀ D₁ C m' →
        (∀ i, Kh m i = Kh m' i) ∨ ∀ i, Kh m i = -Kh m' i) ∧
      (∀ m, IsPresentedBy D₀ D₁ C m → ∀ i j : ℤ,
        ∃ (M : Type) (_ : AddCommGroup M) (e : (H D₀.diagram i j × M) ≃+ H D₁.diagram i j),
          ∀ x : H D₀.diagram i j, e (x, 0) = (Kh m i).hom x) ∧
      ∀ (R : Type u) [CommRing R] (i j : ℤ), ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        Nonempty ((KhovanovB.homology R D₀.diagram.toCode.1 D₀.diagram.toCode.2 i j × M) ≃ₗ[R]
          KhovanovB.homology R D₁.diagram.toCode.1 D₁.diagram.toCode.2 i j) :=
  sorry

end FurtherTheorems.RibbonConcordance
