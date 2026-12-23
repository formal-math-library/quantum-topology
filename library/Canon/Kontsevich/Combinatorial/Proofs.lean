/-
The combinatorial Kontsevich integral of framed links: proofs.
-/
import Canon.Kontsevich.Combinatorial.Statements
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.StatementNotions.Kontsevich.AnyAssociator

/-!
# The combinatorial Kontsevich integral: proofs

The combinatorial integral of a framed link does not depend on the diagram or on the associator, and
is the Kontsevich integral.

## Main results

* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_invariant_proved`
* `Kontsevich.ParenthesizedDiagram.combinatorialIntegral_associator_independent_proved`
* `Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_framedLinkIntegral_proved`
-/

open scoped Manifold
open StatementNotions.CombinatorialKontsevich

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace Kontsevich.ParenthesizedDiagram

/-- **Invariance of the combinatorial Kontsevich integral for framed links**, proved.

Route: the source relates the combinatorial integral of a parenthesised tangle to the Kontsevich
integrals of a family of deformed tangles with regularising factors (Theorem 10.3.7).  Here the
deformation is made for plats only.  Without framing the integral of a diagram is the value of the
plat of its maxima, crossings and minima
(`Kontsevich.ParenthesizedDiagram.toReduced_combinatorialIntegral`).  That it does not depend on the
associator, the theorem of Le and Murakami in section 10.4.5, is `StrandChord.Plat.comb_eq`; it
rests on Drinfeld's theorem that two associators differ by a twist,
`StrandChord.exists_symmetric_twist`.  Over `ℂ` the value is the limit of the Kontsevich integrals
of small plats (`Kontsevich.Plat.tendsto_term`, in place of Proposition 8.4.5 and the regularising
factors) that are isotopic to the link, so it is the final integral of the link
(`Kontsevich.ParenthesizedDiagram.Presents.toReduced_normalized_eq_finalIntegral`), an isotopy
invariant (`Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`).  Drinfeld's rational
associator (`StrandChord.exists_isAssociator_rat`) carries this to every field of characteristic
zero (`Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_of_complex`); the
coproduct and the self-writhes give back the framed value
(`Kontsevich.ParenthesizedDiagram.normalizedCombinatorialIntegral_eq_of_toReduced_eq`).  A diagram
exists by `Kontsevich.ParenthesizedDiagram.exists_presents`.  Evenness is not used. -/
theorem normalizedCombinatorialIntegral_invariant_proved {K : Type*} [Field K] [CharZero K]
    (φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)))
    (hφ : Associator.IsDrinfeldSeries φ) (_heven : Associator.IsEven φ) (k : ℕ) :
    (∀ (D D' : ParenthesizedDiagram k)
        (L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      D.Presents L → D'.Presents L' → L.toLink.IsotopicB L'.toLink → L.framing = L'.framing →
        D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries K φ) =
          D'.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries K φ)) ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
        ∃ D : ParenthesizedDiagram k, D.Presents L :=
  ⟨fun _ _ _ _ hD hD' hiso hfr =>
    hD.normalized_eq_of_isotopicB hD' hiso hfr (StrandChord.isAssociator_evalChords hφ)
      (StrandChord.CompletedChordAlgebra.component_one_evalChords K 1 hφ.component_one)
      (StrandChord.CompletedChordAlgebra.isComulSquare_evalChords K 1 hφ.groupLike),
    fun L => exists_presents L⟩

/-- **Associator independence of the combinatorial Kontsevich integral**, proved.

Route: as in the source, a symmetric twist carries one associator into the other
(`StrandChord.exists_symmetric_twist`), and the twists at the cuts of a diagram cancel, so the two
integrals of one diagram agree (`StatementNotions.CombinatorialKontsevich.combinatorialIntegral_eq`).
For two diagrams the normalised integrals are compared through a Drinfeld associator, whose
normalised integral depends on the framed link alone
(`normalizedCombinatorialIntegral_eq_of_presents`).  The value at the hump is invertible and the
same for both associators, so the integrals agree with them once the numbers of maxima do
(`combinatorialIntegral_eq_of_numMaxima`).  A diagram exists by
`Kontsevich.ParenthesizedDiagram.exists_presents`. -/
theorem combinatorialIntegral_associator_independent_proved {K : Type*} [Field K] [CharZero K]
    (Φ Φ' : StrandChord.CompletedChordAlgebra K (Fin 3))
    (hΦ : StrandChord.IsAssociator K Φ) (hΦ' : StrandChord.IsAssociator K Φ') (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ D : ParenthesizedDiagram k, D.Presents L) ∧
      ∀ D D' : ParenthesizedDiagram k, D.Presents L → D'.Presents L →
        ((∀ c, D.numMaxima c = D'.numMaxima c) →
          D.combinatorialIntegral Φ = D'.combinatorialIntegral Φ') ∧
        D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' :=
  ⟨exists_presents L, fun _ _ hD hD' =>
    ⟨combinatorialIntegral_eq_of_numMaxima hΦ hΦ' hD hD' (Knot.Link.IsotopicB.refl _) rfl,
      normalizedCombinatorialIntegral_eq_of_presents hΦ hΦ' hD hD' (Knot.Link.IsotopicB.refl _)
        rfl⟩⟩

/-- **The combinatorial Kontsevich integral from an even associator equals the Kontsevich
integral**, proved.

Route: the source relates the two integrals for the Knizhnik–Zamolodchikov associator by deformed
parenthesised tangles and then changes the associator.  Here both steps are made for small plats
isotopic to the link.  Their Kontsevich integrals tend to the value of the plat of the diagram for
that associator (`Kontsevich.Plat.tendsto_term`).  This is the limit formula of Theorem 10.3.7; its
regularising factors are in `Kontsevich.Plat.asympEq_dilate_holBetween_hierFamily`, formula
(10.3.8.1) for the associating tangles is `Kontsevich.Plat.asympEq_slabHol_letter_slide_up` with
`Kontsevich.Plat.asympEq_slabHol_letter_slide_down`, the crossings are
`Kontsevich.Plat.asympEq_slabHol_letter_turn`, and the critical points are
`Kontsevich.Plat.mem_negligible_aboveCoeff_hier` with
`Kontsevich.Plat.mem_negligible_belowCoeff_hier`.  The value is the unframed combinatorial integral
for every associator (`Kontsevich.ParenthesizedDiagram.toReduced_combinatorialIntegral`,
`StrandChord.Plat.comb_eq`), since two associators differ by a twist (Theorem 8 of Le and Murakami,
`StrandChord.exists_symmetric_twist`) and the twist conjugates the braids
(`StrandChord.left_braidRep_twist`).  The value at the hump is the integral of the hump
(`toReduced_humpValue_eq_integral_hump`).  So the unframed images agree
(`Presents.toReduced_normalized_eq_finalIntegral`), and both integrals are the lifts of their images
with the framings in degree one
(`normalizedCombinatorialIntegral_eq_framedLinkIntegral_of_toReduced`).  A diagram exists by
`Kontsevich.ParenthesizedDiagram.exists_presents`. -/
theorem normalizedCombinatorialIntegral_eq_framedLinkIntegral_proved
    (φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)))
    (hφ : Associator.IsDrinfeldSeries φ) (_heven : Associator.IsEven φ) (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ D : ParenthesizedDiagram k, D.Presents L) ∧
      ∀ D : ParenthesizedDiagram k, D.Presents L →
        D.normalizedCombinatorialIntegral (StrandChord.associatorOfSeries ℂ φ) =
          Kontsevich.framedLinkIntegral L :=
  ⟨exists_presents L, fun _ hD => hD.normalized_eq_framedLinkIntegral
    (StrandChord.isAssociator_evalChords hφ)
    (StrandChord.CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one)
    (StrandChord.CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike)⟩

end Kontsevich.ParenthesizedDiagram
