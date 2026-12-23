/-
Ribbon concordances and direct summands of Khovanov homology: proof.
-/
import Canon.Khovanov.RibbonConcordance.Proofs
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.FurtherTheory.CobordismIsotopy
import Canon.Lemmas.FurtherTheorems.RibbonConcordance.Coefficients
import Canon.FurtherTheorems.RibbonConcordance.Statements

/-!
# Ribbon concordances and direct summands of Khovanov homology: proof

* `FurtherTheorems.RibbonConcordance.exists_prod_addEquiv_khovanovHomologyPart_proved`.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker
open scoped Manifold

namespace FurtherTheorems.RibbonConcordance

universe u

/-- A ribbon concordance embeds Khovanov homology as a direct summand.

Route: the source deduces the summand from its theorem that the reversed concordance gives a left
inverse, and so does the proof: `KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved` gives
the injectivity and the complement over the integers, bidegree by bidegree.  Departure from the
source for other coefficients: where it runs the same argument over the ring, the summand is carried
over from the integers.  The code of a diagram computes its homology
(`BarNatan.OrientedTangleDiagram.nonempty_khovanovHomologyPart_linearEquiv`), its chains are free,
and for complexes of free modules a retraction of homology comes from a homotopy retraction
(`FurtherTheorems.RibbonConcordance.exists_prod_linearEquiv_bracketHomology`). -/
theorem exists_prod_addEquiv_khovanovHomologyPart_proved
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
          KhovanovB.homology R D₁.diagram.toCode.1 D₁.diagram.toCode.2 i j) := by
  obtain ⟨hsign, h₀, h₁, hall⟩ := KhovanovB.reverse_leftInverse_of_isRibbonConcordance_proved so C
    ⟨C, FurtherTheory.isotopicB_self C, hC⟩
  refine ⟨h₀, h₁, fun D₀ D₁ => ?_⟩
  obtain ⟨hm, ⟨m', hm'⟩, E₀, E₁, -, -, hall⟩ := hall D₀ D₁
  have h3 : ∀ m, IsPresentedBy D₀ D₁ C m → ∀ i j : ℤ,
      ∃ (M : Type) (_ : AddCommGroup M)
        (e : (khovanovHomologyPart D₀.diagram Fin.instLinearOrder (so D₀.diagram) i j × M) ≃+
          khovanovHomologyPart D₁.diagram Fin.instLinearOrder (so D₁.diagram) i j),
        ∀ x, e (x, 0) = (m.homologyMap (khovanovTQFT ⋙
          inducedFunctor GradedModuleCatB.carrier) so i).hom x := fun m hm i j => by
    obtain ⟨-, -, hinj, hW, -⟩ := hall m m' hm hm'
    obtain ⟨W, hd, hs⟩ := hW i j
    obtain ⟨e, he⟩ := exists_prod_addEquiv_of_disjoint _ (hinj i) hd hs
    exact ⟨W, inferInstance, e, fun x => (he (x, 0)).trans (add_zero _)⟩
  refine ⟨hm, fun m m' hm hm' => (hsign C D₀ D₁ m m' hm hm').1, h3, fun R _ i j => ?_⟩
  obtain ⟨m, hm⟩ := hm
  refine exists_prod_linearEquiv_bracketHomology R (fun k => ?_) i
  obtain ⟨M, _, e, -⟩ := h3 m hm k j
  obtain ⟨e₀⟩ := D₀.diagram.nonempty_khovanovHomologyPart_linearEquiv (so D₀.diagram) k j
  obtain ⟨e₁⟩ := D₁.diagram.nonempty_khovanovHomologyPart_linearEquiv (so D₁.diagram) k j
  exact ⟨M, inferInstance,
    ⟨((e₀.symm.toAddEquiv.prodCongr (AddEquiv.refl M)).trans e).trans e₁.toAddEquiv⟩⟩

end FurtherTheorems.RibbonConcordance
