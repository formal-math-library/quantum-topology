/-
Foam homology is coloured Khovanov-Rozansky homology: the proof.
-/
import Canon.FoamCategories.BulletHomology.Proofs.Assembly
import Canon.FoamCategories.BulletHomology.Proofs.ModelExistence
import Canon.FoamCategories.BulletHomology.Statements
import Canon.FoamCategories.FoamComplex.Proofs
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars

/-!
# Foam homology is coloured Khovanov-Rozansky homology: the proof

Foamations exist by the invariance theorem, the foams on identity webs of `n`-labels are scalars,
and the factorizations of the stages of a diagram with forward crossings are models of its
coloured homology, so the comparison holds for every diagram.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody

namespace FoamCat

-- so that the literals of `ZMod 2` are read as in the statement, through its commutative ring
attribute [local instance 1] DivisionSemiring.toSemiring DivisionRing.toRing
  Semifield.toCommSemiring Field.toCommRing in
/-- Catalogue: qt-thm-w-queffelecrose-foam-homology-equals-coloured-khov

Route: as published, the homology of the foam complex is compared with that of the matrix
factorizations through functors on the quotient of categorified `gl(2s)` by unbounded weights;
those to foams exist by `foamComplex_invariance_proved`. For the uniqueness result quoted from
Lauda–Queffelec–Rose and Cautis, two scalar functors at the top weight give proportional homology
(`IsFoamation.nonempty_homology_of_scalar`, `IsFoamation.nonempty_dualFoamHomology_of_model`);
for the decomposition quoted from Cautis–Kamnitzer–Morrison, words from the top weight to itself
are multiples of shifted identities (`exists_hasMultiplicity_of_top`); the foams of degree zero on
the identity web are the scalars (`hasScalarEnd_replicate`). The complexes of the crossings are
Wu's up to units and the shifts of his renormalisation (`exists_unit_layerStep`,
`IsFoamation.exists_pathSteps`, `nonempty_homology_stage_op`).
Departures: in place of a braid closure by Markov's theorem, every diagram is traded for one
with forward crossings of equal homology on both sides (`exists_forwardCrossings_homology`); in
place of a pseudofunctor to factorizations, the functor is the homology of those of glued webs
with the ends at zero, through a foamation for `n * s` pigments (`IsFoamation.modelFunctor`); in
place of duality and the isomorphism of planar graphs with `n`-labelled edges, the labels `n` are
cut and pairs of turns removed in the family of a stage (`sameTotal_stageCut`,
`ColouredKR.sameTotal_turnPairs`, `nonempty_stageFamily_equiv_colouredKR`); the two parities of
the factorizations are summed; the empty diagram is treated apart
(`exists_colouredHomology_nil`). -/
theorem dualFoamHomology_equiv_colouredKRHomology_proved (n : ℕ) (hn : 2 ≤ n) :
    (∀ m, 1 ≤ m → ∃ Φ : Pseudofunctor (CategorifiedGl ℂ m) (NFoam ℂ n), IsFoamation n Φ) ∧
      ∀ D : LinkDiagram n, ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s →
        ∀ (Φ : Pseudofunctor (CategorifiedGl ℂ (2 * s)) (NFoam ℂ n)) (hΦ : IsFoamation n Φ)
          (i j : ℤ),
          Nonempty (dualFoamHomology (foamComplex hΦ D) i j ≃ₗ[ℂ]
            colouredKRHomology ℂ D 0 (i - a) (j - b) × colouredKRHomology ℂ D 1 (i - a) (j - b)) :=
  ⟨(foamComplex_invariance_proved n hn ℂ).1,
    fun D => exists_stage_dualFoamHomology_equiv hn
      (fun s => hasScalarEnd_replicate (one_le_two.trans hn) s)
      (exists_isColouredModel_of_forward hn) D⟩

end FoamCat
