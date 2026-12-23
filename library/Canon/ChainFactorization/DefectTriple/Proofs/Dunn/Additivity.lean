import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.BifunctorUniqueness
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.DunnEquivalence
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.PointUniqueness

/-!
# Additivity of the little cubes

Algebras over the little `(d + 1)`-cubes are associative algebras in algebras over the little
`d`-cubes, read as functors of two variables on algebra colours and families of `d`-cubes.  The
equivalence is restriction along a product, and on grids of intervals it is restriction along the
product of intervals with cubes.

See more: Lurie, *Higher algebra*, Theorem 5.1.2.2.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isEquivalence_restrict_gridProduct`
-/

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- **Additivity**: algebras over the little `(d + 1)`-cubes are equivalent to functors of two
variables on algebra colours and little `d`-cubes that keep coCartesian pairs, by a map which on
grids of intervals is restriction along the product of intervals with cubes. -/
theorem exists_isEquivalence_restrict_gridProduct {V : SSet.{1}} (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q] (d : ℕ) :
    ∃ E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) q : SSet.{1}) ⟶
        FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q,
      IsEquivalence E ∧ AreNaturallyEquivalentOver q
        (MonoidalClosed.uncurry (E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
          (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V))
        (MonoidalClosed.uncurry ((FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι ≫
          (MonoidalClosed.pre (gridProduct d)).app V)) := by
  have := quasicategory_cubeFamilies.{1} d
  obtain ⟨Λ, M, hΛ, rfl, hM⟩ := exists_moduleCubes d
  obtain ⟨hPr, hPrc, hPrj⟩ := algebraCubes_spec d hΛ hM
  replace hPrj := hPrj _ gridAlgebraModules_comp
  obtain ⟨E, hE, hEι⟩ := exists_isEquivalence_restrict_algebraCubes_of q _ hPr hPrc hPrj
    fun _ _ b b' hb hb' hbc hbc' h => by
      rcases d.eq_zero_or_pos with rfl | hd
      · exact areNaturallyEquivalentOver_of_point b b' hb hb' hbc hbc' h
      · exact areNaturallyEquivalentOver_of_grid_right hd b b' hb hb' hbc hbc' h
  exact ⟨E, hE, areNaturallyEquivalentOver_restrict_grid q hPrj hEι⟩

end FieldTheoryResults.DefectTriple

end
