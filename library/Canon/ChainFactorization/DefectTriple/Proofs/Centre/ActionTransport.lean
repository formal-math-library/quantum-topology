/-
Actions on an algebra over the little cubes as maps on split families and single cubes.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Actions on an algebra over the little cubes

The actions on an algebra `B` over the little cubes are the maps on the pairs of a split family of
colours of left modules and a family of single cubes that preserve inert edges, lie over the smash
product and are `B` at the module colour (Lurie, *Higher algebra*, 2.2.4.9).

## Main results

* `FieldTheoryResults.DefectTriple.exists_cubeActions_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- **Transport for the little cubes.**  Restriction to split families and single cubes is an
equivalence of the actions on an algebra and the inert-preserving maps that are the algebra at
the module colour. -/
theorem exists_cubeActions_isEquivalence (n : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q)
    (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌) :
    ∃ i : (algebraActions (cubeFamilies.proj.{u} n) q B : SSet.{u}) ⟶
        (splitActions (cubeFamilies.proj.{u} n) q (singleCubes.{u} n)
          ((homVertexEquiv _ V).symm B.1) : SSet.{u}),
      i ≫ (splitActions (cubeFamilies.proj.{u} n) q (singleCubes.{u} n)
          ((homVertexEquiv _ V).symm B.1)).ι =
          (algebraActions (cubeFamilies.proj.{u} n) q B).ι ≫
            (MonoidalClosed.pre (splitPartInclusion (singleCubes.{u} n))).app V ∧
        IsEquivalence i := by
  obtain ⟨σ, H, H₁, hH₁, hσ, hH, hHc, hσc⟩ := exists_singles_homotopy_restrict.{u} n
  exact exists_splitActions_isEquivalence _ q (singleCubes.{u} n) hq B σ H H₁ hH₁ hσ hH hHc hσc

end FieldTheoryResults.DefectTriple

end
