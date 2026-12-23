/-
Actions on an algebra over the little cubes are left modules in these algebras.
-/
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertLittleCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LeftModuleActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitCubes

/-!
# Actions on an algebra over the little cubes as left modules

The families of unions of cubes are the envelope of the little cubes, the part on single cubes.
So the actions on an algebra `B` over the little cubes are the left modules in these algebras that
act on `B` (Lurie, *Higher algebra*, 2.2.4.9).

## Main results

* `FieldTheoryResults.DefectTriple.exists_cubeModules_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- **The actions on an algebra over the little cubes are the left modules in these algebras that
act on it.** -/
theorem exists_cubeModules_isEquivalence {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q)
    (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌) :
    ∃ i : (algebraActions (cubeFamilies.proj.{u} n) q B : SSet.{u}) ⟶
        (fibre (moduleBifunctors.module (singleCubesProj.{u} n) q)
          (((MonoidalClosed.pre (singleCubes.{u} n).ι).app V).app _ B.1) : SSet.{u}),
      i ≫ (fibre (moduleBifunctors.module (singleCubesProj.{u} n) q) _).ι ≫
            (moduleBifunctors (singleCubesProj.{u} n) q).ι =
          (algebraActions (cubeFamilies.proj.{u} n) q B).ι ≫
            (MonoidalClosed.pre (moduleOperad.ι ⊗ₘ (singleCubes.{u} n).ι)).app V ∧
        IsEquivalence i := by
  obtain ⟨σ, H, H₁, hH₁, hσ, hH, hHc, hσc⟩ := exists_singles_homotopy_restrict.{u} n
  exact exists_moduleBifunctors_isEquivalence _ q (singleCubes.{u} n).ι hq B
    isInertEdgeOver_singleCubes_iff σ H H₁ hH₁ hσ hH hHc hσc

end FieldTheoryResults.DefectTriple

end
