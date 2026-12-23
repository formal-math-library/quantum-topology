import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.ChainFactorization.SplitCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Actions on an algebra over the little cubes

The actions on an algebra `B` over the little cubes are the actions on `B` read on the symmetric
monoidal envelopes of left modules and of little cubes: both are the maps on the pairs of a word of
colours of left modules and a family of single cubes that preserve inert edges, lie over the smash
product and are `B` at the module colour (Lurie, *Higher algebra*, 2.2.4.9 and 3.2.4.3).

## Main results

* `FieldTheoryResults.DefectTriple.exists_cubeActions_isEquivalence`
* `FieldTheoryResults.DefectTriple.exists_algebraActions_isEquivalence`: restriction from the envelopes is an
  equivalence of actions.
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

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The actions on an algebra `B` over the little cubes, read on `LM` and the little cubes: the
maps over the smash product that preserve inert edges and are `B` at the module colour. -/
def wordActions (d : ℕ) (q : V ⟶ NFin.{u}) (B : (singleCubes.{u} d : SSet.{u}) ⟶ V) :=
  fullSections q (smashProj ModuleWord.proj ((singleCubes.{u} d).ι ≫ cubeFamilies.proj.{u} d))
      {F | IsInertPreserving (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)
        ((homVertexEquiv _ V).symm F)} ⊓
    fibre ((MonoidalClosed.pre (lift (SSet.const (nerveEquiv.symm ModuleWord.module))
      (𝟙 (singleCubes.{u} d : SSet.{u})))).app V) (homVertexEquiv _ V B)

/-- The actions on split families and single cubes are the bifunctors on `LM` and the little cubes
that are the algebra at the module colour. -/
theorem splitActions_eq (d : ℕ) (q : V ⟶ NFin.{u}) (B : (cubeFamilies.{u} d : SSet.{u}) ⟶ V) :
    splitActions (cubeFamilies.proj d) q (singleCubes d) B =
      wordActions d q ((singleCubes d).ι ≫ B) := by
  unfold wordActions
  refine congrArg (· ⊓ _) ?_
  exact rfl

/-- **Restriction from the envelopes to `LM` and the little cubes is an equivalence of actions.** -/
theorem exists_algebraActions_isEquivalence (d : ℕ) (hq : IsCoCartesianFibration q)
    (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌) :
    ∃ r : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) ⟶
        (wordActions d q ((singleCubes d).ι ≫ (homVertexEquiv _ V).symm B.1) : SSet.{u}),
      r ≫ (wordActions d q ((singleCubes d).ι ≫ (homVertexEquiv _ V).symm B.1)).ι =
          (algebraActions (cubeFamilies.proj.{u} d) q B).ι ≫
            (MonoidalClosed.pre (splitPartInclusion (singleCubes.{u} d))).app V ∧
        IsEquivalence r := by
  have h := exists_cubeActions_isEquivalence d hq B
  rw [splitActions_eq] at h
  exact h

end FieldTheoryResults.DefectTriple

end
