import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSplitCubes
import Canon.ChainFactorization.DefectTriple.Proofs.GridCriterion
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres

/-!
# The centre of an algebra over the little cubes is unique

Two centres of an algebra `B` over the little `d`-cubes are equivalent as algebras over the little
`(d + 1)`-cubes: the actions on `B` that are final are equivalent, and an algebra over little cubes
is determined by its values on grids, the products of intervals with boxes (Lurie, *Higher algebra*,
5.1.2.2).

## Main result

* `ChainFactorization.IsHigherCentre.iff_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open FurtherTheory FieldTheoryResults.DefectTriple

namespace ChainFactorization

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q] {d : ℕ}

/-- **The centre is unique up to equivalence**: if `Z` is the centre of `B`, then another algebra
over the little `(d + 1)`-cubes is the centre of `B` exactly when it is naturally equivalent to `Z`
over the pointed finite sets. -/
theorem IsHigherCentre.iff_areNaturallyEquivalentOver
    {B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌}
    {Z Z' : (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) _⦋0⦌}
    (h : IsHigherCentre q d B Z) :
    IsHigherCentre q d B Z' ↔
      AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm Z.1)
        ((homVertexEquiv _ V).symm Z'.1) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  constructor
  · intro h'
    obtain ⟨F, hF, hZ⟩ := (isHigherCentre_iff_grid q d B Z).1 h
    obtain ⟨F', hF', hZ'⟩ := (isHigherCentre_iff_grid q d B Z').1 h'
    refine areNaturallyEquivalentOver_of_toCubeFamilies d.succ_pos inferInstance
      (of_mem_fullSubcomplex Z.2.2) (of_mem_fullSubcomplex Z'.2.2) ?_
    rw [← gridSplitMap_toCubeFamilies_gridProduct]
    simp only [Category.assoc]
    refine CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ ?_)
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hZ)
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left _
          (SetCentres.areNaturallyEquivalentOver_of_centres _ q hF hF')) hZ')
  · intro h'
    obtain ⟨F, hF, hZ⟩ := h
    exact ⟨F, hF, CatTransfer.areNaturallyEquivalentOver_trans hq hZ
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ h')⟩

end ChainFactorization
