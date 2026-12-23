/-
The ∞-operad of little cubes is equivalent to that of little disks.
-/
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Cubes
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Isofibration
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.FurtherNotions.LittleCubes.InertEdges

/-!
# Little cubes and little disks

The ∞-operad of little `n`-cubes is equivalent to the ∞-operad of little disks in the unit ball of
`ℝⁿ`.  Both contain the little disks whose images of the cube are disjoint, and the spaces of
operations of both deform onto those of this common part.

## Main results

* `Checks.CubesAndDisks.isEquivalenceOver_of_isEquivalence`: equivalences out of isofibrations have
  inverses over the base.
* `Checks.CubesAndDisks.exists_isEquivalenceOver_littleCubes`: the equivalence of the two ∞-operads.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat ChainFactorization FurtherNotions

noncomputable section

namespace Checks.CubesAndDisks

/-- An equivalence of ∞-categories over a base, from an isofibration to an inner fibration, is an
equivalence over the base. -/
theorem isEquivalenceOver_of_isEquivalence {M N A : SSet.{u}} {r : M ⟶ A} {s : N ⟶ A} {F : M ⟶ N}
    (hF : IsEquivalence F) (hr : InfinityCat.IsIsofibration r) [InnerFibration s] (hs : F ≫ s = r) :
    IsEquivalenceOver r s F := by
  have := hF.1
  have := hr.2.2.1
  obtain ⟨G, H, K, hG, ⟨H₀, H₁, Hr, hH⟩, K₀, K₁, Ks, hK⟩ :=
    hF.exists_inverse_over_isofibration hr hs
  refine ⟨hs, G, hG, LanglandsSpectral.areNaturallyEquivalentOver_symm
    (areNaturallyEquivalentOver_of_transformation H H₀ H₁ ?_ hH),
      areNaturallyEquivalentOver_of_transformation K K₀ K₁ ?_ hK⟩
  · rw [Hr, Category.assoc, hG, hs]
  · rw [Ks, Category.assoc, hs, hG]

/-- **The ∞-operad of little disks is equivalent to that of little cubes**, over the nerve of
pointed finite sets. -/
theorem exists_isEquivalenceOver_littleCubes (n : ℕ) :
    ∃ e : OperadicNerve (SingleDisk.points (EuclideanSpace ℝ (Fin n))) SingleDisk.continuous_comp ⟶
        LittleCubesOperad.lift.{1} n,
      IsEquivalenceOver (OperadicNerve.proj _ _) (LittleCubesOperad.liftProj n) e := by
  have hD := isIsofibration_proj (SingleDisk.points (EuclideanSpace ℝ (Fin n)))
    SingleDisk.continuous_comp
  have := hD.1
  have := hD.2.2.1
  obtain ⟨G, -, K, hG, -, K₀, K₁, -, hK⟩ :=
    (isEquivalence_toDisks n).exists_inverse_over_isofibration (isIsofibration_proj _ _)
      (s := OperadicNerve.proj _ _) (operadicNerveMap_comp_proj (keepsDisjoint_id n) _)
  have hGe : IsEquivalence G := (isEquivalence_toDisks n).of_comp_right
    ((isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.symm ⟨K, K₀, K₁, hK⟩))
  have he := hGe.comp ((isEquivalence_toCubes n).comp
    (isEquivalence_of_isIso (SingleCube.liftIso n).inv))
  have := he.2.1
  have : InnerFibration (LittleCubesOperad.liftProj.{1} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  refine ⟨_, isEquivalenceOver_of_isEquivalence he hD ?_⟩
  rw [Category.assoc, Category.assoc, ← SingleCube.liftIso_hom_comp_proj, Iso.inv_hom_id_assoc,
    operadicNerveMap_comp_proj, hG]

end Checks.CubesAndDisks
