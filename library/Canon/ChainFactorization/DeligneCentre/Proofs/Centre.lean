import Canon.ChainFactorization.DefectTriple.Proofs
import Canon.Lemmas.ChainFactorization.HochschildUnique

/-!
# Higher Hochschild cohomology from the centre alone

In a tensor-presentable symmetric monoidal ∞-category every algebra over the little cubes has a
centre, the values of which are the centralizers of the identity of the algebra.  So a functor is
higher Hochschild cohomology if and only if it has the structure of the centres; nothing has to be
asked of its values.

## Main results

* `ChainFactorization.isHigherHochschildCohomology_iff_isHomTerminal`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial SSet InfinityCat
  FactorizationHomology

namespace ChainFactorization

/-- **Higher Hochschild cohomology is the centre**, in a tensor-presentable ∞-category: it is given
by actions on the algebras, functorial in equivalences of algebras, that are final among all actions
on them.  The values of their algebras are then the centralizers of the identities (Lurie, *Higher
algebra*, 5.3.1.30). -/
theorem isHigherHochschildCohomology_iff_isHomTerminal {C : SymmetricMonoidalInfinityCategory.{1}}
    {κ : Cardinal.{0}} (hC : C.IsTensorPresentable κ) {d : ℕ}
    {HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) : SSet.{1})} :
    IsHigherHochschildCohomology C.proj d HC ↔
      ∃ S : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) ⟶
          (algebraModules (singleCubesProj.{1} d) C.proj : SSet.{1}),
        S ≫ algebraModules.module (singleCubesProj.{1} d) C.proj = littleCubesPart C.proj d ∧
          (∀ B, ∃ h : S.app _ B ∈ (fibre (algebraModules.module (singleCubesProj.{1} d) C.proj)
              ((littleCubesPart C.proj d).app _ B)).obj _,
            IsHomTerminal (fibre (algebraModules.module (singleCubesProj.{1} d) C.proj)
              ((littleCubesPart C.proj d).app _ B) : SSet.{1}) ⟨S.app _ B, h⟩) ∧
          AreNaturallyEquivalentOver C.proj
            (uncurry (S ≫ algebraModules.bifunctor _ C.proj ≫
              (pre (littleIntervalModules ▷ (singleCubes.{1} d : SSet.{1}))).app _))
            (uncurry (HC ≫ (InfinityCat.core _).ι ≫
              (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj).ι ≫
                (pre (((singleCubes.{1} 1).ι ⊗ₘ (singleCubes.{1} d).ι) ≫
                  FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app _)) := by
  obtain ⟨-, -, -, -, -, HC₀, -, -, -, -, -, h₀, -⟩ :=
    exists_equivalence_defectTriples_proved d (d + 1) d.lt_succ_self C κ hC
  exact h₀.iff_isHomTerminal

end ChainFactorization
