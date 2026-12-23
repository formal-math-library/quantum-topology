import Canon.ChainFactorization.DefectTriple.Proofs.CentresAssembly
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.Centres
import Canon.ChainFactorization.DefectTriple.Statements

/-!
# Algebras over `Disk^fr_{d⊂n}` as triples: proof

The equivalence with defect triples, from the existence of centres.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FactorizationHomology

namespace ChainFactorization

/-- Algebras on disks with a marked subspace are triples `(A, B, α)`.

Route: the higher Deligne conjecture (Lurie, *Higher algebra*, 5.3.1.14) is
`FieldTheoryResults.DefectTriple.exists_isCentre` with
`FieldTheoryResults.DefectTriple.exists_higherHochschild_triples`;
additivity (5.1.2.2) is `FieldTheoryResults.DefectTriple.exists_isEquivalence_restrict_algebraCubes_of`.
Departure: instead of the filtration by marked components and Francis's equivalence of modules
with modules over the factorization homology of the sphere, algebras are compared with pairs of an
algebra and an action of its collar algebra, both monadic over pairs of algebras:
`FieldTheoryResults.DefectTriple.exists_equivalence_actionPairs`. -/
theorem exists_equivalence_defectTriples_proved (d n : ℕ) (h : d < n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C) :
    IsSymmetricMonoidal (markedDiskOp.proj d n) ∧
    ∃ (rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
      (rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
      (rc : (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}))
      (G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}))
      (HC : (core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) : SSet.{1}) ⟶
        (core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) : SSet.{1})),
      IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj (plainCubes d n) rn ∧
      IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
        (markedSlices h.le) rd ∧
      IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj n) C.proj (collarCubes h.le) rc ∧
      IsFactorizationHomology C.proj G ∧
      FieldTheoryResults.DefectTriple.IsPointwiseChiralHomology C.proj G ∧
      IsHigherHochschildCohomology C.proj d HC ∧
      ∃ Φ : (core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) : SSet.{1}) ⟶
          SSet.comma ((core (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})).ι ≫ G ≫ rc)
            (HC ≫ (core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1})).ι),
        IsEquivalence Φ ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ fst _ _ ≫
              (core (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})).ι)
            ((core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rn) ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ snd _ _ ≫
              (core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})).ι)
            ((core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rd) :=
  FieldTheoryResults.DefectTriple.exists_equivalence_defectTriples_of_centres h C κ hC
    (FieldTheoryResults.DefectTriple.exists_isCentre d hC)

end ChainFactorization
