/-
The equivalence with defect triples from a comparison that keeps free objects.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.TripleEquivalence
import Canon.ChainFactorization.DefectTriple.Proofs.Assembly
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.PointUniqueness
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ActionFibration

/-!
# The equivalence with defect triples from a comparison

Given centres and, for a product of algebra colours with cubes and every choice of the
restrictions and of factorization homology, a map from algebras on disks with a marked subspace
to actions which agrees with the restrictions and keeps free objects, the equivalence with defect
triples follows: restriction along the product is additivity, actions are right fibred over
algebras and the core, and monadicity turns the comparison into an equivalence (Ayala, Francis
and Tanaka, Proposition 4.8; Lurie, *Higher algebra*, 4.7.3.16 and 5.1.2.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_equivalence_defectTriples_of_comparison`.
-/

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- **The equivalence with defect triples, from a comparison that keeps free objects.** -/
theorem exists_equivalence_defectTriples_of_comparison {d n : ℕ} (h : d < n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    (hZ : ∀ B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌,
      ∃ Z : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌,
        IsCentre (cubeFamilies.proj.{1} d) C.proj B Z)
    (Pr : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
      (cubeFamilies.{1} (d + 1) : SSet.{1}))
    (hPr : Pr ≫ cubeFamilies.proj.{1} (d + 1) =
      smashProj algebraEnvelope (cubeFamilies.proj.{1} d))
    (hPrc : ∀ e e', IsCoCartesianEdge algebraEnvelope e →
      IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
      IsCoCartesianEdge (cubeFamilies.proj.{1} (d + 1)) (Pr.app (op ⦋1⦌) (e, e')))
    (hPrj : AreNaturallyEquivalentOver (cubeFamilies.proj.{1} (d + 1))
      (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}) ≫ Pr) (gridProduct d))
    (hΨ : ∀ (rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
      (rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
      (rc : (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}))
      (G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1})),
      IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj (plainCubes d n) rn →
      IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
        (markedSlices h.le) rd →
      IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj n) C.proj (collarCubes h.le) rc →
      IsFactorizationHomology C.proj G → IsPointwiseChiralHomology C.proj G →
      ∀ E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) ⟶
        FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj,
      E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj).ι =
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj).ι ≫
          (MonoidalClosed.pre Pr).app C.total →
      ∃ Ψ : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
          (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1}),
        AreNaturallyEquivalent
          (Ψ ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj) rd ∧
        AreNaturallyEquivalent (Ψ ≫ restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj)
          (rn ≫ (G ≫ rc) ≫ E) ∧
        ∀ Φ : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
            pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj) ((G ≫ rc) ≫ E),
          Φ ≫ pairsForget (restrictToModuleColour _ C.proj) (restrictToAlgebraFamilies _ C.proj)
              ((G ≫ rc) ≫ E) = CartesianMonoidalCategory.lift rn rd →
          AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst _ ((G ≫ rc) ≫ E)) →
          ∀ x, ∃ (y : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) _⦋0⦌)
            (e : Edge x ((Φ ≫ pairsForget (restrictToModuleColour _ C.proj)
              (restrictToAlgebraFamilies _ C.proj) ((G ≫ rc) ≫ E)).app _ y)),
            IsUniversalArrow (Φ ≫ pairsForget _ _ ((G ≫ rc) ≫ E)) e ∧
              IsUniversalArrow (pairsForget _ _ ((G ≫ rc) ≫ E)) (d := Φ.app _ y) e) :
    IsSymmetricMonoidal (markedDiskOp.proj d n) ∧
    ∃ (rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
      (rd : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
      (rc : (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}))
      (G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}))
      (HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) :
          SSet.{1}) ⟶
        (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) :
          SSet.{1})),
      IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) C.proj (plainCubes d n) rn ∧
      IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) C.proj
        (markedSlices h.le) rd ∧
      IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj n) C.proj (collarCubes h.le) rc ∧
      IsFactorizationHomology C.proj G ∧
      IsPointwiseChiralHomology C.proj G ∧
      IsHigherHochschildCohomology C.proj d HC ∧
      ∃ Φ : (InfinityCat.core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) : SSet.{1}) ⟶
          SSet.comma ((InfinityCat.core (FunTensor (cubeFamilies.proj.{1} n) C.proj :
              SSet.{1})).ι ≫ G ≫ rc)
            (HC ≫ (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj :
              SSet.{1})).ι),
        IsEquivalence Φ ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ fst _ _ ≫
              (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})).ι)
            ((InfinityCat.core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rn) ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ snd _ _ ≫
              (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})).ι)
            ((InfinityCat.core (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1})).ι ≫ rd) := by
  have := C.isSymmetricMonoidal
  have := quasicategory_cubeFamilies.{1} d
  obtain ⟨E, hE, hEι⟩ := exists_isEquivalence_restrict_algebraCubes_of C.proj Pr hPr hPrc hPrj
    fun _ _ b b' hb hb' hbc hbc' h => by
      rcases d.eq_zero_or_pos with rfl | hd
      · exact areNaturallyEquivalentOver_of_point b b' hb hb' hbc hbc' h
      · exact areNaturallyEquivalentOver_of_grid_right hd b b' hb hb' hbc hbc' h
  refine exists_equivalence_defectTriples_of h C κ hC hZ
    (isRightFibration_restrictCore _ _ (isCoCartesianFibration_cubeFamilies d).1) hE
    (areNaturallyEquivalentOver_restrict_grid _ hPrj hEι)
    fun rn rd rc G hrn hrd hrc hG hG' => ?_
  obtain ⟨Ψ, hd, hA, hfree⟩ := hΨ rn rd rc G hrn hrd hrc hG hG' E hEι
  exact exists_equivalence_actionPairs h.le hrn hrd _ Ψ hd hA hfree

end FieldTheoryResults.DefectTriple

end
