/-
The equivalence with defect triples from the existence of centres.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.FreeActions
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.FreeObjects
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.AlgebraColours
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarMonoidal
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PieceUnionColimit
import Canon.ChainFactorization.DefectTriple.Proofs.ComparisonAssembly

/-!
# The equivalence with defect triples from centres

Algebras on disks with a marked subspace forget to algebras on tagged unions, which extend to
unions of pieces and are read on tubes and collars as actions.  This comparison agrees with both
restrictions and keeps free objects, so the equivalence with defect triples follows from the
existence of centres.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*,
Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.exists_equivalence_defectTriples_of_centres`
-/

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

/-- Split plain cubes are a symmetric monoidal map to tagged unions. -/
theorem isSymMonFunctor_splitPlainCubes (d n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj.{1} n) (taggedProj d n) (splitPlainCubes d n) := by
  refine isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve n) (isSymMonFunctor_operadicNerveMap
    (keepsDisjoint_splitPlainFunctor d n) (continuous_splitPlainFunctor_map d n) fun ι _ M => ?_)
  obtain ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
  exact ⟨S, _, isDisjointUnion_cubeObj M S e,
    TaggedCubes.isDisjointUnion_inclOf (M := fun i => (splitPlainFunctor d n).obj (M i))
      (S := (splitPlainFunctor d n).obj S) e (fun _ _ => rfl) fun _ _ => rfl⟩

/-- An action restricted along a product keeping coCartesian pairs. -/
theorem exists_restrictionToActions {d : ℕ} {X V : SSet.{1}} {p : X ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}
    {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ X}
    (hP : P ≫ p = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    (hPc : ∀ (e : (nerve ModuleFamily.{1}) _⦋1⦌) (e' : (cubeFamilies.{1} d : SSet.{1}) _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
        IsCoCartesianEdge p (P.app (op ⦋1⦌) (e, e'))) :
    ∃ EP : (FunTensor p q : SSet.{1}) ⟶
        (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}),
      EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι =
        (FunTensor p q).ι ≫ (MonoidalClosed.pre P).app V :=
  ⟨SectionKan.restrict (q := q) P hP fun _ hs _ e e' he he' => hs.2 _ (hPc e e' he he'),
    SectionKan.restrict_ι _ _ _⟩

/-- **The equivalence with defect triples, from centres.** -/
theorem exists_equivalence_defectTriples_of_centres {d n : ℕ} (h : d < n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    (hZ : ∀ B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌,
      ∃ Z : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌,
        IsCentre (cubeFamilies.proj.{1} d) C.proj B Z) :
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
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  obtain ⟨Λ, P, hΛ, hPeq, hP, hPc⟩ := exists_moduleCubesCollars (n := n) h
  obtain ⟨Pr, hPr, hPrc, hPrj, hagree⟩ := exists_algebraCubes_collarsMerged h hΛ hPeq hP hq
  obtain ⟨J, hJ, hJT⟩ := exists_extension_taggedPieces d n hC
  obtain ⟨EP, hEP⟩ := exists_restrictionToActions (q := C.proj) hP hPc
  refine exists_equivalence_defectTriples_of_comparison h C κ hC hZ Pr hPr hPrc hPrj
    fun rn rd rc G hrn hrd hrc hG hG' E hE => ?_
  obtain ⟨rF, hrF⟩ := exists_isRestrictionAlong (isSymMonFunctor_forgetTags d n) C.proj
  obtain ⟨rP, hrP⟩ := exists_isRestrictionAlong (isSymMonFunctor_splitPlainCubes d n) C.proj
  obtain ⟨rm, hrm⟩ := exists_isRestrictionAlong
    (isSymMonFunctor_comp (isSymMonFunctor_markedSlices h.le) (isSymMonFunctor_withoutTags d n))
    C.proj
  obtain ⟨hM, hA⟩ := areNaturallyEquivalent_comparison_colours h hC hΛ hPeq hP Pr hagree
    (fun F hm hF => isSymMonFunctor_collarCubes_pieceUnionNerve_comp h hq hm hF)
    (fun F _ hF => IsExtendedFrom.isColimitCocone_cubesCocone_pieceUnionNerve hq hF _)
    J hJ hJT hEP hrP hrm hrc hG hG' hE
  have e₁ : rF ≫ rm = rd := by
    rw [← cancel_mono (FunTensor (cubeFamilies.proj.{1} d) C.proj).ι, Category.assoc,
      show rm ≫ _ = _ from hrm, reassoc_of% (show rF ≫ _ = _ from hrF), ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Category.assoc, withoutTags_forgetTags, Category.comp_id]
    exact hrd.symm
  have e₂ : rF ≫ rP = rn := by
    rw [← cancel_mono (FunTensor (cubeFamilies.proj.{1} n) C.proj).ι, Category.assoc,
      show rP ≫ _ = _ from hrP, reassoc_of% (show rF ≫ _ = _ from hrF), ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, splitPlainCubes_forgetTags]
    exact hrn.symm
  refine ⟨rF ≫ J ≫ EP, ?_, ?_, fun Φ hΦ hω x => ?_⟩
  · rw [← e₁]
    simpa only [Category.assoc] using hM.comp_left rF
  · rw [← e₂]
    simpa only [Category.assoc] using hA.comp_left rF
  · exact exists_isUniversalArrow_comparison h hC hΛ hPeq hP J hJ hJT hrF hEP hrn hrd hrP _
      (by simpa only [Category.assoc] using hA)
      (fun f hf hfT x u hu m i hm hi e =>
        isUniversalArrow_colours_of_splitMarked h hq hΛ hPeq hP hEP f hf hfT u hu m i hm hi e)
      Φ hΦ hω x

end FieldTheoryResults.DefectTriple

end
