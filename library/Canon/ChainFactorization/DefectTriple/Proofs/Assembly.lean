/-
Defect algebras as triples, assembled from additivity, centres and pairs with actions.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.EndomorphismObjects
import Canon.ChainFactorization.DefectTriple.Proofs.FactorizationHomology
import Canon.ChainFactorization.DefectTriple.Proofs.GridCriterion
import Canon.ChainFactorization.MarkedCubes
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.ChainFactorization.HochschildCentres
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Restrictions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TripleAssembly
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# The assembly of the equivalence with defect triples

The statement of `ChainFactorization.exists_equivalence_defectTriples` follows from: centres of
the algebras over `d`-cubes, the right fibration of actions over pairs, additivity, and an
equivalence of algebras over disks with a marked subspace with pairs of an algebra over `n`-cubes
and an action of its collar algebra (Ayala, Francis and Tanaka, Proposition 4.8).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.gridAlgebraModules`: the intervals of a grid as families of algebra
  colours.
* `FieldTheoryResults.DefectTriple.exists_higherHochschild_triples`: the last conjuncts.
-/

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The intervals of a grid as families of algebra colours. -/
def gridAlgebraModules : nerve (CubeGrid.{1} 1) ⟶ nerve hasNoModulePoint.{1}.FullSubcategory :=
  nerveMap (hasNoModulePoint.lift gridModulesFunctor.{1} fun _ => rfl)

/-- The intervals of a grid land in the families of algebra colours. -/
theorem gridAlgebraModules_comp :
    gridAlgebraModules ≫ nerveMap algebraInclusion = gridModules.{1} :=
  rfl

variable {d n : ℕ} {V : SSet.{1}} (q : V ⟶ NFin.{1})

/-- The algebra part of an action on grids of intervals is that of its restriction to algebra
colours. -/
theorem restrictToAlgebraFamilies_pre_gridModules :
    restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q ≫
        (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
        (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V =
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
        (MonoidalClosed.pre (gridModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V := by
  have h : restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q ≫
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
        (MonoidalClosed.pre (nerveMap algebraInclusion ▷ (cubeFamilies.{1} d : SSet.{1}))).app V :=
    SectionKan.restrict_ι (q := q) _ _ _
  rw [← Category.assoc, h, Category.assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, ← comp_whiskerRight, gridAlgebraModules_comp]

variable [IsSymmetricMonoidal q]

/-- **Higher Hochschild cohomology and the equivalence with triples**, from centres that are
centralizers of identities, the right fibration of actions, additivity and the equivalence with
pairs with actions of the values of a functor `g`. -/
theorem exists_higherHochschild_triples {An M : SSet.{1}} [Quasicategory An]
    (hZ : ∀ B : (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) _⦋0⦌,
      ∃ Z : (algebraActions (cubeFamilies.proj.{1} d) q B : SSet.{1}) _⦋0⦌,
        IsCentre (cubeFamilies.proj.{1} d) q B Z)
    (hEnd : ∀ (B : (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) _⦋0⦌)
      {Z : (algebraActions (cubeFamilies.proj.{1} d) q B : SSet.{1}) _⦋0⦌},
      IsCentre (cubeFamilies.proj.{1} d) q B Z → ∀ X : (singleCubes.{1} d : SSet.{1}) _⦋0⦌,
        IsModuleCentralizer (singleCubesProj.{1} d) q
          ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ V).symm B.1) X
          (pointedModules.ι ≫ lift moduleOperad.ι
            (SSet.const ((singleCubes.{1} d).ι.app _ X)) ≫ (homVertexEquiv _ V).symm Z.1))
    (hR : InfinityCat.IsRightFibration (CartesianMonoidalCategory.lift
      (pullback.snd (restrictToModuleColour (cubeFamilies.proj.{1} d) q) (InfinityCat.core _).ι)
      (pullback.fst (restrictToModuleColour (cubeFamilies.proj.{1} d) q) (InfinityCat.core _).ι ≫
        restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)))
    {E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) q : SSet.{1}) ⟶
      FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q} (hE : IsEquivalence E)
    (hEgrid : AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry (E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q).ι ≫
        (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V))
      (MonoidalClosed.uncurry ((FunTensor (cubeFamilies.proj.{1} (d + 1)) q).ι ≫
        (MonoidalClosed.pre (gridProduct d)).app V)))
    (g : An ⟶ FunTensor (cubeFamilies.proj.{1} (d + 1)) q) {rn : M ⟶ An}
    {rd : M ⟶ (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1})}
    (Φ₀ : M ⟶ pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q) (g ≫ E))
    (hΦ₀ : IsEquivalence Φ₀) (hn : AreNaturallyEquivalent (Φ₀ ≫ pullback.snd _ _) rn)
    (hd : AreNaturallyEquivalent
      (Φ₀ ≫ pullback.fst _ _ ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) q) rd) :
    ∃ HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) : SSet.{1}) ⟶
        (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} (d + 1)) q : SSet.{1}) : SSet.{1}),
      IsHigherHochschildCohomology q d HC ∧
      ∃ Φ : (InfinityCat.core M : SSet.{1}) ⟶
          SSet.comma ((InfinityCat.core An).ι ≫ g) (HC ≫ (InfinityCat.core _).ι),
        IsEquivalence Φ ∧
          AreNaturallyEquivalentOver (toUnit An)
            (Φ ≫ SSet.comma.toProd _ _ ≫ fst _ _ ≫ (InfinityCat.core An).ι)
            ((InfinityCat.core M).ι ≫ rn) ∧
          AreNaturallyEquivalentOver
            (toUnit (FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}))
            (Φ ≫ SSet.comma.toProd _ _ ≫ snd _ _ ≫ (InfinityCat.core _).ι)
            ((InfinityCat.core M).ι ≫ rd) := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : InnerFibration q := hq.1
  let A₁ := FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q
  let X := nerve (CubeGrid.{1} 1) ⊗ (cubeFamilies.{1} d : SSet.{1})
  obtain ⟨σ, hσ, hfin, hσc⟩ := exists_final_section hZ
  obtain ⟨HC, hHC, hΦ⟩ := exists_isEquivalence_triples hE hR σ hσ hfin g Φ₀ hΦ₀ hn hd
  have hS : Subcomplex.range (σ ≫ pullback.fst _ _ ≫ (FunBitensor moduleEnvelope _ q).ι) ≤
      FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q := by
    rintro Δ _ ⟨x, rfl⟩
    exact ((σ ≫ pullback.fst _ _).app Δ x).2
  refine ⟨HC, isHigherHochschildCohomology_of_centres ‹_› _ hS ?_ hσc
    (fun B X => hEnd B.1 (hσc B).2 X.1)
    (FurtherTheory.areNaturallyEquivalentOver_cubesProduct_of_grid q d HC hS ?_), hΦ⟩
  · simp only [Category.assoc, ← restrictToModuleColour_ι]
    rw [pullback.condition_assoc, reassoc_of% hσ]
  · let m : (A₁ : SSet.{1}) ⟶ (ihom X).obj V :=
      A₁.ι ≫ (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app V
    have hm : m ≫ (ihom X).map q = SSet.const (homVertexEquiv X NFin.{1}
        ((gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1})) ≫
          smashProj algebraEnvelope (cubeFamilies.proj.{1} d))) := by
      simp only [m, Category.assoc]
      have hA : A₁.ι ≫ (ihom _).map q = SSet.const (homVertexEquiv _ NFin.{1}
          (smashProj algebraEnvelope (cubeFamilies.proj.{1} d))) :=
        ((congrArg (Subcomplex.homOfLE (inf_le_left : A₁ ≤ _) ≫ ·) (fibre_ι_comp _ _)).trans
          (comp_const _ _))
      rw [← NatTrans.naturality, reassoc_of% hA, const_comp]
      exact congrArg SSet.const ((homVertexEquiv X NFin.{1}).symm.injective
        (by rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]))
    have e := CatTransfer.areNaturallyEquivalentOver_trans hq
      (areNaturallyEquivalentOver_uncurry m _ hm hHC)
      (by
        have h := CatTransfer.areNaturallyEquivalentOver_comp_left
          (X ◁ (HC ≫ (InfinityCat.core _).ι)) hEgrid
        simp only [← MonoidalClosed.uncurry_natural_left] at h
        simpa only [m, Category.assoc] using h)
    simp only [m, A₁, X, Category.assoc, restrictToAlgebraFamilies_pre_gridModules] at e ⊢
    exact e

/-- **The statement of the equivalence with defect triples, from its inputs**: factorization
homology, the three restrictions and the conjuncts on the triples. -/
theorem exists_equivalence_defectTriples_of (h : d < n)
    (C : SymmetricMonoidalInfinityCategory.{1}) (κ : Cardinal.{0})
    (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    (hZ : ∀ B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌,
      ∃ Z : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌,
        IsCentre (cubeFamilies.proj.{1} d) C.proj B Z)
    (hR : InfinityCat.IsRightFibration (CartesianMonoidalCategory.lift
      (pullback.snd (restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj)
        (InfinityCat.core _).ι)
      (pullback.fst (restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj)
        (InfinityCat.core _).ι ≫ restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj)))
    {E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) ⟶
      FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj} (hE : IsEquivalence E)
    (hEgrid : AreNaturallyEquivalentOver C.proj
      (MonoidalClosed.uncurry
        (E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj).ι ≫
          (MonoidalClosed.pre (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}))).app _))
      (MonoidalClosed.uncurry ((FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj).ι ≫
        (MonoidalClosed.pre (gridProduct d)).app _)))
    (hΦ : ∀ (rn : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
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
      ∃ Φ₀ : (FunTensor (markedDiskOp.proj d n) C.proj : SSet.{1}) ⟶
          pullback (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj) ((G ≫ rc) ≫ E),
        IsEquivalence Φ₀ ∧ AreNaturallyEquivalent (Φ₀ ≫ pullback.snd _ _) rn ∧
          AreNaturallyEquivalent
            (Φ₀ ≫ pullback.fst _ _ ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj) rd) :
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
  refine ⟨isSymmetricMonoidal_markedDiskOp d n, ?_⟩
  have := C.isSymmetricMonoidal
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := C.proj)).1
  obtain ⟨rn, hrn⟩ := exists_isRestrictionAlong_plainCubes d n C.proj
  obtain ⟨rd, hrd⟩ := exists_isRestrictionAlong_markedSlices C.proj h.le
  obtain ⟨rc, hrc⟩ := exists_isRestrictionAlong_collarCubes C.proj h.le
  obtain ⟨G, hG, hG'⟩ := exists_isFactorizationHomology_isPointwiseChiralHomology n C κ hC
  obtain ⟨Φ₀, hΦ₀, hn, hd⟩ := hΦ rn rd rc G hrn hrd hrc hG hG'
  obtain ⟨HC, hHC, hΦ⟩ :=
    exists_higherHochschild_triples C.proj hZ (isModuleCentralizer_of_isCentre hC) hR hE hEgrid
      (G ≫ rc) Φ₀ hΦ₀ hn hd
  exact ⟨rn, rd, rc, G, HC, hrn, hrd, hrc, hG, hG', hHC, hΦ⟩

end FieldTheoryResults.DefectTriple

end
