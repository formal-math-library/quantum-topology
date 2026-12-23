/-
The comparison of algebras on marked disks with families of modules, on both colours.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarComparison
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CubesMerged
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.ExtensionFromTags
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.RestrictionEquivalence
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ActionFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.ModuleColourSlices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence

/-!
# The comparison on the colours

Algebras on tagged unions extend to unions of pieces with a marked subset; read on tubes and
collars they are families of modules and algebras.  On the colour of the module these are the
restrictions to the marked slices without tags, on the algebra colours the values on collars of
factorization homology of the restriction to the split plain cubes.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_comparison_colours`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ}

/-- Equivalent families of symmetric monoidal functors are equivalent as maps of two
variables. -/
theorem areNaturallyEquivalentOver_uncurry_funTensor {X L V : SSet.{1}} {p : X ⟶ NFin.{1}}
    {q : V ⟶ NFin.{1}} [InnerFibration q] {f g : L ⟶ (FunTensor p q : SSet.{1})}
    (e : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalentOver q (MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι))
      (MonoidalClosed.uncurry (g ≫ (FunTensor p q).ι)) :=
  areNaturallyEquivalentOver_uncurry (FunTensor p q).ι _
    ((congrArg (Subcomplex.homOfLE (inf_le_left : FunTensor p q ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) e

/-- Marked slices without tags are the unions of marked cubes. -/
theorem markedSlices_withoutTags_taggedPieces (h : d < n) :
    markedSlices h.le ≫ withoutTags d n ≫ taggedPieces d n =
      (cubesAsNerve d).hom ≫ operadicNerveMap
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (keepsDisjoint_sliceCubes h) (continuous_sliceCubes_map h) := by
  exact (Category.assoc _ _ _).trans (congrArg ((cubesAsNerve d).hom ≫ ·)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ taggedPieces d n) (operadicNerveMap_comp_map _ _ _ _)).trans
        (operadicNerveMap_comp_map _ _ _ _))))

/-- **An extension of algebras on tagged unions agrees with both colours**: read on tubes and
collars, it restricts to the marked slices without tags and, for a product `Pr` of algebra colours
with cubes, to factorization homology on collars of the split plain cubes. -/
theorem areNaturallyEquivalent_comparison_colours (h : d < n)
    {C : SymmetricMonoidalInfinityCategory.{1}}
    {κ : Cardinal.{0}} (hC : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ C)
    {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hPeq : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
    (hP : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    (Pr : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
      (cubeFamilies.{1} (d + 1) : SSet.{1}))
    (hagree : ∀ {L : SSet.{1}} (r : L ⟶ (FunTensor (defectProj d n) C.proj : SSet.{1})),
      (∀ l, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj
        ((homVertexEquiv _ _).symm (r.app _ l).1)) →
      AreNaturallyEquivalentOver C.proj
        ((nerveMap algebraInclusion.{1} ▷ _ ≫ P) ▷ L ≫
          MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) C.proj).ι))
        (Pr ▷ L ≫ collarCubes h.le ▷ L ≫ pieceUnionNerve d n ▷ L ≫
          MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) C.proj).ι)))
    (hmon : ∀ F : defectNerve d n ⟶ C.total, IsSymMonFunctor (defectProj d n) C.proj F →
      IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj F →
      IsSymMonFunctor (cubeFamilies.proj.{1} (d + 1)) C.proj
        (collarCubes h.le ≫ pieceUnionNerve d n ≫ F))
    (hcol : ∀ F : defectNerve d n ⟶ C.total, IsSymMonFunctor (defectProj d n) C.proj F →
      IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj F →
      ∃ (hh : (IsChiralHomology.cubesOver.{1} (collar h.le 1) : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying C.proj : SSet.{1})) (x : (underlying C.proj : SSet.{1}) _⦋0⦌),
        hh ≫ (underlying C.proj).ι = IsChiralHomology.cubesCocone (collar h.le 1) ≫
            (underlying (FrOp.proj n)).ι ≫ pieceUnionNerve d n ≫ F ∧
          x.1 = (pieceUnionNerve d n ≫ F).app _
            (FrOp.vertex (FrFam.single (Sum.inr (collar h.le 1)))) ∧
          IsColimitCocone hh x)
    (J : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (defectProj d n) C.proj : SSet.{1}))
    (hJ : ∀ x, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) C.proj
      ((homVertexEquiv _ _).symm (J.app _ x).1))
    (hJT : ∀ rT : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
        (FunTensor (taggedProj d n) C.proj : SSet.{1}),
      rT ≫ (FunTensor (taggedProj d n) C.proj).ι = (FunTensor (defectProj d n) C.proj).ι ≫
          (MonoidalClosed.pre (taggedPieces d n)).app _ →
      AreNaturallyEquivalent (J ≫ rT) (𝟙 _))
    {EP : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
      (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (defectProj d n) C.proj).ι ≫ (MonoidalClosed.pre P).app C.total)
    {rP : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1})}
    {rm : (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1})}
    {rc : (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1})}
    {G : (FunTensor (cubeFamilies.proj.{1} n) C.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) C.proj : SSet.{1})}
    (hrP : rP ≫ (FunTensor (cubeFamilies.proj.{1} n) C.proj).ι =
      (FunTensor (taggedProj d n) C.proj).ι ≫
        (MonoidalClosed.pre (splitPlainCubes d n)).app _)
    (hrm : rm ≫ (FunTensor (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (taggedProj d n) C.proj).ι ≫
        (MonoidalClosed.pre (markedSlices h.le ≫ withoutTags d n)).app _)
    (hrc : IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj n) C.proj
      (collarCubes h.le) rc)
    (hG : IsFactorizationHomology C.proj G) (hG' : IsPointwiseChiralHomology C.proj G)
    {E : (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj : SSet.{1}) ⟶
      FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj}
    (hE : E ≫ (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) C.proj).ι =
      (FunTensor (cubeFamilies.proj.{1} (d + 1)) C.proj).ι ≫
        (MonoidalClosed.pre Pr).app C.total) :
    AreNaturallyEquivalent
        ((J ≫ EP) ≫ restrictToModuleColour (cubeFamilies.proj.{1} d) C.proj) rm ∧
      AreNaturallyEquivalent
        ((J ≫ EP) ≫ restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) C.proj)
        (rP ≫ (G ≫ rc) ≫ E) := by
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have := hq
  let q : C.total ⟶ nerve FinPtd.{1} := C.proj
  have hin : InnerFibration C.proj := hq.isCoCartesianFibration.1
  have : InnerFibration q := hin
  have : Quasicategory C.total := quasicategory_of_innerFibration q
  let W := MonoidalClosed.uncurry (J ≫ (FunTensor (defectProj d n) C.proj).ι)
  have hWq : W ≫ C.proj = fst _ _ ≫ defectProj d n := by
    simp only [W, MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_funTensor_ι_comp,
      whiskerLeft_fst_assoc]
  have hWv : ∀ l, atVertex l ≫ W = (homVertexEquiv _ _).symm (J.app _ l).1 := fun l =>
    (homVertexEquiv_symm_eq_atVertex_comp J l).symm
  obtain ⟨hρ, hμ⟩ := isExtended_memberHom_and_mergeParts hq J hJ
  let rT : (FunTensor (defectProj d n) C.proj : SSet.{1}) ⟶
      (FunTensor (taggedProj d n) C.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_pre_le_funTensor (isSymMonFunctor_taggedPieces d n) C.proj)
  have eT : AreNaturallyEquivalentOver C.proj (taggedPieces d n ▷ _ ≫ W)
      (MonoidalClosed.uncurry (FunTensor (taggedProj d n) C.proj).ι) := by
    have e := areNaturallyEquivalentOver_uncurry_funTensor (hJT rT (Subcomplex.lift_ι _ _))
    rwa [Category.assoc, show rT ≫ _ = _ from Subcomplex.lift_ι _ _, ← Category.assoc,
      MonoidalClosed.uncurry_pre_app, Category.id_comp] at e
  refine ⟨?_, ?_⟩
  · refine areNaturallyEquivalent_of_uncurry (q := C.proj) (c := cubeFamilies.proj.{1} d)
      (P := IsSymMonFunctor (cubeFamilies.proj.{1} d) C.proj) ?_
    change AreNaturallyEquivalentOver C.proj
      (MonoidalClosed.uncurry ((((J ≫ EP) ≫ restrictToModuleColour _ _) ≫
        (FunTensor _ C.proj).ι)))
      (MonoidalClosed.uncurry (rm ≫ (FunTensor _ C.proj).ι))
    have h₁ := (areNaturallyEquivalentOver_moduleInclusion h hΛ (hPeq ▸ hP)).whiskerRight_comp
      (q := C.proj) W (fst _ _) (by rw [hWq, whiskerRight_fst])
    rw [← hPeq, ← markedSlices_withoutTags_taggedPieces h] at h₁
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left
      ((markedSlices h.le ≫ withoutTags d n) ▷ _) eT
    simp only [comp_whiskerRight, Category.assoc] at h₁ h₂
    have h₃ := CatTransfer.areNaturallyEquivalentOver_trans hq.isCoCartesianFibration h₁ h₂
    rw [Category.assoc, Category.assoc, restrictToModuleColour_ι, ← Category.assoc EP, hEP,
      Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Category.assoc J,
      MonoidalClosed.uncurry_pre_app, hrm, MonoidalClosed.uncurry_pre_app]
    simpa only [comp_whiskerRight, Category.assoc, W] using h₃
  · refine areNaturallyEquivalent_funBitensor ?_
    let F : FrOp.{1} n ⊗ (FunTensor (taggedProj d n) C.proj : SSet.{1}) ⟶ C.total :=
      pieceUnionNerve d n ▷ _ ≫ W
    have hF : F ≫ C.proj = fst _ _ ≫ FrOp.proj n := by
      simp only [F, Category.assoc, hWq, whiskerRight_fst_assoc, pieceUnionNerve_comp_proj]
    have hres : AreNaturallyEquivalentOver C.proj ((cubeFamilies n).ι ▷ _ ≫ F)
        (MonoidalClosed.uncurry (rP ≫ (FunTensor (cubeFamilies.proj.{1} n) C.proj).ι)) := by
      have h₁ := CatTransfer.areNaturallyEquivalentOver_symm hq.isCoCartesianFibration
        (areNaturallyEquivalentOver_cubesMerged hq W hWq hρ
          fun a l => hμ (isPlainSplit_splitPlain a) (Emb1.isUnion_inclCubes _) l)
      have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (splitPlainCubes d n ▷ _) eT
      simp only [comp_whiskerRight, Category.assoc] at h₁ h₂
      have h₃ := CatTransfer.areNaturallyEquivalentOver_trans hq.isCoCartesianFibration h₁ h₂
      rw [hrP, MonoidalClosed.uncurry_pre_app]
      simpa only [F, comp_whiskerRight, Category.assoc] using h₃
    have hFv : ∀ l, atVertex l ≫ F =
        pieceUnionNerve d n ≫ (homVertexEquiv _ _).symm (J.app _ l).1 := fun l => by
      rw [← hWv]
      rfl
    have hsym : ∀ l, IsSymMonFunctor (defectProj d n) C.proj
        ((homVertexEquiv _ _).symm (J.app _ l).1) := fun l =>
      (vertex_mem_fullSubcomplex_iff _).1 (J.app _ l).2.2
    have h₄ := areNaturallyEquivalentOver_collarCubes_factorizationHomology hq
      (isGood_straighten hq hC.2.2.1.1 hC.2.2.2) h.le hG hG' rP hF hres
      (fun l => by rw [hFv]; exact hmon _ (hsym l) (hJ l))
      (fun l => by rw [hFv]; exact hcol _ (hsym l) (hJ l))
    have h₅ := CatTransfer.areNaturallyEquivalentOver_trans hq.isCoCartesianFibration
      (hagree J hJ) (CatTransfer.areNaturallyEquivalentOver_comp_left (Pr ▷ _) h₄)
    have e₁ : (rP ≫ (G ≫ rc) ≫ E) ≫ (FunBitensor algebraEnvelope _ C.proj).ι =
        (((rP ≫ G) ≫ (FunTensor (FrOp.proj.{1} n) C.proj).ι) ≫
          (MonoidalClosed.pre (collarCubes h.le)).app _) ≫ (MonoidalClosed.pre Pr).app _ := by
      simp only [Category.assoc, hE, reassoc_of% (show rc ≫ _ = _ from hrc)]
    rw [Category.assoc, Category.assoc, restrictToAlgebraFamilies_ι, ← Category.assoc EP, hEP,
      Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Category.assoc J,
      MonoidalClosed.uncurry_pre_app, e₁, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_pre_app]
    exact h₅

end FieldTheoryResults.DefectTriple

end
