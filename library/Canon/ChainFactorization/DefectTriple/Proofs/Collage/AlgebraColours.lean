/-
Algebra colours times cubes among collars, after functors extended from the disks.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Assembly
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarsOfUnions

/-!
# Algebra colours times cubes in the collars

The product of left modules with cubes, read as tubes and collars, has an algebra part without
tubes.  After a family of functors extended from the disks it agrees with the product of algebra
colours with cubes, as cubes of one dimension more, followed by the collars of unions.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_algebraColours`: the agreement.
* `FieldTheoryResults.DefectTriple.exists_algebraCubes_collarsMerged`: a product of algebra colours with
  cubes with the agreement.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ} (h : d < n)
  {Λ : nerve ModuleFamily.{1} ⟶
    OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
  (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
  {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}
  (hP : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
    (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
      operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))

include hΛ hP in
/-- **After a family of functors extended from the disks, the algebra part of left modules times
cubes is that of algebra colours times cubes followed by the collars of unions.** -/
theorem areNaturallyEquivalentOver_algebraColours {V L : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q)
    (F : defectNerve d n ⊗ L ⟶ V) (hF : F ≫ q = fst _ _ ≫ defectProj d n)
    (hρ : ∀ (Y : DefectFamilies d n) (i : Fin Y.1) (l : L _⦋0⦌),
      IsCoCartesianEdge q (F.app _ ((edge (Fam.memberHom Y i), L.σ 0 l) :
        (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))
    (hμ : ∀ (a : CubeObj (d + 1)) (l : L _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (F.app _
        ((edge (singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
          ((mergeCollars h).app a)), L.σ 0 l) :
          (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))) :
    AreNaturallyEquivalentOver q ((nerveMap algebraInclusion ▷ _ ≫ P) ▷ L ≫ F)
      ((algebraCubes d Λ ≫ collarCubes h.le ≫ pieceUnionNerve d n) ▷ L ≫ F) := by
  subst hP
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have hD := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  let Y := (nerveMap algebraInclusion.{1} ▷ (cubeFamilies.{1} d : SSet.{1})) ≫
    (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d))
  let C₁ := operadicNerveMap (hC := CubeObj.continuous_comp (n := d + 1))
    (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    (keepsDisjoint_collarsOfCubes h) (continuous_collarsOfCubes_map h)
  have e₁ := (CatTransfer.areNaturallyEquivalentOver_symm hD
    (areNaturallyEquivalentOver_collarsOfCubes h Y (marked_algebraCubes hΛ))).whiskerRight_comp
      (q := q) F (fst _ L) (hF.trans (whiskerRight_fst _ _).symm)
  have e₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (algebraCubes d Λ ▷ L)
    (areNaturallyEquivalentOver_collarsMerged h hq F hF hρ hμ)
  have e : Y ≫ operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map ≫
      C₁ = algebraCubes d Λ ≫ (cubesAsNerve (d + 1)).hom ≫ C₁ := by
    simp [Y, algebraCubes]
  simp only [← comp_whiskerRight_assoc] at e₁ e₂
  rw [show Y ≫ operadicNerveMap _ _ ≫ C₁ = _ from e] at e₁
  simp only [Y, Category.assoc] at e₁
  exact CatTransfer.areNaturallyEquivalentOver_trans hq.isCoCartesianFibration e₁ e₂

include hΛ hP in
/-- **A product of algebra colours with cubes that is, for every family of functors extended from
the disks, the algebra part of left modules times cubes.** -/
theorem exists_algebraCubes_collarsMerged
    (hPp : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    {V : SSet.{1}} {q : V ⟶ NFin.{1}} (hq : InfinityCat.IsSymmetricMonoidal q) :
    ∃ Pr : nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
        (cubeFamilies.{1} (d + 1) : SSet.{1}),
      Pr ≫ cubeFamilies.proj.{1} (d + 1) = smashProj algebraEnvelope (cubeFamilies.proj.{1} d) ∧
      (∀ e e', IsCoCartesianEdge algebraEnvelope e →
        IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
        IsCoCartesianEdge (cubeFamilies.proj.{1} (d + 1)) (Pr.app (op ⦋1⦌) (e, e'))) ∧
      AreNaturallyEquivalentOver (cubeFamilies.proj.{1} (d + 1))
        (gridAlgebraModules ▷ (cubeFamilies.{1} d : SSet.{1}) ≫ Pr) (gridProduct d) ∧
      ∀ {L : SSet.{1}} (r : L ⟶ (FunTensor (defectProj d n) q : SSet.{1})),
        (∀ l, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q
          ((homVertexEquiv _ _).symm (r.app _ l).1)) →
        AreNaturallyEquivalentOver q ((nerveMap algebraInclusion.{1} ▷ _ ≫ P) ▷ L ≫
            MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) q).ι))
          (Pr ▷ L ≫ collarCubes h.le ▷ L ≫ pieceUnionNerve d n ▷ L ≫
            MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) q).ι)) := by
  have hM : ((Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d))) ≫
      OperadicNerve.proj _ _ = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d) := by
    rw [← hPp, hP]
    simp only [Category.assoc, operadicNerveMap_comp_proj]
  obtain ⟨h₁, h₂, h₃⟩ := algebraCubes_spec d hΛ hM
  refine ⟨algebraCubes d Λ, h₁, h₂, h₃ _ gridAlgebraModules_comp, fun {L} r hr => ?_⟩
  obtain ⟨hρ, hμ⟩ := isExtended_memberHom_and_mergeParts hq r hr
  have e := areNaturallyEquivalentOver_algebraColours h hΛ hP hq
    (MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) q).ι))
    (by simp [MonoidalClosed.uncurry_natural_left, HomologyTheories.uncurry_funTensor_ι_comp])
    hρ fun a l => hμ (isPlainSplit_collarsOfCubes h a)
      (Collar.isUnion_emb_inclCubes h.le (k := fun _ : Fin a.down => 1) _) l
  simpa only [comp_whiskerRight_assoc] using e

end FieldTheoryResults.DefectTriple

end
