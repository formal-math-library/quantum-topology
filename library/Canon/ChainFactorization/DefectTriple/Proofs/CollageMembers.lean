/-
Members of an extension from cubes with a parameter.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Parametrised
import Canon.ChainFactorization.DefectTriple.Proofs.CollageExtension
import Canon.ChainFactorization.DefectTriple.Proofs.CollageSections

/-!
# Members of an extension with a parameter

At every parameter an extension from the cubes that inverts their projections is symmetric
monoidal on the families of pieces and sends the edge from a number of cubes to its family to a
coCartesian edge.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main results

* `FieldTheoryResults.DefectTriple.exists_section_atVertex`: the section of a member.
* `FieldTheoryResults.DefectTriple.isSymMonFunctor_atVertex`: a member is symmetric monoidal.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_forgetEdge`: it inverts the forgetting of sides.
* `FieldTheoryResults.DefectTriple.exists_isChiralHomologyFunctor_atVertex`: it is chiral homology.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma NerveSection coherentEdge)
open Canon.RelativeExtension
open FactorizationHomology FactorizationHomology.CubeCollage

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {C V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {Φ : PartialSection ((fst _ C ≫ collageBase.{u} n) ≫ toSegalNerve)
    (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True}
  (hΦc : ∀ z : (collage.{u} n ⊗ C) _⦋0⦌, ¬ prodVertices IsCubesPoint C z → ∀ (a : SegalGamma)
    (h : vertexObj ((fst _ C ≫ collageBase.{u} n) ≫ toSegalNerve) z ⟶ a),
    IsColimitCylinder (sliceCocone _ (P := prodVertices IsCubesPoint C) Φ z h)
      (vertexValue _ Φ z h))
  {g : collage.{u} n ⊗ C ⟶ elements q}
  (hgq : (g ≫ elementsToTotal q) ≫ q = fst _ C ≫ collageBase n)
  (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
    (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))
  (hq : InfinityCat.IsSymmetricMonoidal q) (c : C _⦋0⦌)

include hgq in
/-- A member of an extension lies over finite pointed sets as the collage does. -/
theorem member_base : (atVertex c ≫ g) ≫ elementsBase q = collageBase.{u} n := by
  have h : g ≫ elementsBase q = fst _ C ≫ collageBase n :=
    (congrArg (g ≫ ·) elementsToTotal_comp).symm.trans ((Category.assoc _ _ _).symm.trans hgq)
  rw [Category.assoc, h]
  exact atVertex_fst_comp c

include hΦc hg hq in
/-- The section of a member is equivalent to one with colimit cocones at every family. -/
theorem exists_section_atVertex :
    ∃ Ψ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) (symmetricMonoidal hq).diagram
      fun {_} _ ↦ True,
      (∀ (X : FrFam.{0} n) (a : SegalGamma)
        (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ a),
        IsColimitCylinder (sliceCocone _ (P := IsCubesPoint) Ψ (familyPoint X) h)
          (vertexValue _ Ψ (familyPoint X) h)) ∧
      (sectionOfLift (toGamma n).toNerve (atVertex c ≫ g) (member_base hgq c)).IsEquivalentTo
        Ψ.toNerveSection.app ∧
      Ψ.toNerveSection.IsEquivalentTo
        (sectionOfLift (toGamma n).toNerve (atVertex c ≫ g) (member_base hgq c)).app := by
  have hG : ∀ i, Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have : Mono (atVertex (X := collage.{u} n) c) := SplitMono.mono ⟨fst _ C, lift_fst _ _⟩
  obtain ⟨Ψ, hΨ, hΨc⟩ := InfinityCat.DiskKanExtension.exists_restrictedSection
    (π := fst _ C ≫ collageBase.{u} n) (atVertex c) (atVertex_fst_comp c)
    (prodVertices_atVertex (P := IsCubesPoint) c)
    (fun x ↦ rightAnodyne_sliceRestrict_atVertex c x) hq Φ
  refine ⟨Ψ, fun X a h ↦ hΨc (familyPoint X)
    (hΦc _ (not_isCubesPoint_familyPoint X)) a h, ?_⟩
  have e : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (sectionMap (sectionOfLift (toGamma n).toNerve (atVertex c ≫ g) (member_base hgq c)))
      (sectionMap (Canon.RelativeExtension.PartialSection.toNerveSection
        (p₀ := (toGamma n).toNerve) Ψ)) := by
    refine (congrArg₂ (AreNaturallyEquivalentOver (relativeNerveBase (straighten q)))
      ((sectionMap_sectionOfLift _ _ (member_base hgq c)).trans (Category.assoc _ _ _))
      ((sectionMap_toNerveSection _).trans hΨ)).mpr ?_
    exact hg.precomp_of_quasicategory (atVertex c)
  exact ⟨(isEquivalentTo_iff_areNaturallyEquivalentOver _ _).2 e,
    (isEquivalentTo_iff_areNaturallyEquivalentOver _ _).2 e.symm_of_nerve⟩

include hΦc hg hgq hq in
/-- A member that sends the projections of numbers of cubes to coCartesian edges is symmetric
monoidal on the families of pieces. -/
theorem isSymMonFunctor_atVertex
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      IsCoCartesianEdge q ((atVertex c ≫ g ≫ elementsToTotal q).app _
        (upSimplex (projEdge n he).1))) :
    IsSymMonFunctor (FrOp.proj n) q (upOfFrOp n ≫ atVertex c ≫ g ≫ elementsToTotal q) ∧
      IsSymMonFunctor (cubeFamilies.proj n) q
        ((cubeFamilies n).ι ≫ upOfFrOp n ≫ atVertex c ≫ g ≫ elementsToTotal q) := by
  obtain ⟨Ψ, hc, h₁, h₂⟩ := exists_section_atVertex hΦc hgq hg hq c
  have hS := (symmetricMonoidal hq).isQuasicategory
  have hF : (upOfFrOp n ≫ (atVertex c ≫ g) ≫ elementsToTotal q) ≫ q = FrOp.proj.{u + 1} n := by
    have h : ((atVertex c ≫ g) ≫ elementsToTotal q) ≫ q = upToFrOp n ≫ FrOp.proj n := by
      rw [Category.assoc _ g, Category.assoc, hgq, atVertex_fst_comp, upToFrOp_proj_collageBase]
    rw [Category.assoc, h, ← Category.assoc, upOfFrOp_upToFrOp, Category.id_comp]
  have := isSymMonFunctor_of_isEquivalentTo hq hc (fun he ↦ h₂.isEquivalenceEdge_app hS _
    ((isEquivalenceEdge_sectionOfLift_iff hq (member_base hgq c) _).2
      ((congrArg (fun k : collage.{u} n ⟶ V ↦ IsCoCartesianEdge q (k.app _ _))
        (Category.assoc _ _ _)).mpr (hp he)))) (member_base hgq c) h₁ hF
  rw [Category.assoc _ g] at this
  exact this

include hΦc hg hgq hq in
/-- A member sends the edge from a number of cubes to its family to a coCartesian edge. -/
theorem isCoCartesianEdge_forgetEdge {v : (CubeCollage.nerve n) _⦋0⦌} (hv : IsCubesVertex v) :
    IsCoCartesianEdge q ((atVertex c ≫ g ≫ elementsToTotal q).app _
      (upSimplex (forgetEdge v))) := by
  obtain ⟨Ψ, hc, h₁, -⟩ := exists_section_atVertex hΦc hgq hg hq c
  have hS := (symmetricMonoidal hq).isQuasicategory
  have h := (isEquivalenceEdge_sectionOfLift_iff hq (member_base hgq c) _).1
    (h₁.isEquivalenceEdge_app hS _ (isEquivalenceEdge_forgetEdge hS hc hv))
  rwa [Category.assoc] at h

include hΦc hg hgq hq in
/-- A member is equivalent to its restriction to the families of pieces read on the collage. -/
theorem areNaturallyEquivalentOver_atVertex_upToFrOp :
    AreNaturallyEquivalentOver q (atVertex c ≫ g ≫ elementsToTotal q)
      (upToFrOp n ≫ upOfFrOp n ≫ atVertex c ≫ g ≫ elementsToTotal q) := by
  have h := areNaturallyEquivalentOver_upToFrOp hq (member_base hgq c) fun v hv ↦
    (congrArg (fun k : collage.{u} n ⟶ V ↦ IsCoCartesianEdge q (k.app _ _))
      (Category.assoc _ _ _)).mpr (isCoCartesianEdge_forgetEdge hΦc hgq hg hq c hv)
  rw [Category.assoc] at h
  exact h

include hΦc hg hgq hq in
/-- A member that sends the projections of numbers of cubes to coCartesian edges is topological
chiral homology of its restriction to the unions of cubes. -/
theorem exists_isChiralHomologyFunctor_atVertex
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      IsCoCartesianEdge q ((atVertex c ≫ g ≫ elementsToTotal q).app _
        (upSimplex (projEdge n he).1))) :
    ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
      F₁ ≫ (underlying q).ι =
          (underlying (FrOp.proj n)).ι ≫ upOfFrOp n ≫ atVertex c ≫ g ≫ elementsToTotal q ∧
        IsChiralHomologyFunctor q
          ((cubeFamilies n).ι ≫ upOfFrOp n ≫ atVertex c ≫ g ≫ elementsToTotal q) F₁ := by
  have hQ := (symmetricMonoidal hq).isQuasicategory
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨hF, hFc⟩ := isSymMonFunctor_atVertex hΦc hgq hg hq c hp
  obtain ⟨Ψ, hc, h₁, -⟩ := exists_section_atVertex hΦc hgq hg hq c
  rw [← Category.assoc (atVertex c) g (elementsToTotal q)] at hF hFc ⊢
  have hfwd : AreNaturallyEquivalentOver q
      (upToFrOp n ≫ upOfFrOp n ≫ (atVertex c ≫ g) ≫ elementsToTotal q)
      ((atVertex c ≫ g) ≫ elementsToTotal q) := by
    rw [Category.assoc (atVertex c) g]
    exact (areNaturallyEquivalentOver_atVertex_upToFrOp hΦc hgq hg hq c).symm_of_nerve
  have hσ : (sectionOfLift (toGamma n).toNerve
      (upToFrOp n ≫ upOfFrOp n ≫ (atVertex c ≫ g))
      (Canon.lift_comp_base hF (by simp only [Category.assoc]) upToFrOp_proj)).IsEquivalentTo
        Ψ.toNerveSection.app := by
    refine NerveSection.IsEquivalentTo.trans (fun i => hQ i) ?_ h₁
    refine (isEquivalentTo_sectionOfLift_iff hq _ (member_base hgq c)).2 ?_
    simp only [Category.assoc] at hfwd ⊢
    exact hfwd
  refine (isSymMonFunctor_and_isChiralHomologyFunctor_iff.2 ⟨hq, hF, hFc, fun G =>
    (isColimitCocone_cubesCocone_iff_sectionOfLift hq hF (Category.assoc _ _ _) G).2 ?_⟩).2
  have : Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj (SegalGamma.mk 1)) :=
    hQ (SegalGamma.mk 1)
  exact (isColimitCylinder_sliceCocone_iff_of_isEquivalentTo (c := SegalGamma.mk 1) hσ _).2
    ((PartialSection.ofSection_of_toNerveSection Ψ).symm ▸
      hc (FrFam.single (Sum.inr G)) _ _)

end FieldTheoryResults.DefectTriple
