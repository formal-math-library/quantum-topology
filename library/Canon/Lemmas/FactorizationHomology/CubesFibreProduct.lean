import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Unions of cubes and the envelope of the little cubes as a fibre product

The symmetric monoidal envelope of an ∞-operad is the fibre product of the ∞-operad with the active
arrows of pointed finite sets, over the sources of the arrows: `SSet.symmetricMonoidalEnvelope`,
written out below.  For the little cubes it is equivalent, over the targets of the arrows, to the
families of unions of cubes.

## Main results

* `FactorizationHomology.exists_isEquivalenceOver_cubeFamilies`: the equivalence with the families
  of unions of cubes inside the framed manifolds.
* `ChainFactorization.exists_isEquivalenceOver_cubesAsNerve`: followed by `cubesAsNerve` it is an
  equivalence with the operadic nerve of unions of cubes.
* `ChainFactorization.exists_isEquivalenceOver_cubeUnionsEnvelope`: the second equivalence alone.
-/

universe u

open CategoryTheory InfinityCat FactorizationHomology Limits SSet

noncomputable section

namespace InfinityCat

/-- A trivial fibration onto the total space of an isofibration is an equivalence over its base. -/
theorem isEquivalenceOver_of_rlp {X Y S : SSet.{u}} {F : X ⟶ Y} {s : Y ⟶ S}
    (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F) (hs : IsIsofibration s) :
    IsEquivalenceOver (F ≫ s) s F := by
  have := hs.1
  have := hs.2.2.1
  exact Checks.CubesAndDisks.isEquivalenceOver_of_isEquivalence (FurtherNotions.isEquivalence_of_rlp hF)
    (LanglandsTheory.isIsofibration_comp (FurtherNotions.isIsofibration_of_rlp hF) hs) rfl

end InfinityCat

/-- **The families of unions of cubes are the symmetric monoidal envelope of the little cubes**, the
fibre product of the little cubes with the active arrows of pointed finite sets. -/
theorem FactorizationHomology.exists_isEquivalenceOver_cubeFamilies (n : ℕ) :
    ∃ Φ : pullback (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)
        ((activeArrowCategory (𝟙 finPointedNerve)).ι ≫ evalArrow _ 0) ⟶ cubeFamilies.{1} n,
      IsEquivalenceOver (pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1)
        ((cubeEnvelope.{1} n).2 ≫ nfinIso.hom) Φ := by
  have : Quasicategory finPointedNerve.{1} := inferInstance
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have h : Checks.CubeEnvelope.comparison n ≫ (cubeEnvelope n).2 ≫ nfinIso.hom =
      pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1 := Checks.CubeEnvelope.comparison_proj n
  exact ⟨_, h ▸ isEquivalenceOver_of_rlp (Checks.CubeEnvelope.rlp_comparison n)
    (LanglandsTheory.isIsofibration_comp (isIsofibration_of_isCoCartesianFibration
      (isCoCartesianFibration_cubeFamilies n))
        (FurtherNotions.isIsofibration_of_rlp (MorphismProperty.rlp_of_isIso _ _)))⟩

/-- **The operadic nerve of unions of cubes is the symmetric monoidal envelope of the little
cubes**, the fibre product of the little cubes with the active arrows of pointed finite sets.  There
is an equivalence of the fibre product with the families of unions of cubes, and followed by the
isomorphism `cubesAsNerve n` it is an equivalence with the operadic nerve. -/
theorem ChainFactorization.exists_isEquivalenceOver_cubesAsNerve (n : ℕ) :
    ∃ Φ : pullback (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)
        ((activeArrowCategory (𝟙 finPointedNerve)).ι ≫ evalArrow _ 0) ⟶ (cubeEnvelope.{1} n).1,
      IsEquivalenceOver (pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1)
          ((cubeEnvelope.{1} n).2 ≫ nfinIso.hom) Φ ∧
        IsEquivalenceOver (pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1)
          ((cubeUnionsEnvelope n).2 ≫ nfinIso.hom) (Φ ≫ (cubesAsNerve n).toIso.hom) := by
  have : Quasicategory finPointedNerve.{1} := inferInstance
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  obtain ⟨e, he, h'⟩ : ∃ e : (cubeEnvelope.{1} n).1 ≅ (cubeUnionsEnvelope n).1,
      e.hom ≫ (cubeUnionsEnvelope n).2 = (cubeEnvelope n).2 ∧ (cubesAsNerve n).toIso = e :=
    ⟨(cubesAsNerve n).toIso, (cubesAsNerve n).hom_comp, rfl⟩
  have h : Checks.CubeEnvelope.comparison n ≫ (cubeEnvelope n).2 ≫ nfinIso.hom =
      pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1 := Checks.CubeEnvelope.comparison_proj n
  have h₂ : (Checks.CubeEnvelope.comparison n ≫ e.hom) ≫ (cubeUnionsEnvelope n).2 ≫ nfinIso.hom =
      pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1 := by
    rw [Category.assoc, reassoc_of% he]
    exact h
  refine ⟨Checks.CubeEnvelope.comparison n, h ▸ isEquivalenceOver_of_rlp
    (Checks.CubeEnvelope.rlp_comparison n) (LanglandsTheory.isIsofibration_comp
      (isIsofibration_of_isCoCartesianFibration (isCoCartesianFibration_cubeFamilies n))
        (FurtherNotions.isIsofibration_of_rlp (MorphismProperty.rlp_of_isIso _ _))), ?_⟩
  rw [h']
  exact h₂ ▸ isEquivalenceOver_of_rlp (MorphismProperty.comp_mem _ _ _
    (Checks.CubeEnvelope.rlp_comparison n) (MorphismProperty.rlp_of_isIso _ e.hom))
      (LanglandsTheory.isIsofibration_comp (Checks.CubesAndDisks.isIsofibration_proj _ _)
        (FurtherNotions.isIsofibration_of_rlp (MorphismProperty.rlp_of_isIso _ _)))

/-- **The operadic nerve of unions of cubes is the symmetric monoidal envelope of the little
cubes**, by `exists_isEquivalenceOver_cubesAsNerve`. -/
theorem ChainFactorization.exists_isEquivalenceOver_cubeUnionsEnvelope (n : ℕ) :
    ∃ Φ : pullback (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)
        ((activeArrowCategory (𝟙 finPointedNerve)).ι ≫ evalArrow _ 0) ⟶ (cubeUnionsEnvelope n).1,
      IsEquivalenceOver (pullback.snd _ _ ≫ Subcomplex.ι _ ≫ evalArrow _ 1)
        ((cubeUnionsEnvelope n).2 ≫ nfinIso.hom) Φ :=
  let ⟨_, _, h⟩ := exists_isEquivalenceOver_cubesAsNerve n
  ⟨_, h⟩
