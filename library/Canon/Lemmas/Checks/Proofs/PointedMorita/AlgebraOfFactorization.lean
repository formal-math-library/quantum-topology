import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.Restriction
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationAlgebras

/-!
# Algebras over the little cubes on families of unions of cubes

Every algebra over the little `n`-cubes in a good symmetric monoidal infinity-category extends to a
symmetric monoidal functor on the families of unions of cubes.

## Main results

* `Checks.PointedMorita.exists_symMonFunctor_of_littleCubes`
-/

universe u w

open CategoryTheory MonoidalCategory Opposite Simplicial InfinityCat
open FactorizationHomology FactorizationHomology.Iterated FactorizationHomology.CubeCollage
open FieldTheoryResults.DefectTriple

noncomputable section

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace Checks.PointedMorita

variable {n : ℕ}

/-- The identity is a symmetric monoidal functor. -/
theorem isSymMonFunctor_id {V : SSet.{w}} (q : V ⟶ NFin.{w}) : IsSymMonFunctor q q (𝟙 V) :=
  ⟨Category.id_comp _, fun _ h => h⟩

/-- An algebra over the little cubes extends to a symmetric monoidal functor on the families of
unions of cubes. -/
theorem exists_symMonFunctor_of_littleCubes {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsGood q) {𝔞 : LittleCubesOperad.lift.{u + 1} n ⟶ V}
    (h𝔞 : IsOperadMap (LittleCubesOperad.liftProj n) q 𝔞) :
    ∃ 𝔸, IsSymMonFunctor (cubeFamilies.proj n) q 𝔸 ∧
      AreNaturallyEquivalentOver q (littleToFamilies n ≫ 𝔸) 𝔞 := by
  have := hq.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have : ∀ d, IsIso ((littleToPart n).app d) := fun d =>
    (isIso_iff_bijective _).2 (littleToPart_app_bijective d)
  have : IsIso (littleToPart n) := NatIso.isIso_of_isIso_app _
  let φ : LittleCubesOperad.lift.{u + 1} n ≅
      SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) :=
    SSet.uliftFunctor.{u + 1, 0}.mapIso (asIso (littleToPart n))
  have hφ : φ.hom ≫ cubesToFamilies n ≫ cubeFamilies.proj n = LittleCubesOperad.liftProj n :=
    littleToSingles_proj
  obtain ⟨F, hF, hr⟩ := exists_isChiralHomologyFunctor_of_map hq (φ.inv ≫ 𝔞)
    (by rw [Category.assoc, h𝔞.1, ← hφ, Iso.inv_hom_id_assoc, cubesToFamilies_proj])
    (fun he => by
      refine (h𝔞.2 _ ((ComplementaryLemmas.EnAlgebra.isInertEdgeOver_liftProj_iff _).2 ?_)).2
      have h := isInertEdge_proj_of_singleCubes ((toSingleCubes.{u + 1} n).app _
        (Rectification.upSimplex (projEdge n he))) (isCoCartesianEdge_cubesToFamilies_partProj
          (isSymMonFunctor_id (cubeFamilies.proj.{u + 1} n)) he (projEdge n he) rfl)
      rw [← hφ]
      exact (congrArg (fun ψ : SSet.uliftFunctor.{u + 1, 0}.obj (cubesPart n : SSet.{0}) ⟶
        NFin.{u + 1} => NFin.IsInertEdge (ψ.app _ (Rectification.upSimplex (projEdge n he))))
          (φ.inv_hom_id_assoc (cubesToFamilies n ≫ cubeFamilies.proj n))).mpr h)
  refine ⟨(cubeFamilies n).ι ≫ F, (isSymMonFunctor_and_isChiralHomologyFunctor_iff.1 hF).2.2.1, ?_⟩
  have h := hr.precomp_of_quasicategory φ.hom
  rw [Iso.hom_inv_id_assoc] at h
  exact h

end Checks.PointedMorita
