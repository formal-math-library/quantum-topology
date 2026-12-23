import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LittleCubesModules

/-!
# Higher Hochschild cohomology through bifunctors

The left modules in the algebras over the little cubes are the bifunctors of ∞-operads from `LM` and
the little cubes.  So higher Hochschild cohomology is given by a family of such bifunctors.

## Main results

* `ChainFactorization.isHigherHochschildCohomology_iff`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-- An isomorphism over `B` identifies the terminal objects of the fibres. -/
theorem exists_isHomTerminal_fibre_iff {A A' B : SSet.{u}} (Φ : A ⟶ A') [IsIso Φ] {m : A' ⟶ B}
    {m' : A ⟶ B} (h : Φ ≫ m = m') (b : B _⦋0⦌) [Quasicategory (fibre m b : SSet.{u})] (x : A _⦋0⦌) :
    (∃ hx : x ∈ (fibre m' b).obj _, IsHomTerminal (fibre m' b : SSet.{u}) ⟨x, hx⟩) ↔
      ∃ hx : Φ.app _ x ∈ (fibre m b).obj _,
        IsHomTerminal (fibre m b : SSet.{u}) ⟨Φ.app _ x, hx⟩ := by
  obtain ⟨ψ, hψ, hi⟩ := exists_isIso_fibre_comp Φ h b
  subst h
  refine exists_congr fun hx => ?_
  have h : ψ.app (op ⦋0⦌) ⟨Φ.app _ x, hx⟩ = ⟨x, hx⟩ :=
    Subtype.ext ((mono_iff_injective (Φ.app (op ⦋0⦌))).1 inferInstance
      (congrArg (fun f => f.app (op ⦋0⦌) ⟨Φ.app _ x, hx⟩) hψ))
  rw [← h]
  exact (isEquivalence_of_isIso ψ).isHomTerminal_app_iff _

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- Higher Hochschild cohomology in terms of bifunctors of ∞-operads from `LM` and the little
cubes. -/
theorem isHigherHochschildCohomology_iff
    {HC : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})} :
    IsHigherHochschildCohomology q d HC ↔ IsSymmetricMonoidal q ∧
      ∃ S : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
          (moduleBifunctors (singleCubesProj.{u} d) q : SSet.{u}),
        S ≫ moduleBifunctors.module (singleCubesProj.{u} d) q = littleCubesPart q d ∧
        (∀ B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌,
          (∃ h : S.app _ B ∈ (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B)).obj _,
            IsHomTerminal (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S.app _ B, h⟩) ∧
          ∀ X : (underlying (singleCubesProj.{u} d) : SSet.{u}) _⦋0⦌,
            IsModuleCentralizer (singleCubesProj.{u} d) q
              ((homVertexEquiv _ V).symm ((littleCubesPart q d).app _ B)) X.1
              (pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫
                (homVertexEquiv _ V).symm (S.app _ B).1)) ∧
        AreNaturallyEquivalentOver q
          (MonoidalClosed.uncurry (S ≫ (moduleBifunctors _ q).ι ≫ (MonoidalClosed.pre
            (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V))
          (MonoidalClosed.uncurry (HC ≫ (core _).ι ≫
            (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
              (MonoidalClosed.pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
                FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V)) := by
  refine and_congr_right fun hq => ?_
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory (singleCubes.{u} d : SSet.{u}) := quasicategory_fullSubcomplex _
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor (singleCubesProj.{u} d) hq.1
  have hm := comp_module hι
  have hv : ∀ x : (algebraModules (singleCubesProj.{u} d) q : SSet.{u}) _⦋0⦌,
      (Φ.app (op ⦋0⦌) x).1 = (algebraModules.bifunctor _ q).app _ x := fun x =>
    congrArg (fun f => f.app (op ⦋0⦌) x) hι
  refine (Function.Surjective.exists (f := (· ≫ Φ)) fun S => ⟨S ≫ inv Φ, by simp⟩).trans
    (exists_congr fun S => ?_) |>.symm
  refine and_congr (by rw [Category.assoc, hm]) (and_congr (forall_congr' fun B => and_congr ?_
    (forall_congr' fun X => ?_)) ?_)
  · obtain ⟨-, -, -, hB, -⟩ := FieldTheoryResults.DefectTriple.exists_cubeModules_isEquivalence hq.1 B.1
    have : Quasicategory (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
      ((littleCubesPart q d).app _ B) : SSet.{u}) := hB
    exact (exists_isHomTerminal_fibre_iff Φ hm _ (S.app _ B)).symm
  · exact iff_of_eq (congrArg (fun z => IsModuleCentralizer (singleCubesProj.{u} d) q _ X.1
      (pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫ (homVertexEquiv _ V).symm z)) (hv _))
  · rw [Category.assoc, reassoc_of% hι]

end ChainFactorization

end
