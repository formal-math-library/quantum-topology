import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CubeCurrying
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SmallCurrying
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitFinal

/-!
# Centres from final pointed actions on the slices

An algebra has a centre when the pointed actions on the slices under the single cubes have final
members that pull back to final ones along inert edges: these glue to a final pointed action on
arrows, which restricts to the constant arrows and gives a final action on split families.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isCentre_of_finalSlices`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (classSections cells cellsMap vertexMap)

/-- **A centre from final pointed actions on the slices.** -/
theorem exists_isCentre_of_finalSlices (n : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌)
    (z : ∀ σ : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}),
      (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} n).ι ≫
          smashProj smallEnvelope (cubeFamilies.proj.{u} n)) q
        (nerveEquiv.symm smallModule.{u}) ((singleCubes.{u} n).ι ≫ (homVertexEquiv _ V).symm B.1)
        (altSlice.forget (σ ≫ 𝟙 _))
        (IsPointedAction q (inertOver (cubeFamilies.proj.{u} n)
          (altSlice.forget (σ ≫ 𝟙 _) ≫ (singleCubes.{u} n).ι)) Set.univ) : SSet.{u}) _⦋0⦌)
    (hz : ∀ σ, IsStronglyFinal (z σ))
    (hpull : ∀ τ : (Δ[1] : SSet.{u}) ⟶ (singleCubes.{u} n : SSet.{u}),
      IsCoCartesianEdge (cubeFamilies.proj.{u} n)
        (SSet.yonedaEquiv (τ ≫ (singleCubes.{u} n).ι)) →
      ∀ r : cells (𝟙 _) (vertexMap 1 ≫ τ) ⟶ cells (𝟙 _) τ,
      r ≫ cellsMap (𝟙 _) (vertexMap 1) rfl = 𝟙 _ →
      ∀ w : (classSections (nerve SmallFamily.{u} ◁ (singleCubes.{u} n).ι ≫
          smashProj smallEnvelope (cubeFamilies.proj.{u} n)) q
          (nerveEquiv.symm smallModule.{u})
          ((singleCubes.{u} n).ι ≫ (homVertexEquiv _ V).symm B.1)
          (altSlice.forget ((vertexMap 1 ≫ τ) ≫ 𝟙 _))
          (IsPointedAction q (inertOver (cubeFamilies.proj.{u} n)
            (altSlice.forget ((vertexMap 1 ≫ τ) ≫ 𝟙 _) ≫ (singleCubes.{u} n).ι)) Set.univ) :
            SSet.{u}) _⦋0⦌,
        lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
          nerve SmallFamily.{u} ◁ (r ≫ cellsMap (𝟙 _) (vertexMap 0) rfl) ≫
            lift (𝟙 _) (SSet.const (z (vertexMap 0 ≫ τ))) ≫ uncurry (Subcomplex.ι _) →
        IsStronglyFinal w) :
    ∃ Z : (algebraActions (cubeFamilies.proj.{u} n) q B : SSet.{u}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{u} n) q B Z := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have := quasicategory_cubeFamilies.{u} n
  have : Quasicategory (singleCubes.{u} n : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := (isCoCartesianFibration_cubeFamilies.{u} n).1
  have hB : IsSymMonFunctor (cubeFamilies.proj.{u} n) q ((homVertexEquiv _ V).symm B.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  refine exists_isCentre_of_pointedSplitSections n hq B fun b hb hbB => ?_
  obtain ⟨y, hy, -⟩ := exists_final_pointedActions hp hq.1 _ hB.1 z hz hpull
  have : Quasicategory (arrowActions (cubeFamilies.proj.{u} n) q (singleCubes.{u} n).ι
      ((homVertexEquiv _ V).symm B.1) : SSet.{u}) := quasicategory_relativeSections
  obtain ⟨φ, -, hφ⟩ := exists_smallCurrying_isIso hq hp _ b hb hbB
  obtain ⟨z', hz'⟩ : ∃ z', IsHomTerminal
      (smallSections (partPowers.proj (cubeFamilies.proj.{u} n) q (singleCubes.{u} n)) b :
        SSet.{u}) z' := by
    refine ⟨(inv φ).app _ ((restrictToConstants _ q _ _).app _ y),
      (isHomTerminal_iff_of_iso (asIso φ) _).1 ?_⟩
    refine (congrArg (IsHomTerminal _) ?_).mpr (isHomTerminal_restrictToConstants hp
      (fun _ he => hB.2 _ he) ((isStronglyFinal_iff_isHomTerminal y).1 hy))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) _) _ :)
  have := (isSymmetricMonoidal_cubePowers n (inferInstance : IsSymmetricMonoidal q))
  have := (IsSymmetricMonoidal.isCoCartesianFibration
    (p := partPowers.proj (cubeFamilies.proj.{u} n) q (singleCubes.{u} n))).1
  have : Quasicategory (smallSections (partPowers.proj (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n)) b : SSet.{u}) := quasicategory_relativeSections
  have : Quasicategory (splitSectionsAt (partPowers.proj (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n)) b : SSet.{u}) := quasicategory_relativeSections
  obtain ⟨w, hw, -⟩ := exists_isStronglyFinal_splitSectionsAt hb
    ⟨z', (isStronglyFinal_iff_isHomTerminal z').2 hz'⟩
  exact ⟨w, (isStronglyFinal_iff_isHomTerminal w).1 hw⟩

end FieldTheoryResults.DefectTriple

end
