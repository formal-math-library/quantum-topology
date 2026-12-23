import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Output
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# The families tensored with a kernel, as a family of linear functors

For monoidal functors `f : A ⟶ B` and `hB : B ⟶ E` the squares of an integral transform have
their tensored family in `E`, as tensored over `A`.  A section of the projection to the inputs
makes this a map of `B`, as tensored over `A`, and the kernels, linear at each kernel, and joins
it to the tensored families by an invertible transformation over `A`.

## Main results

* `InfinityCat.transformData.exists_outputs`
* `InfinityCat.transformData.exists_linearFamily`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

namespace transformData

/-- The marked edge of the inputs is the image of the one of `B`. -/
theorem snd_inputs_fst :
    (pullback.snd _ _ : transformData qB f hB qE ⟶ transformSquares qE) ≫ pullback.snd _ _ ≫
        (selfTensored (selfTensored.toBase qE)).ι ≫
          (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE) =
      pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.arrow qB f ≫
        (ihom (Δ[1] : SSet.{u})).map hB := by
  have := congrArg (· ≫ fst _ _) (pullback.condition
    (f := (leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
      (deltaUnderlying 1 qE).ι) (g := transformSquares.inputs qE))
  simpa [transformSquares.inputs] using this.symm

/-- The tensored family lies over the image of the family of `A`. -/
theorem snd_output_toOperad :
    (pullback.snd _ _ : transformData qB f hB qE ⟶ transformSquares qE) ≫
        transformSquares.output qE ≫ selfTensored.toOperad qE =
      pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ≫ f ≫ hB := by
  have := congrArg (· ≫ arrowEnd E 1) (snd_inputs_fst (qB := qB) (f := f) (hB := hB) (qE := qE))
  simp only [Category.assoc, map_arrowEnd, leftModuleOfFunctor.arrow] at this
  rw [leftModuleOfFunctor.toAlgebra, ← Category.assoc (pullback.fst f _), pullback.condition]
  simp only [transformSquares.output, selfTensored.toOperad, Category.assoc] at this ⊢
  exact this

variable {g : A ⟶ E}

/-- The tensored families are objects of `E`, as tensored over `A`. -/
theorem exists_outputs (hfg : f ≫ hB = g) :
    ∃ t : transformData qB f hB qE ⟶ leftModuleOfFunctor qE g,
      t ≫ leftModuleOfFunctor.toAlgebra qE g =
          pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ∧
        t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE := by
  subst hfg
  exact ⟨pullback.lift (pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
    (pullback.snd _ _ ≫ transformSquares.output qE)
    (by simp only [Category.assoc, snd_output_toOperad]),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The projection of the data of an integral transform to the objects of `B` and the kernels has
a section. -/
theorem exists_section (hE : IsDeltaMonoidal 1 qE) (hh : IsMonoidalFunctor qB qE hB) :
    ∃ σ : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
        transformData qB f hB qE, σ ≫ pullback.fst _ _ = 𝟙 _ := by
  have hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.fst _ _ : transformData qB f hB qE ⟶ _) := rlp_fst hE hh
  exact exists_hom_of_rlp hφ (𝟙 _)

variable {σ : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
    transformData qB f hB qE} {t : transformData qB f hB qE ⟶ leftModuleOfFunctor qE g}
  (hA : IsCoCartesianFibration p) (hqB : IsCoCartesianFibration qB) (hE : IsDeltaMonoidal 1 qE)
  (hh : IsMonoidalFunctor qB qE hB) (hσ : σ ≫ pullback.fst _ _ = 𝟙 _)
  (ht : t ≫ leftModuleOfFunctor.toAlgebra qE g =
    pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)

include hA hqB hE hh hσ ht in
/-- The values of the tensored families at a section are linear at each kernel. -/
theorem isLinearFunctor_section (hf : IsMonoidalFunctor p qB f)
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE)
    (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qE g)
      (lift (𝟙 _) (SSet.const K) ≫ σ ≫ t) := by
  have := quasicategory_nDelta_one.{u}
  have hEc := hE.isCoCartesianFibration
  have := hEc.1
  have hsrc : t ≫ leftModuleOfFunctor.source qE g =
      pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.source qE := by
    rw [leftModuleOfFunctor.source, reassoc_of% hts]
  let φ := (pullback.fst _ _ : transformData qB f hB qE ⟶ _)
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, Category.assoc, ht, reassoc_of% hσ, lift_fst_assoc, Category.id_comp]
  · obtain ⟨heA, -⟩ := (hf.isCoCartesianEdge_module_iff hA hqB e).1 he
    let d := (lift (𝟙 (leftModuleOfFunctor qB f)) (SSet.const K) ≫ σ).app _ e
    have hd : φ.app _ d = (lift (𝟙 (leftModuleOfFunctor qB f)) (SSet.const K)).app _ e := by
      rw [← NatTrans.comp_app_apply, Category.assoc, hσ, Category.comp_id]
    change IsCoCartesianEdge _ (t.app _ d)
    refine leftModuleOfFunctor.isCoCartesianEdge_of_components hEc ?_ ?_
    · refine (congrArg (IsCoCartesianEdge p) ?_).mpr heA
      rw [← NatTrans.comp_app_apply, ht]
      exact congrArg (fun z => (leftModuleOfFunctor.toAlgebra qB f).app _ z.1) hd
    · rw [← NatTrans.comp_app_apply, hsrc]
      refine isCoCartesianEdge_output hA hqB hE hf hh ?_ ?_
      · rw [NatTrans.comp_app_apply, hd, ← NatTrans.comp_app_apply, lift_fst]
        exact he
      · rw [NatTrans.comp_app_apply, hd, ← NatTrans.comp_app_apply, lift_snd_assoc,
          const_comp, const_app_one]
        exact isCoCartesianEdge_σ_zero' hEc.1 _

include hA hqB hE hh hσ ht in
/-- The values at a section differ from the tensored families by an invertible transformation
over `A`. -/
theorem exists_transformation_section :
    ∃ H : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE g,
      ι₀ ≫ H = pullback.fst _ _ ≫ σ ≫ t ∧ ι₁ ≫ H = t ∧
      H ≫ leftModuleOfFunctor.toAlgebra qE g = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫
        leftModuleOfFunctor.toAlgebra qB f ∧
      IsInvertibleTransformation H := by
  have := quasicategory_nDelta_one.{u}
  have := hE.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have := (leftModuleOfFunctor.isIsofibration_toAlgebra (f := f) hA hqB).1
  have : Quasicategory (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) :=
    quasicategory_tensor
  let φ := (pullback.fst _ _ : transformData qB f hB qE ⟶ _)
  have hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ := rlp_fst hE hh
  have := quasicategory_of_rlp hφ
  obtain ⟨H, hH⟩ := exists_homotopy_of_rlp hφ (Homotopy.constant φ)
    (f := φ ≫ σ) (g := 𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id]) (Category.id_comp _)
  have hHi : H.IsInvertible :=
    Homotopy.IsInvertible.of_rlp hφ hH (Homotopy.isInvertible_constant φ)
  refine ⟨H.h ≫ t, ?_, ?_, ?_, fun x => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) H.h₀).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) H.h₁).trans (Category.id_comp _))
  · rw [Category.assoc, ht, ← Category.assoc, show H.h ≫ pullback.fst _ _ = fst _ _ ≫ φ from
      hH.trans rfl, Category.assoc]
  · refine isInvertibleEdge_of_edge_eq ?_
      (((isInvertibleTransformation_iff_isInvertible H).2 hHi x).map t)
    change t.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]

/-- **The tensored families as a family of linear functors.** There is a map of `B`, as tensored
over `A`, and the kernels into `E`, as tensored over `A`, linear at each kernel, with an invertible
transformation over `A` from its value at the inputs to the tensored families. -/
theorem exists_linearFamily (hA : IsCoCartesianFibration p) (hqB : IsCoCartesianFibration qB)
    (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hh : IsMonoidalFunctor qB qE hB)
    (t : transformData qB f hB qE ⟶ leftModuleOfFunctor qE g)
    (ht : t ≫ leftModuleOfFunctor.toAlgebra qE g =
      pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE) :
    ∃ (T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
        leftModuleOfFunctor qE g)
      (H : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE g),
      T ≫ leftModuleOfFunctor.toAlgebra qE g = fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ∧
      (∀ K, IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qE g) (lift (𝟙 _) (SSet.const K) ≫ T)) ∧
      ι₀ ≫ H = pullback.fst _ _ ≫ T ∧ ι₁ ≫ H = t ∧
      H ≫ leftModuleOfFunctor.toAlgebra qE g = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫
        leftModuleOfFunctor.toAlgebra qB f ∧
      IsInvertibleTransformation H := by
  obtain ⟨σ, hσ⟩ := exists_section (f := f) hE hh
  obtain ⟨H, hH⟩ := exists_transformation_section hA hqB hE hh hσ ht
  exact ⟨σ ≫ t, H, by rw [Category.assoc, ht, reassoc_of% hσ],
    isLinearFunctor_section hA hqB hE hh hσ ht hf hts, hH⟩

end transformData

end InfinityCat
