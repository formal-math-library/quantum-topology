import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Output
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueFamilies
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Integral transforms are unique

An integral transform with its transformation is a family of values of a right adjoint at a fixed
family of targets, the tensors with the kernels.  Hence two integral transforms are naturally
equivalent.  The kernels may vary along any map into the underlying infinity-category of `E`.

## Main results

* `InfinityCat.transformData.exists_family`: the arrows of an integral transform.
* `InfinityCat.IsIntegralTransform.areNaturallyEquivalent`: **uniqueness**.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E} {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}

namespace transformData

variable {X : SSet.{u}} {κ : X ⟶ (deltaUnderlying 1 qE : SSet.{u})}
  {σ : leftModuleOfFunctor qB f ⊗ X ⟶ transformData qB f hB qE}

/-- The targets of the outputs of a section are the images of the objects of `A`. -/
theorem output_toOperad (hσ : σ ≫ pullback.fst _ _ = lift (fst _ X) (snd _ X ≫ κ)) (hfg : f ≫ hB = g ≫ hC) :
    σ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toOperad qE =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ≫ g ≫ hC := by
  have h : transformSquares.output qE ≫ selfTensored.toOperad qE =
      transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd E 1 := by
    simp only [transformSquares.inputs, lift_fst_assoc, Category.assoc]
    rw [map_arrowEnd]
    rfl
  rw [h, ← pullback.condition_assoc, reassoc_of% hσ, tensorHom_fst_assoc, lift_fst_assoc, Category.assoc,
    map_arrowEnd, ← hfg]
  refine congrArg (fst _ _ ≫ ·) ?_
  rw [leftModuleOfFunctor.arrow, leftModuleOfFunctor.toAlgebra, pullback.condition_assoc,
    Category.assoc]
  rfl

/-- The targets of an integral transform: the tensors with the kernels, as objects of `E`
tensored over `A`. -/
theorem exists_target (hσ : σ ≫ pullback.fst _ _ = lift (fst _ X) (snd _ X ≫ κ)) (hfg : f ≫ hB = g ≫ hC) :
    ∃ T : leftModuleOfFunctor qB f ⊗ X ⟶
        leftModuleOfFunctor qE (g ≫ hC),
      T ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) =
          fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ∧
        T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE :=
  ⟨pullback.lift (fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
      (σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
      (by simp only [Category.assoc, output_toOperad hσ hfg]),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

variable {T : leftModuleOfFunctor qB f ⊗ X ⟶
    leftModuleOfFunctor qE (g ≫ hC)}
  {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)}
  {ε : transformData qB f hB qE ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u})}

/-- The transformation of an integral transform is a family of arrows over `A` from values of
`φ` to the targets. -/
theorem exists_family (hσ : σ ≫ pullback.fst _ _ = lift (fst _ X) (snd _ X ≫ κ)) (hfg : f ≫ hB = g ≫ hC)
    (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) = leftModuleOfFunctor.toAlgebra qC g)
    (hφa : φ ≫ leftModuleOfFunctor.arrow qE (g ≫ hC) =
      leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (hT : T ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
    (hTs : T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
    (hε₀ : ι₀ ≫ ε ≫ (selfTensored qE).ι = pullback.fst _ _ ≫
      MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.arrow qC g ≫
        (ihom (Δ[1] : SSet.{u})).map hC)
    (hε₁ : ι₁ ≫ ε = pullback.snd _ _ ≫ transformSquares.output qE)
    (hεo : ε ≫ selfTensored.toOperad qE =
      fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toOperad qE) :
    ∃ m : leftModuleOfFunctor qB f ⊗ X ⟶
        vertArrows (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T,
      m ≫ vertArrows.π₁ _ φ T = 𝟙 _ ∧
        m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (κ ≫ Φ ≫ Subcomplex.ι _) ∧
        vertArrows.arrow m ≫ pullback.snd _ _ = lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε := by
  have hΦ : MonoidalClosed.uncurry (κ ≫ Φ ≫ Subcomplex.ι _) ≫
      leftModuleOfFunctor.toAlgebra qC g = fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f :=
    uncurry_sections_comp (κ ≫ Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  let swap : Δ[1] ⊗ (leftModuleOfFunctor qB f ⊗ X) ⟶ (leftModuleOfFunctor qB f ⊗ X) ⊗ Δ[1] :=
    lift (snd _ _) (fst _ _)
  let H : Δ[1] ⊗ (leftModuleOfFunctor qB f ⊗ X) ⟶
      leftModuleOfFunctor qE (g ≫ hC) :=
    pullback.lift (snd _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
      (swap ≫ (σ ▷ Δ[1]) ≫ ε) (by
        simp only [Category.assoc, hεo, whiskerRight_fst_assoc, output_toOperad hσ hfg, swap,
          lift_fst_assoc])
  have hsw₀ : endIncl 0 _ ≫ swap = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hsw₁ : endIncl 1 _ ≫ swap = ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift
    (q := leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) (f₀ := φ) (f₁ := T)
    (MonoidalClosed.uncurry (κ ≫ Φ ≫ Subcomplex.ι _)) (𝟙 _) H
    (by
      refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE).ι).1 ?_)
      · simp only [H, Category.assoc, pullback.lift_fst, lift_snd_assoc, Category.id_comp]
        exact ((congrArg (_ ≫ ·) hφ).trans hΦ).symm
      · simp only [H, Category.assoc, pullback.lift_snd_assoc]
        rw [reassoc_of% hsw₀]
        have h₀ : (ι₀ : _ ⟶ _ ⊗ Δ[1]) ≫ (σ ▷ Δ[1]) = σ ≫ ι₀ := rfl
        rw [reassoc_of% h₀, hε₀, reassoc_of% hσ, ← hφa]
        rfl)
    (by
      refine pullback.hom_ext ?_ ?_
      · simp only [H, Category.assoc, pullback.lift_fst, lift_snd_assoc, Category.id_comp]
        exact hT.symm
      · simp only [H, Category.assoc, pullback.lift_snd, Category.id_comp]
        rw [reassoc_of% hsw₁]
        have h₁ : (ι₁ : _ ⟶ _ ⊗ Δ[1]) ≫ (σ ▷ Δ[1]) = σ ≫ ι₁ := rfl
        rw [reassoc_of% h₁, hε₁, hTs])
    (by
      simp only [H]
      rw [hφ, hΦ]
      exact pullback.lift_fst _ _ _)
  exact ⟨m, hm₁, hm₀, by rw [hma]; exact pullback.lift_snd _ _ _⟩

/-- The arrows of an integral transform exhibit values of a right adjoint. -/
theorem isRightAdjointValue_family (hhC : hC ≫ qE = qC)
    (hσ : σ ≫ pullback.fst _ _ = lift (fst _ X) (snd _ X ≫ κ)) (hfg : f ≫ hB = g ≫ hC)
    (hg : g ≫ qC = p)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    (hεv : ∀ z : (transformData qB f hB qE) _⦋0⦌,
      (selfTensored.toBase qE).app _ ((transformSquares.output qE).app _ ((pullback.snd _ _ :
          transformData qB f hB qE ⟶ transformSquares qE).app _ z)) = NDelta.pt (fun _ => ⦋0⦌) →
        IsRightAdjointValue hC hhC
          ((leftModuleOfFunctor.source qC g).app _
            ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _
              ((pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ z)))
          (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ ε ≫ selfTensored.source qE)))
    {m : leftModuleOfFunctor qB f ⊗ X ⟶
      vertArrows (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T}
    (hm₀ : m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (κ ≫ Φ ≫ Subcomplex.ι _))
    (hma : vertArrows.arrow m ≫ pullback.snd _ _ = lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε)
    (k : (leftModuleOfFunctor qB f ⊗ X : SSet.{u}) _⦋0⦌)
    (hk : (leftModuleOfFunctor.toAlgebra qB f ≫ p).app _ k.1 = NDelta.pt (fun _ => ⦋0⦌)) :
    IsRightAdjointValue hC hhC
      ((leftModuleOfFunctor.source qC g).app _ ((m ≫ vertArrows.π₀ _ φ T).app _ k))
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫
        leftModuleOfFunctor.source qE (g ≫ hC))) := by
  have hkσ : (selfTensored.toBase qE).app _ ((transformSquares.output qE).app _
      ((pullback.snd _ _ : transformData qB f hB qE ⟶ transformSquares qE).app _
        (σ.app _ k))) = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      selfTensored.toBase, reassoc_of% output_toOperad hσ hfg, hhC, hg, NatTrans.comp_app_apply]
    exact hk
  have hfst : (pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ (σ.app _ k) =
      (k.1, κ.app _ k.2) := by
    rw [← NatTrans.comp_app_apply, hσ]
    rfl
  have hv := hεv _ hkσ
  rw [hfst] at hv
  have h₀ : (m ≫ vertArrows.π₀ _ φ T).app _ k =
      (MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _
        (show (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) : SSet.{u}) _⦋0⦌ from
          (k.1, κ.app _ k.2)) := by
    rw [hm₀, uncurry_natural_left]
    rfl
  have h₁ : lift (𝟙 Δ[1]) (SSet.const k) ≫ vertArrows.arrow m ≫
      leftModuleOfFunctor.source qE (g ≫ hC) =
      lift (SSet.const (σ.app _ k)) (𝟙 Δ[1]) ≫ ε ≫ selfTensored.source qE := by
    simp only [leftModuleOfFunctor.source, reassoc_of% hma, comp_lift_assoc, lift_fst, lift_snd, lift_snd_assoc,
      lift_whiskerRight_assoc, const_comp]
  rw [h₀, h₁]
  exact hv

/-- The targets of an integral transform keep coCartesian edges of their tensored variable. -/
theorem isCoCartesianEdge_target (hp : IsCoCartesianFibration p) (hqB : IsCoCartesianFibration qB)
    (hqE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f) (hhB : IsMonoidalFunctor qB qE hB)
    (hσ : σ ≫ pullback.fst _ _ = lift (fst _ X) (snd _ X ≫ κ))
    (hTs : T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
    (x : X _⦋0⦌) (e : (leftModuleOfFunctor qB f) _⦋1⦌)
    (he : IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra qB f ≫ p) e) :
    IsCoCartesianEdge qE ((lift (𝟙 _) (SSet.const x) ≫ T ≫
      leftModuleOfFunctor.source qE (g ≫ hC)).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  rw [leftModuleOfFunctor.source, reassoc_of% hTs, ← Category.assoc, NatTrans.comp_app_apply]
  refine transformData.isCoCartesianEdge_output hp hqB hqE hf hhB ?_ ?_
  · rw [← NatTrans.comp_app_apply, Category.assoc, reassoc_of% hσ, lift_fst, lift_fst]
    exact he
  · rw [← NatTrans.comp_app_apply, Category.assoc, reassoc_of% hσ, lift_snd_assoc,
      Category.assoc, lift_snd_assoc, ← Category.assoc, const_comp, const_comp]
    rw [const_app_one_eq_σ]
    exact isCoCartesianEdge_σ hqE.isCoCartesianFibration.1 _

end transformData

open transformData in
/-- **Uniqueness of the integral transform.** Between monoidal infinity-categories two integral
transforms of one kernel correspondence are naturally equivalent. -/
theorem IsIntegralTransform.areNaturallyEquivalent (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    {h : hC ≫ qE = qC} {Φ Φ' : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ) (hΦ' : IsIntegralTransform p qB f g hB hC h Φ') :
    AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨hf, hg, hhB, hhC, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  obtain ⟨-, -, -, -, -, ε', hε'₀, hε'₁, hε'o, hε'v⟩ := hΦ'
  have := quasicategory_nDelta_one.{u}
  have hpc := hp.isCoCartesianFibration
  have hBc := hqB.isCoCartesianFibration
  obtain ⟨σ, -, hσ₁⟩ := exists_lift_of_rlp_mono (transformData.rlp_fst (f := f) hqE hhB)
    (⊥ : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (𝟙 _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hσ : σ ≫ pullback.fst _ _ = lift (fst _ _) (snd _ _ ≫ 𝟙 _) := by
    rw [hσ₁, Category.comp_id, lift_fst_snd]
  obtain ⟨φ, hφ, hφa⟩ := hhC.exists_moduleMap g
  obtain ⟨T, hT, hTs⟩ := exists_target hσ hfg
  obtain ⟨m, hm₁, hm₀, hma⟩ := exists_family hσ hfg hφ hφa hT hTs hε₀ hε₁ hεo
  obtain ⟨m', hm'₁, hm'₀, hm'a⟩ := exists_family hσ hfg hφ hφa hT hTs hε'₀ hε'₁ hε'o
  exact areNaturallyEquivalent_of_valueFamilies
    (P := fun F => ∃ hF : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) F, SSet.PreservesSmallColimits.{w} hF.underlying)
    hp hqC hqE
    (hf.isCoCartesianFibration_module hpc hBc) hg hhC hφ hφa hT
    (isCoCartesianEdge_target hpc hBc hqE hf hhB hσ hTs) hm₁ hm'₁
    (hm₀.trans (by rw [Category.id_comp]; rfl)) (hm'₀.trans (by rw [Category.id_comp]; rfl))
    (isRightAdjointValue_family hhC.1 hσ hfg hg.1 hεv hm₀ hma)
    (isRightAdjointValue_family hhC.1 hσ hfg hg.1 hε'v hm'₀ hm'a)

end InfinityCat
