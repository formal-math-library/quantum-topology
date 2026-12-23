import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Existence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TensorValue
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueOfAdjunction
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable

/-!
# The integral transform of a linear adjunction

If the map that a monoidal functor `hC : C ⟶ E` induces on infinity-categories tensored over `A`
has a right adjoint among linear functors, the integral transform exists as soon as the functors
involved preserve small colimits.  Its value at a kernel `K` and an object `b` is the right
adjoint at the tensor product of `hB b` and `K`, naturally in both: it is the right adjoint after a
family of linear functors which is the tensored family of squares over the inputs.

## Main results

* `InfinityCat.transformData.areEquivalentMaps_family`: the families at underlying objects are
  tensor products.
* `InfinityCat.exists_isIntegralTransform_of_linearAdjunction`: the integral transform.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ E} {hB : B ⟶ E}

open leftModuleOfFunctor in
/-- **The families at underlying objects are tensor products.** -/
theorem transformData.areEquivalentMaps_family (hA : IsCoCartesianFibration p)
    (hf : IsMonoidalFunctor p qB f)
    (hh : IsMonoidalFunctor qB qE hB) (hg : g ≫ qE = p)
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hP : IsMonoidalProduct qE P)
    {t : transformData qB f hB qE ⟶ leftModuleOfFunctor qE g}
    (ht : t ≫ toAlgebra qE g = pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f)
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE)
    {T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶ leftModuleOfFunctor qE g}
    {H : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE g}
    (H₀ : ι₀ ≫ H = pullback.fst _ _ ≫ T) (H₁ : ι₁ ≫ H = t)
    (hH : H ≫ toAlgebra qE g = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f)
    (hHi : IsInvertibleTransformation H)
    {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
      (deltaUnderlying 1 qE : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qE g)}
    (hT₀ : T₀ ≫ (tensoredUnderlying p (toAlgebra qE g)).ι =
      (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫ T) :
    AreEquivalentMaps (T₀ ≫ fibreSource hg 0)
      ((fibreSource hf.1 0 ≫ fibreMap hB hh.1 (NDelta.corolla 1)) ▷ _ ≫ P) := by
  have hE := hP.1
  have := quasicategory_nDelta_one.{u}
  have hEc := hE.isCoCartesianFibration
  have := hEc.1
  have := (isIsofibration_toAlgebra (f := g) hA hEc).1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  let X := (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
    (deltaUnderlying 1 qE : SSet.{u})
  let j : X ⟶ leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) :=
    (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _
  have hj : j ≫ fst _ _ ≫ toAlgebra qB f ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  obtain ⟨σ, hσ⟩ := exists_hom_of_rlp (rlp_fst (f := f) hE hh) j
  let x : X ⟶ transformSquares qE := σ ≫ pullback.snd _ _
  have hx : x ≫ transformSquares.output qE ≫ selfTensored.toBase qE =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    simp only [x, Category.assoc]
    rw [← reassoc_of% hts, snd_toBase hg, reassoc_of% ht, reassoc_of% hσ, hj]
  have hin : x ≫ transformSquares.inputs qE =
      j ≫ ((arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ (deltaUnderlying 1 qE).ι) := by
    simp only [x, Category.assoc]
    rw [← pullback.condition, reassoc_of% hσ]
  have hcor : ∀ {W : SSet.{u}} (r : W ⟶ leftModuleOfFunctor qE g),
      r ≫ toAlgebra qE g ≫ p = SSet.const (NDelta.pt fun _ => ⦋0⦌) →
        r ≫ source qE g ≫ qE = SSet.const (NDelta.corolla.{u} 1) := fun r hr => by
    rw [source_comp hg, Category.assoc, reassoc_of% hr, const_comp]
    exact congrArg SSet.const (NDelta.addMarked_pt.{u} 0)
  let o : X ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
    Subcomplex.lift (σ ≫ t ≫ source qE g) (range_le_fibre _ _ _ (by
      simp only [Category.assoc]
      rw [← Category.assoc σ, hcor (σ ≫ t) (by
        rw [Category.assoc, reassoc_of% ht, reassoc_of% hσ, hj])]))
  have ho : o ≫ (deltaUnderlying 1 qE).ι = σ ≫ t ≫ source qE g := Subcomplex.lift_ι _ _
  -- the tensored families are tensor products
  have e₁ : AreEquivalentMaps o
      ((fibreSource hf.1 0 ≫ fibreMap hB hh.1 (NDelta.corolla 1)) ▷ _ ≫ P) := by
    have e := transformSquares.areEquivalentMaps_output hP x hx
      (a := fst _ _ ≫ fibreSource hf.1 0 ≫ fibreMap hB hh.1 (NDelta.corolla 1)) (b := snd _ _)
      (o := o) ?_ ?_ ?_
    · refine e.trans (.of_eq ?_)
      refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [X]
    · have hs : (arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ≫ arrowEnd E 0 =
          source qB f ≫ hB := by
        rw [Category.assoc, map_arrowEnd]
        rfl
      rw [reassoc_of% hin, tensorHom_fst_assoc]
      refine Eq.trans ?_ ((congrArg (fun k => j ≫ fst _ _ ≫ k) hs).trans
        (whiskerRight_fst_assoc _ _ _)).symm
      refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (fibreSource hf.1 0 ≫ ·)
        (Subcomplex.lift_ι _ _))).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hB)
        (fibreMapTo_ι _ _ _))).trans (Category.assoc _ _ _)
    · rw [reassoc_of% hin, tensorHom_snd, whiskerRight_snd_assoc]
    · rw [ho, leftModuleOfFunctor.source, reassoc_of% hts]
      simp only [x, Category.assoc]
  -- the transformation to the linear functors
  let G' : X ⊗ Δ[1] ⟶ E := σ ▷ Δ[1] ≫ H ≫ source qE g
  have hG' : G' ≫ qE = SSet.const (NDelta.corolla 1) := by
    simp only [G', Category.assoc]
    rw [← Category.assoc (σ ▷ Δ[1]), hcor (σ ▷ Δ[1] ≫ H) (by
      rw [Category.assoc, reassoc_of% hH, whiskerRight_fst_assoc, reassoc_of% hσ, hj,
        comp_const])]
  let G : X ⊗ Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
    Subcomplex.lift G' (range_le_fibre _ _ _ hG')
  have hG : G ≫ (deltaUnderlying 1 qE).ι = G' := Subcomplex.lift_ι _ _
  have e₂ : AreEquivalentMaps (T₀ ≫ fibreSource hg 0) o := by
    refine AreNaturallyEquivalent.areEquivalentMaps ⟨G, ?_, ?_, fun k => ?_⟩
    · refine (cancel_mono (deltaUnderlying 1 qE).ι).1
        (((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hG)).trans ?_)
      simp only [G']
      rw [ι₀_comp_assoc, reassoc_of% H₀, reassoc_of% hσ]
      exact ((Category.assoc _ _ _).trans ((congrArg (T₀ ≫ ·) (fibreMapTo_ι _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ source qE g) hT₀).trans
          (Category.assoc _ _ _))))).symm
    · refine (cancel_mono (deltaUnderlying 1 qE).ι).1
        (((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) hG)).trans (Eq.trans ?_ ho.symm))
      simp only [G']
      rw [ι₁_comp_assoc, reassoc_of% H₁]
    · have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ G' =
          (lift (SSet.const (σ.app _ k)) (𝟙 Δ[1]) ≫ H) ≫ source qE g := by
        rw [lift_whiskerRight_assoc, const_comp, Category.assoc]
      obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := qE) (s := NDelta.corolla 1)
        ((hHi (σ.app _ k)).map (source qE g)) (by
          rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← hk,
            ← SSet.yonedaEquiv_comp, Category.assoc, hG', comp_const]
          exact yonedaEquiv_const_edge _)
      refine isInvertibleEdge_of_edge_eq ?_ hei
      refine Subtype.ext (he.trans ?_)
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← hk, ← hG,
        ← Category.assoc]
      rfl
  exact e₂.trans e₁

end InfinityCat

namespace InfinityCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

open leftModuleOfFunctor in
/-- **The integral transform of a linear adjunction.** Its value at a kernel and an object of
`B` is the right adjoint at their tensor product, naturally in both. -/
theorem exists_isIntegralTransform_of_linearAdjunction (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (hhB : IsMonoidalFunctor qB qE hB) (hhC : IsMonoidalFunctor qC qE hC)
    (hfg : f ≫ hB = g ≫ hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (hR : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying)
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB.1 (NDelta.corolla 1)))
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qE : SSet.{u}))
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hP : IsMonoidalProduct qE P)
    (hPc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ P)) :
    ∃ Φ, IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ ∧
      (∃ (k : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶ transformSquares qE)
        (T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
          leftModuleOfFunctor qE (g ≫ hC)),
        k ≫ transformSquares.inputs qE =
            (arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ (deltaUnderlying 1 qE).ι ∧
          T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qB f ∧
          T ≫ pullback.snd _ _ = k ≫ transformSquares.output qE ∧
          (∀ K, IsLinearFunctor p (toAlgebra qB f) (toAlgebra qE (g ≫ hC))
            (lift (𝟙 _) (SSet.const K) ≫ T)) ∧
          uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
            (toAlgebra qC g)).ι) = T ≫ R) ∧
      ∃ T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
          (deltaUnderlying 1 qE : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qE (g ≫ hC)),
        (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
            uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
              (toAlgebra qC g)).ι) =
          (T₀ ≫ hadj.2.1.underlying) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι ∧
        AreEquivalentMaps (T₀ ≫ fibreSource (hg.comp_proj hhC) 0)
          ((fibreSource hf.1 0 ≫ fibreMap hB hhB.1 (NDelta.corolla 1)) ▷ _ ≫ P) := by
  have := quasicategory_nDelta_one.{u}
  have hA := hp.isCoCartesianFibration
  have hEc := hqE.isCoCartesianFibration
  have := hEc.1
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  obtain ⟨t, ht, hts⟩ := transformData.exists_outputs (qB := qB) (qE := qE) hfg
  obtain ⟨σ, hσ⟩ := transformData.exists_section (f := f) hqE hhB
  obtain ⟨H, H₀, H₁, hH, hHi⟩ := transformData.exists_transformation_section hA
    hqB.isCoCartesianFibration hqE hhB hσ ht
  have hTK := transformData.isLinearFunctor_section hA hqB.isCoCartesianFibration hqE hhB hσ ht
    hf hts
  obtain ⟨T, hTσ⟩ : ∃ T, T = σ ≫ t := ⟨_, rfl⟩
  rw [← hTσ] at H₀ hTK
  have hT : T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qB f := by
    rw [hTσ, Category.assoc, ht, reassoc_of% hσ]
  let U := (tensoredUnderlying p (toAlgebra qB f) : SSet.{u})
  let j : U ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶ _ :=
    (tensoredUnderlying p (toAlgebra qB f)).ι ▷ (deltaUnderlying 1 qE : SSet.{u})
  let T₀ : U ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qE (g ≫ hC)) :=
    Subcomplex.lift (j ≫ T) (range_le_fibre _ _ _ (by
      rw [Category.assoc, reassoc_of% hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hT₀ : T₀ ≫ (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι = j ≫ T :=
    Subcomplex.lift_ι _ _
  have hval := transformData.areEquivalentMaps_family hA hf hhB (hg.comp_proj hhC) hP ht hts H₀
    H₁ hH hHi hT₀
  have := (leftModuleOfFunctor.isIsofibration_toAlgebra (f := f) hA hqB.isCoCartesianFibration).1
  have := (hf.isCoCartesianFibration_module hA hqB.isCoCartesianFibration).1
  have := (hgE.isCoCartesianFibration_module hA hEc).1
  have := hqB.isCoCartesianFibration.1
  have : Quasicategory U := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qB (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hSB := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqB hf)
  have hSE := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqE hgE)
  have hcolim : ∀ K, SSet.PreservesSmallColimits.{w} ((hTK K).comp hadj.2.1).underlying := by
    intro K
    rw [IsLinearFunctor.underlying_comp (hTK K) hadj.2.1]
    refine PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_of_comp_isEquivalence hSE ?_) hR
    have e : (hTK K).underlying = lift (𝟙 U) (SSet.const K) ≫ T₀ := by
      rw [← cancel_mono (tensoredUnderlying p (toAlgebra qE (g ≫ hC))).ι, Category.assoc, hT₀,
        IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
      simp only [j, ← Category.assoc]
      refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [U]
    refine preservesSmallColimits_of_areNaturallyEquivalent hEK
      (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
        (IsEquivalence.preservesSmallColimits hSB) hBc) (hPc K))
      (areNaturallyEquivalent_of_areEquivalentMaps ?_)
    refine (AreEquivalentMaps.trans (.of_eq ?_)
      ((hval.precomp (lift (𝟙 U) (SSet.const K))).trans (.of_eq ?_))).symm
    · rw [e, Category.assoc]
    · refine (Category.assoc _ _ _).symm.trans
        (Eq.trans (congrArg (· ≫ P) ?_) (Category.assoc _ _ _))
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [U]) (by simp [U])
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_isIntegralTransform hA hEc hqC.isCoCartesianFibration.1 hf hg
    hhB hhC hfg hφa hadj.1.1 hadj.2.1 adj.ι₀_counit adj.ι₁_counit hadj.2.2.2.1
    (fun n hn => IsLinearAdjunction.isRightAdjointValue hp hqC hqE hg hhC hφa hadj n hn)
    hts hT hTK H₀ H₁ hH hHi hcolim
  refine ⟨Φ, hΦt, ⟨σ ≫ pullback.snd _ _, T, ?_, hT, ?_, hTK, hΦ⟩, T₀, ?_, hval⟩
  · rw [Category.assoc, ← pullback.condition, reassoc_of% hσ]
  · rw [hTσ, Category.assoc, hts, ← Category.assoc]
  rw [hΦ, IsLinearFunctor.underlying, fibreMap, Category.assoc, Subcomplex.lift_ι,
    ← Category.assoc T₀, hT₀, Category.assoc]

end InfinityCat
