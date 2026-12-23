import Canon.Bridge.Proofs.InfinityCat.LinearTransform.DataMap
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Unique

/-!
# Naturality of the integral transform

Let monoidal functors `u : C ⟶ C'` under `A` and `w : E ⟶ E'` form a commutative square with
`hC` and `hC'` whose exchange map of right adjoints is invertible: `u` and `w` carry values of a
right adjoint of `hC` to those of `hC'`.  Then following the transform of a kernel by `u` is the
transform of its image under `w`, as both are values of a right adjoint at the same targets.

## Main results

* `InfinityCat.IsIntegralTransform.areNaturallyEquivalent_map`: **naturality**.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B C C' E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {qE' : E' ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {hC' : C' ⟶ E'} {v : C ⟶ C'} {k : E ⟶ E'}

open transformData leftModuleOfFunctor in
/-- **Naturality of the integral transform.** If `v : C ⟶ C'` under `A` and `k : E ⟶ E'` carry
values of a right adjoint of `hC` to such values of `hC'`, following an integral transform by `v`
is, naturally in the kernel, the integral transform of the image of the kernel under `k`. -/
theorem IsIntegralTransform.areNaturallyEquivalent_map (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqE : IsDeltaMonoidal 1 qE) (hqC' : IsDeltaMonoidal 1 qC')
    (hqE' : IsDeltaMonoidal 1 qE') {h : hC ≫ qE = qC} {h' : hC' ≫ qE' = qC'}
    (hk : IsMonoidalFunctor qE qE' k) (hsq : hC ≫ k = v ≫ hC')
    (hBC : ∀ (c : C _⦋0⦌) (e : E _⦋1⦌), IsRightAdjointValue hC h c e →
      IsRightAdjointValue hC' h' (v.app _ c) (k.app _ e))
    {S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' (g ≫ v)}
    (hS : S ≫ toAlgebra qC' (g ≫ v) = toAlgebra qC g)
    (hSa : S ≫ arrow qC' (g ≫ v) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map v)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {Φ' : (deltaUnderlying 1 qE' : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC' (g ≫ v))}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hΦ' : IsIntegralTransform p qB f (g ≫ v) (hB ≫ k) hC' h' Φ')
    {Ψ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC' (g ≫ v))}
    (hΨ : Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S) :
    AreNaturallyEquivalent Ψ (fibreMap k hk.1 (NDelta.corolla 1) ≫ Φ') := by
  obtain ⟨hf, hg, hhB, hhC, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  obtain ⟨-, hg', hhB', hhC', hfg', ε', hε'₀, hε'₁, hε'o, hε'v⟩ := hΦ'
  have hpc := hp.isCoCartesianFibration
  have hBc := hqB.isCoCartesianFibration
  obtain ⟨σ, -, hσ₁⟩ := exists_lift_of_rlp_mono (transformData.rlp_fst (f := f) hqE hhB)
    (⊥ : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (𝟙 _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hσ : σ ≫ pullback.fst _ _ = lift (fst _ _) (snd _ _ ≫ 𝟙 _) := by
    rw [hσ₁, Category.comp_id, lift_fst_snd]
  obtain ⟨φ, hφ, hφa⟩ := hhC.exists_moduleMap g
  obtain ⟨φ', hφ', hφ'a⟩ := hhC'.exists_moduleMap (g ≫ v)
  obtain ⟨T, hT, hTs⟩ := exists_target hσ hfg
  obtain ⟨m, hm₁, hm₀, hma⟩ := exists_family hσ hfg hφ hφa hT hTs hε₀ hε₁ hεo
  have hval := isRightAdjointValue_family hhC.1 hσ hfg hg.1 hεv hm₀ hma
  -- the targets in `E'`
  obtain ⟨W, hW, hWa⟩ : ∃ W : leftModuleOfFunctor qE (g ≫ hC) ⟶
      leftModuleOfFunctor qE' ((g ≫ v) ≫ hC'),
      W ≫ toAlgebra qE' ((g ≫ v) ≫ hC') = toAlgebra qE (g ≫ hC) ∧
        W ≫ arrow qE' ((g ≫ v) ≫ hC') =
          arrow qE (g ≫ hC) ≫ (ihom (Δ[1] : SSet.{u})).map k := by
    rw [Category.assoc g v, ← hsq, ← Category.assoc]
    exact hk.exists_moduleMap _
  have hWs : W ≫ source qE' ((g ≫ v) ≫ hC') = source qE (g ≫ hC) ≫ k := by
    have := congrArg (· ≫ arrowEnd E' 0) hWa
    simp only [Category.assoc, map_arrowEnd, arrow] at this
    simpa only [source, selfTensored.source, Category.assoc] using this
  obtain ⟨d, hd₁, hd₂⟩ := transformData.exists_map (qB := qB) (f := f) (hB := hB)
    hqE.isCoCartesianFibration hqE'.isCoCartesianFibration hk
  have hσ' : (σ ≫ d) ≫ pullback.fst _ _ =
      lift (fst _ _) (snd _ _ ≫ fibreMap k hk.1 (NDelta.corolla 1)) := by
    rw [Category.assoc, hd₁, reassoc_of% hσ, lift_whiskerLeft]
  have hT' : (T ≫ W) ≫ toAlgebra qE' ((g ≫ v) ≫ hC') = fst _ _ ≫ toAlgebra qB f := by
    rw [Category.assoc, hW, hT]
  have hT's : (T ≫ W) ≫ pullback.snd _ _ =
      (σ ≫ d) ≫ pullback.snd _ _ ≫ transformSquares.output qE' := by
    refine (cancel_mono (selfTensored qE').ι).1 ?_
    have hWa' : W ≫ pullback.snd _ _ ≫ (selfTensored qE').ι =
        pullback.snd _ _ ≫ (selfTensored qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map k := by
      simpa only [arrow, Category.assoc] using hWa
    simp only [Category.assoc]
    rw [hWa', reassoc_of% hTs, hd₂]
  obtain ⟨m', hm'₁, hm'₀, hm'a⟩ :=
    exists_family hσ' hfg' hφ' hφ'a hT' hT's hε'₀ hε'₁ hε'o
  -- the values of `Φ` followed by `v`
  have hsq' : φ ≫ W = S ≫ φ' := by
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE').ι).1 ?_)
    · have h₁ : (φ ≫ W) ≫ toAlgebra qE' ((g ≫ v) ≫ hC') =
          (S ≫ φ') ≫ toAlgebra qE' ((g ≫ v) ≫ hC') := by
        rw [Category.assoc, hW, hφ, Category.assoc, hφ', hS]
      exact h₁
    · have h₂ : (φ ≫ W) ≫ arrow qE' ((g ≫ v) ≫ hC') =
          (S ≫ φ') ≫ arrow qE' ((g ≫ v) ≫ hC') := by
        rw [Category.assoc, hWa, reassoc_of% hφa, Category.assoc, hφ'a, reassoc_of% hSa,
          ← Functor.map_comp, ← Functor.map_comp, hsq]
      simpa only [arrow, Category.assoc] using h₂
  have hm₀S : MonoidalClosed.uncurry (Ψ ≫ Subcomplex.ι _) = m ≫ vertArrows.π₀ _ φ T ≫ S := by
    rw [reassoc_of% hm₀, hΨ, ← Category.assoc Φ, MonoidalClosed.uncurry_natural_right]
  obtain ⟨mv, hv₀, hv₁, hva⟩ := vertArrows.exists_lift
    (q := toAlgebra qE' ((g ≫ v) ≫ hC')) (f₀ := φ') (f₁ := T ≫ W)
    (MonoidalClosed.uncurry (Ψ ≫ Subcomplex.ι _)) (𝟙 _) (vertArrows.arrow m ≫ W)
    (by rw [reassoc_of% vertArrows.endIncl_zero_arrow, hm₀S]
        simp only [Category.assoc, hsq'])
    (by rw [reassoc_of% vertArrows.endIncl_one_arrow, reassoc_of% hm₁, Category.id_comp])
    (by rw [Category.assoc, hW, vertArrows.arrow_comp_proj, hφ, hm₀S, hφ']
        simp only [Category.assoc, hS])
  have hvalv : ∀ i : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) _⦋0⦌,
      (toAlgebra qB f ≫ p).app _ i.1 = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC' hhC'.1
        ((source qC' (g ≫ v)).app _ ((mv ≫ vertArrows.π₀ _ φ' (T ≫ W)).app _ i))
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const i) ≫ vertArrows.arrow mv ≫
          source qE' ((g ≫ v) ≫ hC'))) := fun i hi => by
    have hc : (source qC' (g ≫ v)).app _ ((mv ≫ vertArrows.π₀ _ φ' (T ≫ W)).app _ i) =
        v.app _ ((source qC g).app _ ((m ≫ vertArrows.π₀ _ φ T).app _ i)) := by
      rw [hv₀, hm₀S, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (source qC g) v,
        ← IsMonoidalFunctor.moduleMap_source hSa]
      rfl
    have he : lift (𝟙 Δ[1]) (SSet.const i) ≫ vertArrows.arrow mv ≫
        source qE' ((g ≫ v) ≫ hC') =
          (lift (𝟙 Δ[1]) (SSet.const i) ≫ vertArrows.arrow m ≫ source qE (g ≫ hC)) ≫ k := by
      rw [hva]
      exact (congrArg (lift (𝟙 Δ[1]) (SSet.const i) ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (vertArrows.arrow m ≫ ·) hWs).trans (Category.assoc _ _ _).symm))).trans
          (Category.assoc _ _ _).symm
    rw [hc, he, SSet.yonedaEquiv_comp]
    exact hBC _ _ (hval i hi)
  exact areNaturallyEquivalent_of_valueFamilies
    (P := fun F => ∃ hF : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC' (g ≫ v)) F,
      SSet.PreservesSmallColimits.{w} hF.underlying)
    hp hqC' hqE' (hf.isCoCartesianFibration_module hpc hBc) hg' hhC' hφ' hφ'a hT'
    (isCoCartesianEdge_target hpc hBc hqE' hf hhB' hσ' hT's) hv₁ hm'₁ hv₀
    (hm'₀.trans (congrArg _ (Category.assoc _ _ _).symm)) hvalv
    (isRightAdjointValue_family hhC'.1 hσ' hfg' hg'.1 hε'v hm'₀ hm'a)

end InfinityCat
