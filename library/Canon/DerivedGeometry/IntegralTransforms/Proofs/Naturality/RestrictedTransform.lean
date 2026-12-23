import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# Restriction of integral transforms

Let `u : B₂ ⟶ B` be a monoidal functor and `w : A₂ ⟶ A` one of the acting infinity-categories,
with `f₂ ≫ u = w ≫ f`.  Functors out of `B` that are linear over `A` restrict to functors out of
`B₂` linear over `A₂`, and an integral transform of `hB` and `hC` followed by this restriction
is the integral transform of `u ≫ hB` and `hC`.

## Main results

* `IntegralKernel.exists_restriction`: the restriction of linear functors.
* `IntegralKernel.isIntegralTransform_of_restricted`: the restricted
  transform.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace IntegralKernel

variable {A A₂ B B₂ C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p₂ : A₂ ⟶ NDelta.{u} 1}
  {qB : B ⟶ NDelta.{u} 1} {qB₂ : B₂ ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {f₂ : A₂ ⟶ B₂} {g : A ⟶ C} {g' : A₂ ⟶ C} {u' : B₂ ⟶ B} {a : A₂ ⟶ A}
  {S : leftModuleOfFunctor qB₂ f₂ ⟶ leftModuleOfFunctor qB f}
  {R : leftModuleOfFunctor qC g' ⟶ leftModuleOfFunctor qC g}

/-- A map of tensored infinity-categories over a map of the acting ones that applies `u` to the
marked edges applies it to marked sources. -/
theorem source_of_arrow
    (hS : S ≫ arrow qB f = arrow qB₂ f₂ ≫ (ihom (Δ[1] : SSet.{u})).map u') :
    S ≫ source qB f = source qB₂ f₂ ≫ u' := by
  have := congrArg (· ≫ arrowEnd B 0) hS
  simp only [Category.assoc, map_arrowEnd, arrow] at this
  simpa only [source, selfTensored.source, Category.assoc] using this

/-- A family of maps into `C`, as tensored over `A`, lying over `a` lifts to `C`, as tensored
over `A₂` through `a ≫ g`. -/
theorem exists_lift_along {K : SSet.{u}} (hg' : a ≫ g = g')
    (hR₁ : R ≫ toAlgebra qC g = toAlgebra qC g' ≫ a) (hR₂ : R ≫ arrow qC g = arrow qC g')
    (x : K ⟶ leftModuleOfFunctor qC g) (b : K ⟶ A₂) (hx : x ≫ toAlgebra qC g = b ≫ a) :
    ∃ y : K ⟶ leftModuleOfFunctor qC g',
      y ≫ toAlgebra qC g' = b ∧ y ≫ R = x := by
  subst hg'
  refine ⟨pullback.lift b (x ≫ pullback.snd _ _) ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← toAlgebra, reassoc_of% hx]
  · refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qC).ι).1 ?_)
    · change (_ ≫ R) ≫ toAlgebra qC g = x ≫ toAlgebra qC g
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hR₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) (pullback.lift_fst _ _ _)).trans
          hx.symm)))
    · have h := congrArg (pullback.lift b (x ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← pullback.condition, ← toAlgebra, reassoc_of% hx]) ≫ ·) hR₂
      simp only [arrow, Category.assoc, pullback.lift_snd_assoc] at h ⊢
      exact h

variable (hp : IsDeltaMonoidal 1 p) (hp₂ : IsDeltaMonoidal 1 p₂) (hqB : IsDeltaMonoidal 1 qB)
  (hqB₂ : IsDeltaMonoidal 1 qB₂) (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f)
  (hf₂ : IsMonoidalFunctor p₂ qB₂ f₂) (hg : IsMonoidalFunctor p qC g)
  (ha : IsMonoidalFunctor p₂ p a) (hu : IsMonoidalFunctor qB₂ qB u')
  (hgS : IsMonoidalFunctor p₂ qC g')
  (hS₁ : S ≫ toAlgebra qB f = toAlgebra qB₂ f₂ ≫ a)
  (hS₂ : S ≫ arrow qB f = arrow qB₂ f₂ ≫ (ihom (Δ[1] : SSet.{u})).map u')

variable {Φ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qC g}
  {F : leftModuleOfFunctor qB₂ f₂ ⟶ leftModuleOfFunctor qC g'}
  (hΦ : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) Φ)
  (hFs : F ≫ source qC g' = S ≫ Φ ≫ source qC g)

include hp hp₂ hqB hqB₂ hqC hf hf₂ hg ha hu hgS hS₁ hS₂ hΦ hFs in
/-- A map over `A₂` with the marked sources of a restricted linear functor is linear. -/
theorem isLinearFunctor_of_source (hF : F ≫ toAlgebra qC g' = toAlgebra qB₂ f₂) :
    IsLinearFunctor p₂ (toAlgebra qB₂ f₂) (toAlgebra qC g') F := by
  have := quasicategory_nDelta_one.{u}
  have hA := hp.isCoCartesianFibration
  have hA₂ := hp₂.isCoCartesianFibration
  have hBc := hqB.isCoCartesianFibration
  have hBc₂ := hqB₂.isCoCartesianFibration
  have hCc := hqC.isCoCartesianFibration
  refine ⟨hF, fun e he => ?_⟩
  obtain ⟨he₁, he₂⟩ := (hf₂.isCoCartesianEdge_module_iff hA₂ hBc₂ e).1 he
  refine (hgS.isCoCartesianEdge_module_iff hA₂ hCc _).2 ⟨?_, ?_⟩
  · rwa [← NatTrans.comp_app_apply, hF]
  · rw [← NatTrans.comp_app_apply, hFs, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    refine ((hg.isCoCartesianEdge_module_iff hA hCc _).1 (hΦ.2 _ ?_)).2
    refine (hf.isCoCartesianEdge_module_iff hA hBc _).2 ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, hS₁, NatTrans.comp_app_apply]
      exact ha.2 _ he₁
    · rw [← NatTrans.comp_app_apply, source_of_arrow hS₂, NatTrans.comp_app_apply]
      exact hu.2 _ he₂

include hp hp₂ hqB hqB₂ hqC hf hf₂ hg ha hu hgS hS₁ hS₂ hΦ hFs in
/-- A restricted colimit-preserving linear functor preserves colimits. -/
theorem preservesSmallColimits_of_source
    (hF : IsLinearFunctor p₂ (toAlgebra qB₂ f₂) (toAlgebra qC g') F)
    (huc : SSet.PreservesSmallColimits.{w} (fibreMap u' hu.1 (NDelta.corolla 1)))
    (hΦc : SSet.PreservesSmallColimits.{w} hΦ.underlying) :
    SSet.PreservesSmallColimits.{w} hF.underlying := by
  have := quasicategory_nDelta_one.{u}
  have := hqB.isCoCartesianFibration.1
  have := hqB₂.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := (hf.isLeftTensored_module hp hqB).isCoCartesianFibration.1
  have := (hf₂.isLeftTensored_module hp₂ hqB₂).isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have := (hgS.isLeftTensored_module hp₂ hqC).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p₂ (toAlgebra qB₂ f₂) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p₂ (toAlgebra qC g') : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre qB (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qB₂ (NDelta.corolla.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have hSp : S ≫ toAlgebra qB f ≫ p = toAlgebra qB₂ f₂ ≫ p₂ := by
    rw [← Category.assoc, hS₁, Category.assoc, ha.1]
  let S₀ : (tensoredUnderlying p₂ (toAlgebra qB₂ f₂) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra qB f) := fibreMap S hSp (NDelta.pt fun _ => ⦋0⦌)
  have hιC : (fibreSource hgS.1 0 : (tensoredUnderlying p₂ (toAlgebra qC g') : SSet.{u}) ⟶
      fibre qC (NDelta.corolla.{u} 1)) ≫ (fibre qC _).ι =
        (tensoredUnderlying p₂ (toAlgebra qC g')).ι ≫ source qC g' := fibreMapTo_ι _ _ _
  have hιC' : (fibreSource hg.1 0 : (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶
      fibre qC (NDelta.corolla.{u} 1)) ≫ (fibre qC _).ι =
        (tensoredUnderlying p (toAlgebra qC g)).ι ≫ source qC g := fibreMapTo_ι _ _ _
  have hιB : (fibreSource hf.1 0 : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⟶
      fibre qB (NDelta.corolla.{u} 1)) ≫ (fibre qB _).ι =
        (tensoredUnderlying p (toAlgebra qB f)).ι ≫ source qB f := fibreMapTo_ι _ _ _
  have hιB₂ : (fibreSource hf₂.1 0 : (tensoredUnderlying p₂ (toAlgebra qB₂ f₂) : SSet.{u}) ⟶
      fibre qB₂ (NDelta.corolla.{u} 1)) ≫ (fibre qB₂ _).ι =
        (tensoredUnderlying p₂ (toAlgebra qB₂ f₂)).ι ≫ source qB₂ f₂ := fibreMapTo_ι _ _ _
  have hS₀ι : S₀ ≫ (tensoredUnderlying p (toAlgebra qB f)).ι =
      (tensoredUnderlying p₂ (toAlgebra qB₂ f₂)).ι ≫ S := Subcomplex.lift_ι _ _
  have hS₀ : S₀ ≫ fibreSource hf.1 0 =
      fibreSource hf₂.1 0 ≫ fibreMap u' hu.1 (NDelta.corolla 1) := by
    refine (cancel_mono (fibre qB _).ι).1 ?_
    have h : fibreMap u' hu.1 (NDelta.corolla 1) ≫ (fibre qB _).ι = (fibre qB₂ _).ι ≫ u' :=
      Subcomplex.lift_ι _ _
    exact ((Category.assoc _ _ _).trans ((congrArg (S₀ ≫ ·) hιB).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hS₀ι).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (source_of_arrow hS₂)).trans
          (Category.assoc _ _ _).symm)))))).trans
      ((congrArg (· ≫ u') hιB₂).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h).symm.trans (Category.assoc _ _ _).symm)))
  have h₀ : hF.underlying ≫ fibreSource hgS.1 0 =
      S₀ ≫ hΦ.underlying ≫ fibreSource hg.1 0 := by
    refine (cancel_mono (fibre qC _).ι).1 ?_
    have hu₁ : hF.underlying ≫ (tensoredUnderlying p₂ (toAlgebra qC g')).ι =
        (tensoredUnderlying p₂ (toAlgebra qB₂ f₂)).ι ≫ F := rfl
    have hu₂ : hΦ.underlying ≫ (tensoredUnderlying p (toAlgebra qC g)).ι =
        (tensoredUnderlying p (toAlgebra qB f)).ι ≫ Φ := rfl
    simp only [Category.assoc, hιC, hιC']
    rw [reassoc_of% hu₁, hFs, reassoc_of% hu₂, reassoc_of% hS₀ι]
  refine preservesSmallColimits_of_comp_isEquivalence
    (isEquivalence_fibreSource hp₂ hqC hgS) ?_
  rw [h₀]
  refine PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_of_comp_isEquivalence (isEquivalence_fibreSource hp hqB hf) ?_)
    (PresentableObj.preservesSmallColimits_comp hΦc
      (isEquivalence_fibreSource hp hqC hg).preservesSmallColimits)
  rw [hS₀]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_fibreSource hp₂ hqB₂ hf₂).preservesSmallColimits huc

variable (hR₁ : R ≫ toAlgebra qC g = toAlgebra qC g' ≫ a) (hR₂ : R ≫ arrow qC g = arrow qC g')

include hp hp₂ hqB hqB₂ hqC hf hf₂ hg ha hu hgS hS₁ hS₂ hR₁ hR₂ in
/-- **Restriction of linear functors.** Colimit-preserving linear functors restrict along a
monoidal functor of sources that preserves small colimits and one of the acting
infinity-categories. -/
theorem exists_restriction (hg' : a ≫ g = g')
    (huc : SSet.PreservesSmallColimits.{w} (fibreMap u' hu.1 (NDelta.corolla 1))) :
    ∃ Res : (cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g) : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p₂ (toAlgebra qB₂ f₂) (toAlgebra qC g'),
      Res ≫ Subcomplex.ι _ ≫ (ihom _).map R =
        Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _ := by
  let M := leftModuleOfFunctor qB₂ f₂
  obtain ⟨L, hL⟩ : ∃ L, L = cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g) :=
    ⟨_, rfl⟩
  rw [← hL]
  let ev : leftModuleOfFunctor qB f ⊗ (L : SSet.{u}) ⟶ leftModuleOfFunctor qC g :=
    uncurry L.ι
  have hev : ev ≫ toAlgebra qC g = fst _ _ ≫ toAlgebra qB f :=
    uncurry_sections_comp (Subcomplex.homOfLE (hL.le.trans (inf_le_left.trans inf_le_left)))
  obtain ⟨G, hG, hGR⟩ := exists_lift_along hg' hR₁ hR₂
    (S ▷ (L : SSet.{u}) ≫ ev) (fst M _ ≫ toAlgebra qB₂ f₂)
    (by rw [Category.assoc, hev, whiskerRight_fst_assoc, hS₁, Category.assoc])
  have hv : ∀ x : (L : SSet.{u}) _⦋0⦌, ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g)
      ((homVertexEquiv _ _).symm x.1), SSet.PreservesSmallColimits.{w} h.underlying := by
    subst hL
    exact fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have hsrc : G ≫ source qC g' = S ▷ (L : SSet.{u}) ≫ ev ≫ source qC g := by
    have h₁ : R ≫ source qC g = source qC g' := by
      have := congrArg (· ≫ arrowEnd C 0) hR₂
      simpa only [source, selfTensored.source, arrow, Category.assoc] using this
    rw [← h₁, reassoc_of% hGR]
  obtain ⟨Res, hRes⟩ := exists_hom_linearFunctorsOn (p := p₂) (r := toAlgebra qB₂ f₂)
    (s := toAlgebra qC g')
    (P := fun F => ∃ h : IsLinearFunctor p₂ (toAlgebra qB₂ f₂) (toAlgebra qC g') F,
      SSet.PreservesSmallColimits.{w} h.underlying) G hG fun x => by
    obtain ⟨hΦ, hΦc⟩ := hv x
    have hFs : (lift (𝟙 M) (SSet.const x) ≫ G) ≫ source qC g' =
        S ≫ (homVertexEquiv _ _).symm x.1 ≫ source qC g := by
      rw [show (homVertexEquiv _ _).symm x.1 = lift (𝟙 _) (SSet.const x) ≫ ev from
        homVertexEquiv_symm_family L.ι x, Category.assoc, hsrc]
      simp only [← Category.assoc]
      refine congrArg (fun z => (z ≫ ev) ≫ source qC g) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [M]
    have hF := isLinearFunctor_of_source hp hp₂ hqB hqB₂ hqC hf hf₂ hg ha hu hgS hS₁ hS₂ hΦ hFs
      (by rw [Category.assoc, hG, lift_fst_assoc, Category.id_comp])
    exact ⟨hF, hF, preservesSmallColimits_of_source hp hp₂ hqB hqB₂ hqC hf hf₂ hg ha hu hgS hS₁
      hS₂ hΦ hFs hF huc hΦc⟩
  refine ⟨Res, uncurry_injective ?_⟩
  exact (congrArg uncurry (Category.assoc _ _ _).symm).trans ((uncurry_natural_right _ _).trans
    (((congrArg (· ≫ R) hRes).trans hGR).trans (uncurry_pre_app _ _ _).symm))

variable {qE : E ⟶ NDelta.{u} 1} {hB : B ⟶ E} {hB' : B₂ ⟶ E} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}
  {Φ₀ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
  {Ψ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p₂ (toAlgebra qB₂ f₂) (toAlgebra qC g')}

include hS₂ hR₂ in
/-- **The restricted transform.** An integral transform followed by restriction is the integral
transform of the restricted monoidal functors. -/
theorem isIntegralTransform_of_restricted (hf₂ : IsMonoidalFunctor p₂ qB₂ f₂)
    (hgS : IsMonoidalFunctor p₂ qC g') (hB₂ : IsMonoidalFunctor qB₂ qE hB')
    (hfu : f₂ ≫ u' = a ≫ f) (hg' : a ≫ g = g') (hBu : u' ≫ hB = hB')
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ₀)
    (hΨ : Ψ ≫ Subcomplex.ι _ ≫ (ihom _).map R =
      Φ₀ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _) :
    IsIntegralTransform p₂ qB₂ f₂ g' hB' hC h Ψ := by
  obtain ⟨-, -, -, hhC, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  let W := (deltaUnderlying 1 qE : SSet.{u})
  let V := uncurry (Φ₀ ≫ Subcomplex.ι _)
  let V' := uncurry (Ψ ≫ Subcomplex.ι _)
  have hVR : V' ≫ R = S ▷ W ≫ V :=
    (uncurry_natural_right _ _).symm.trans ((congrArg uncurry (Category.assoc _ _ _)).trans
      ((congrArg uncurry hΨ).trans ((congrArg uncurry (Category.assoc _ _ _).symm).trans
        (uncurry_pre_app _ _ _))))
  have harr : V' ≫ arrow qC g' = S ▷ W ≫ V ≫ arrow qC g := by
    rw [← hR₂, reassoc_of% hVR]
  have hsrc : V' ≫ source qC g' = S ▷ W ≫ V ≫ source qC g := by
    have := congrArg (· ≫ arrowEnd C 0) harr
    simpa only [source, selfTensored.source, arrow, Category.assoc] using this
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : transformData qB₂ f₂ hB' qE ⟶ transformData qB f hB qE,
      t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ S ▷ W ∧
        t ≫ pullback.snd _ _ = pullback.snd _ _ := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ S ▷ W) (pullback.snd _ _) ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [← pullback.condition, Category.assoc]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [W, Category.assoc, tensorHom_fst, whiskerRight_fst_assoc]
      rw [reassoc_of% hS₂, ← hBu, Functor.map_comp]
    · simp only [Category.assoc, tensorHom_snd, whiskerRight_snd_assoc, W]
  refine ⟨hf₂, hgS, hB₂, hhC, ?_, t ▷ Δ[1] ≫ ε, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [← hBu, reassoc_of% hfu, hfg, reassoc_of% hg']
  · rw [Category.assoc, ι₀_comp_assoc, hε₀, reassoc_of% ht₁]
    exact congrArg (pullback.fst _ _ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map hC) harr)).trans
        (by simp only [Category.assoc]; rfl)).symm
  · rw [ι₁_comp_assoc, hε₁, reassoc_of% ht₂]
  · rw [Category.assoc, hεo, whiskerRight_fst_assoc, reassoc_of% ht₂]
  · have hv := hεv (t.app _ z) (by
      rw [← NatTrans.comp_app_apply t, ht₂]
      exact hz)
    have hc : (source qC g).app _ (V.app _ ((pullback.fst _ _ :
        transformData qB f hB qE ⟶ _).app _ (t.app _ z))) =
        (source qC g').app _ (V'.app _ ((pullback.fst _ _ :
          transformData qB₂ f₂ hB' qE ⟶ _).app _ z)) := by
      rw [← NatTrans.comp_app_apply t, ht₁, ← NatTrans.comp_app_apply V',
        hsrc]
      simp only [NatTrans.comp_app_apply]
    have he : lift (SSet.const (t.app _ z)) (𝟙 Δ[1]) ≫ ε ≫ selfTensored.source qE =
        lift (SSet.const z) (𝟙 Δ[1]) ≫ (t ▷ Δ[1] ≫ ε) ≫ selfTensored.source qE := by
      rw [Category.assoc, lift_whiskerRight_assoc, const_comp]
    rw [hc, he] at hv
    exact hv

end IntegralKernel
