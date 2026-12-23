import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Existence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.CompositeValue

/-!
# Integral transforms followed by a linear right adjoint

Let monoidal functors `hC : C ⟶ D` and `hD : D ⟶ E` be composable under `A`.  An integral
transform into `D`, followed by a linear functor back to `C` whose counit gives values of a right
adjoint of `hC`, is the integral transform of the composite `hC ≫ hD`.

## Main results

* `IntegralKernel.isIntegralTransform_comp`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace IntegralKernel

variable {A B C D E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ D} {hD : D ⟶ E}
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qD (g ≫ hC)}
  {R : leftModuleOfFunctor qD (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
  {κ : leftModuleOfFunctor qD (g ≫ hC) ⊗ Δ[1] ⟶ leftModuleOfFunctor qD (g ≫ hC)}
  {h : hD ≫ qE = qD}
  {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qD (g ≫ hC))}

/-- The transformation of an integral transform, as one of objects of `E` tensored over `A`. -/
theorem exists_transformation_module (hfg : f ≫ hB = (g ≫ hC) ≫ hD)
    {ε : transformData qB f hB qE ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u})}
    (hεo : ε ≫ selfTensored.toOperad qE =
      fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toOperad qE) :
    ∃ H : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE ((g ≫ hC) ≫ hD),
      H ≫ toAlgebra qE ((g ≫ hC) ≫ hD) =
          fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f ∧
        H ≫ pullback.snd _ _ = ε := by
  refine ⟨pullback.lift (fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f) ε ?_,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  rw [hεo, transformData.snd_output_toOperad, hfg]
  simp only [Category.assoc]

/-- **Transforms followed by a linear right adjoint.** -/
theorem isIntegralTransform_comp (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hqD : IsDeltaMonoidal 1 qD) (hqE : IsDeltaMonoidal 1 qE) (hg : IsMonoidalFunctor p qC g)
    (hhC : IsMonoidalFunctor qC qD hC)
    (hφa : φ ≫ arrow qD (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (κ₀ : ι₀ ≫ κ = R ≫ φ) (κ₁ : ι₁ ≫ κ = 𝟙 _)
    (hκ : κ ≫ toAlgebra qD (g ≫ hC) = fst _ _ ≫ toAlgebra qD (g ≫ hC))
    (hval : ∀ n, (toAlgebra qD (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1 ((source qC g).app _ (R.app _ n))
        (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ κ ≫ source qD (g ≫ hC))))
    (h₁₂ : (hC ≫ hD) ≫ qE = qC)
    (hF : ∃ (_ : Quasicategory (deltaUnderlying 1 qC : SSet.{u}))
      (_ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}))
      (G : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qC),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, ‹_›⟩) (D := ⟨_, ‹_›⟩)
        (ObjectProperty.homMk (fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla 1)))
        (ObjectProperty.homMk G)))
    (hΦ : IsIntegralTransform p qB f (g ≫ hC) hB hD h Φ)
    {Φ' : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    (hΦ' : Φ' ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map R) :
    IsIntegralTransform p qB f g hB (hC ≫ hD) h₁₂ Φ' := by
  obtain ⟨hf, hgD, hhB, hhD, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  have hcomp : IsMonoidalFunctor qC qE (hC ≫ hD) :=
    ⟨h₁₂, fun e he => hhD.2 _ (hhC.2 e he)⟩
  refine ⟨hf, hg, hhB, hcomp, by rw [hfg, Category.assoc], ?_⟩
  have := quasicategory_nDelta_one.{u}
  have hEc := hqE.isCoCartesianFibration
  have := hqC.isCoCartesianFibration.1
  have := hqD.isCoCartesianFibration.1
  have := hEc.1
  have := (isIsofibration_toAlgebra (f := (g ≫ hC) ≫ hD) hp.isCoCartesianFibration hEc).2.2.1
  obtain ⟨W, hW, hWa⟩ := hhD.exists_moduleMap (g ≫ hC)
  obtain ⟨H, hH, hHs⟩ := exists_transformation_module hfg hεo
  let X := transformData qB f hB qE
  let V := uncurry (Φ ≫ Subcomplex.ι _)
  let x : X ⟶ leftModuleOfFunctor qD (g ≫ hC) := pullback.fst _ _ ≫ V
  let a : X ⟶ A := pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f
  have hV : V ≫ toAlgebra qD (g ≫ hC) = fst _ _ ≫ toAlgebra qB f :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  have hx : x ≫ toAlgebra qD (g ≫ hC) = a := by
    simp only [x, a, Category.assoc, hV]
  have hV' : uncurry (Φ' ≫ Subcomplex.ι _) = V ≫ R :=
    (congrArg uncurry (hΦ'.trans (Category.assoc _ _ _).symm)).trans (uncurry_natural_right _ _)
  have hmeet : ι₁ ≫ x ▷ Δ[1] ≫ κ ≫ W = ι₀ ≫ H := by
    rw [ι₁_comp_assoc, reassoc_of% κ₁]
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE).ι).1 ?_)
    · refine ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hW).trans hx)).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hH).trans (ι₀_fst_assoc _ _))).symm
    · simp only [Category.assoc]
      rw [reassoc_of% hHs, hε₀]
      exact (congrArg (x ≫ ·) hWa).trans (Category.assoc _ _ _)
  obtain ⟨γ, hγ₂, hγ₀, hγ⟩ := exists_composite_over_fst
    (q := toAlgebra qE ((g ≫ hC) ≫ hD)) (x ▷ Δ[1] ≫ κ ≫ W) H hmeet a
    (by simp only [Category.assoc, hW, hκ, whiskerRight_fst_assoc, hx])
    (by rw [hH])
  let ε' := X ◁ stdSimplex.δ (1 : Fin 3) ≫ γ
  have e₀ : ι₀ ≫ ε' = x ≫ R ≫ φ ≫ W := by
    have h : ι₀ ≫ ε' = ι₀ ≫ X ◁ stdSimplex.δ (2 : Fin 3) ≫ γ := by
      simp only [ε', ← Category.assoc, ι₀, lift_whiskerLeft, const_comp]
      refine congrArg (fun y => lift (𝟙 X) (SSet.const y) ≫ γ) ?_
      exact SSet.stdSimplex.ext _ _ fun i => rfl
    rw [h, hγ₂, ι₀_comp_assoc, reassoc_of% κ₀]
  have e₁ : ι₁ ≫ ε' = ι₁ ≫ H := by
    have h : ι₁ ≫ ε' = ι₁ ≫ X ◁ stdSimplex.δ (0 : Fin 3) ≫ γ := by
      simp only [ε', ← Category.assoc, ι₁, lift_whiskerLeft, const_comp]
      refine congrArg (fun y => lift (𝟙 X) (SSet.const y) ≫ γ) ?_
      exact SSet.stdSimplex.ext _ _ fun i => rfl
    rw [h, hγ₀]
  have eA : ε' ≫ toAlgebra qE ((g ≫ hC) ≫ hD) = fst _ _ ≫ a := by
    rw [Category.assoc, hγ, whiskerLeft_fst_assoc]
  refine ⟨ε' ≫ pullback.snd _ _, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Category.assoc, reassoc_of% e₀]
    have hW' : W ≫ pullback.snd _ _ ≫ (selfTensored qE).ι =
        arrow qD (g ≫ hC) ≫ (ihom (Δ[1] : SSet.{u})).map hD := hWa
    rw [hW', reassoc_of% hφa, hV', Functor.map_comp]
    simp only [x, Category.assoc]
  · rw [← Category.assoc, e₁, Category.assoc, hHs, hε₁]
  · rw [Category.assoc, ← pullback.condition, ← toAlgebra, reassoc_of% eA,
      transformData.snd_output_toOperad, hfg]
    simp only [a, X, Category.assoc]
  -- the components
  have hgE : IsMonoidalFunctor p qE ((g ≫ hC) ≫ hD) :=
    ⟨by rw [Category.assoc, hhD.1, hgD.1], fun e he => hhD.2 _ (hgD.2 e he)⟩
  have ha : p.app _ (a.app _ z) = NDelta.pt (fun _ => ⦋0⦌) := by
    have e : (pullback.snd _ _ : X ⟶ transformSquares qE) ≫ transformSquares.output qE ≫
        selfTensored.toBase qE = a ≫ p := by
      rw [selfTensored.toBase, reassoc_of% transformData.snd_output_toOperad, reassoc_of% hfg,
        ← Category.assoc g hC, ← hgE.1]
      simp only [a, Category.assoc]
    rw [← NatTrans.comp_app_apply a p, ← e]
    simpa only [NatTrans.comp_app_apply] using hz
  let n := x.app _ z
  have hn : (toAlgebra qD (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [← NatTrans.comp_app_apply x, reassoc_of% hx, NatTrans.comp_app_apply]
    exact ha
  have hbase : ∀ {K : SSet.{u}} (y : K ⟶ leftModuleOfFunctor qE ((g ≫ hC) ≫ hD)),
      y ≫ toAlgebra qE ((g ≫ hC) ≫ hD) = SSet.const (a.app _ z) →
      y ≫ source qE ((g ≫ hC) ≫ hD) ≫ qE = SSet.const (NDelta.corolla.{u} 1) := fun y hy => by
    refine (congrArg (y ≫ ·) (source_comp hgE.1)).trans ?_
    rw [← Category.assoc y, ← Category.assoc y, hy, const_comp, const_comp, ha]
    exact congrArg SSet.const (NDelta.addMarked_pt.{u} 0)
  let σ : Δ[2] ⟶ E := lift (SSet.const z) (𝟙 _) ≫ γ ≫ source qE ((g ≫ hC) ≫ hD)
  have hface : ∀ i : Fin 3, stdSimplex.δ i ≫ σ =
      lift (SSet.const z) (𝟙 _) ≫ X ◁ stdSimplex.δ i ≫ γ ≫ source qE ((g ≫ hC) ≫ hD) :=
    fun i => by
      simp only [σ, ← Category.assoc]
      refine congrArg (fun k => (k ≫ γ) ≫ source qE ((g ≫ hC) ≫ hD))
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [X]
  have hcomp := isRightAdjointValue_comp h₁₂ hF (hval n hn) (hεv z hz) ?_ σ ?_ ?_ ?_
  · refine (congrArg₂ (IsRightAdjointValue (hC ≫ hD) h₁₂) ?_ ?_).mp hcomp
    · rw [hV', NatTrans.comp_app_apply]
      rfl
    · rw [hface]
      simp only [ε', Category.assoc]
      rfl
  · rw [δ_yonedaEquiv_eq_app]
    refine congrArg ((source qD (g ≫ hC)).app _) ?_
    refine Eq.trans ?_ (congrArg (fun k : leftModuleOfFunctor qD (g ≫ hC) ⟶ _ =>
      k.app (op ⦋0⦌) n) κ₁)
    refine congrArg (κ.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) n _
    · exact (SSet.const_app_vertex (Z := leftModuleOfFunctor qD (g ≫ hC))
        (stdSimplex.obj₀Equiv.symm 1) n).symm
  · simp only [σ, Category.assoc]
    rw [← Category.assoc _ γ, hbase (lift (SSet.const z) (𝟙 _) ≫ γ)
      (by rw [Category.assoc, hγ, lift_fst_assoc, const_comp])]
  · rw [hface, reassoc_of% hγ₂, Equiv.symm_apply_apply,
      IsMonoidalFunctor.moduleMap_source hWa, lift_whiskerRight_assoc, const_comp]
    simp only [Category.assoc]
    rfl
  · rw [hface, reassoc_of% hγ₀, Equiv.symm_apply_apply]
    simp only [leftModuleOfFunctor.source, reassoc_of% hHs]

end IntegralKernel
