import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Target
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueInvariance
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects

/-!
# The integral transform exists

Let the monoidal functor `hC : C ⟶ E` have, as a map of infinity-categories tensored over `A`, a
linear functor back with a transformation over `A` to the identity whose components at underlying
objects exhibit values of a right adjoint.  Applying it to the families tensored with a kernel
gives the integral transform, whose value at a kernel and an object of `B` is that linear
functor at their tensor product.

## Main results

* `InfinityCat.exists_composite_over_fst`: transformations over a map of the base compose over it.
* `InfinityCat.exists_isIntegralTransform`: the integral transform.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- Two transformations over a map of the base that meet are two faces of a family of triangles
over it. -/
theorem exists_composite_over_fst {K X S : SSet.{u}} {q : X ⟶ S} [InnerFibration q]
    (α β : K ⊗ Δ[1] ⟶ X) (h : ι₁ ≫ α = ι₀ ≫ β) (a : K ⟶ S) (hα : α ≫ q = fst _ _ ≫ a)
    (hβ : β ≫ q = fst _ _ ≫ a) :
    ∃ γ : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ (2 : Fin 3) ≫ γ = α ∧
      K ◁ stdSimplex.δ (0 : Fin 3) ≫ γ = β ∧ γ ≫ q = fst _ _ ≫ a := by
  have e : ∀ i : Fin 2, K ◁ stdSimplex.δ i = fst K Δ[0] ≫
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := fun i => by
    ext k x
    · rfl
    · refine SSet.stdSimplex.ext _ _ fun j => ?_
      change i.succAbove (stdSimplex.asOrderHom x.2 j) = i.rev
      rw [Fin.fin_one_eq_zero (stdSimplex.asOrderHom x.2 j)]
      fin_cases i <;> rfl
  obtain ⟨φ, hφα, hφβ⟩ : ∃ φ : (Λ[2, 1] : SSet.{u}) ⟶ (ihom K).obj X,
      horn₂₁.ι₀₁ ≫ φ = curry α ∧ horn₂₁.ι₁₂ ≫ φ = curry β :=
    ⟨horn₂₁.isPushout.desc (curry α) (curry β) (by
        rw [← curry_natural_left, ← curry_natural_left, e 0, e 1, Category.assoc, Category.assoc]
        exact congrArg (fun z => curry (fst K Δ[0] ≫ z)) h),
      horn₂₁.isPushout.inl_desc _ _ _, horn₂₁.isPushout.inr_desc _ _ _⟩
  obtain ⟨ψ, hψ, hψq⟩ := exists_inner_horn_lift ((ihom K).map q) (n := 0) (i := 1) (by decide)
    (by decide) φ (curry (fst K Δ[2] ≫ a)) (horn₂₁.isPushout.hom_ext
      (by rw [← Category.assoc, hφα, horn.ι_ι_assoc, ← curry_natural_right, hα,
        ← curry_natural_left, whiskerLeft_fst_assoc])
      (by rw [← Category.assoc, hφβ, horn.ι_ι_assoc, ← curry_natural_right, hβ,
        ← curry_natural_left, whiskerLeft_fst_assoc]))
  refine ⟨uncurry ψ, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hψ]
    exact (congrArg uncurry hφα).trans (uncurry_curry _)
  · rw [← uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hψ]
    exact (congrArg uncurry hφβ).trans (uncurry_curry _)
  · rw [← uncurry_natural_right, hψq, uncurry_curry]

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

open leftModuleOfFunctor in
/-- **The integral transform exists.** -/
theorem exists_isIntegralTransform (hp : IsCoCartesianFibration p)
    (hE : IsCoCartesianFibration qE) (hC₀ : InnerFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (hhB : IsMonoidalFunctor qB qE hB) (hhC : IsMonoidalFunctor qC qE hC)
    (hfg : f ≫ hB = g ≫ hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    (hR : IsLinearFunctor p (toAlgebra qE (g ≫ hC)) (toAlgebra qC g) R)
    {κ : leftModuleOfFunctor qE (g ≫ hC) ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (κ₀ : ι₀ ≫ κ = R ≫ φ) (κ₁ : ι₁ ≫ κ = 𝟙 _)
    (hκ : κ ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qE (g ≫ hC))
    (hval : ∀ n, (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌) →
      IsRightAdjointValue hC hhC.1 ((source qC g).app _ (R.app _ n))
        (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ κ ≫ source qE (g ≫ hC))))
    {t : transformData qB f hB qE ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hts : t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE)
    {T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      leftModuleOfFunctor qE (g ≫ hC)}
    {H : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hT : T ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qB f)
    (hTK : ∀ K, IsLinearFunctor p (toAlgebra qB f) (toAlgebra qE (g ≫ hC))
      (lift (𝟙 _) (SSet.const K) ≫ T))
    (H₀ : ι₀ ≫ H = pullback.fst _ _ ≫ T) (H₁ : ι₁ ≫ H = t)
    (hH : H ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f)
    (hHi : IsInvertibleTransformation H)
    (hcolim : ∀ K, SSet.PreservesSmallColimits.{w} ((hTK K).comp hR).underlying) :
    ∃ Φ, uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
          (toAlgebra qC g)).ι) = T ≫ R ∧
      IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ := by
  have := hp.1
  have := hE.1
  have := hC₀
  have := (isIsofibration_toAlgebra (f := g ≫ hC) hp hE).2.2.1
  have hgE : (g ≫ hC) ≫ qE = p := by rw [Category.assoc, hhC.1, hg.1]
  -- the family of linear functors
  obtain ⟨Φ, hΦ⟩ := exists_hom_linearFunctorsOn (p := p) (r := toAlgebra qB f)
    (s := toAlgebra qC g)
    (P := fun F => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) F,
      SSet.PreservesSmallColimits.{w} h.underlying)
    (T ≫ R) (by rw [Category.assoc, hR.1, hT]) fun K => by
      rw [← Category.assoc]
      exact ⟨(hTK K).comp hR, _, hcolim K⟩
  have hΦ' : uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
      (toAlgebra qC g)).ι) = T ≫ R := hΦ
  refine ⟨Φ, hΦ', hf, hg, hhB, hhC, hfg, ?_⟩
  -- the composite over `A`
  let a : transformData qB f hB qE ⟶ A := pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f
  let D := transformData qB f hB qE
  have hRφ : R ≫ φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qE (g ≫ hC) := by rw [hφ, hR.1]
  have ht : t ≫ toAlgebra qE (g ≫ hC) = a := by rw [← H₁, Category.assoc, hH, ι₁_fst_assoc]
  obtain ⟨γ, hγ₂, hγ₀, hγ⟩ := exists_composite_over_fst (q := toAlgebra qE (g ≫ hC))
    (H ≫ R ≫ φ) (t ▷ Δ[1] ≫ κ)
    (by rw [reassoc_of% H₁, ι₀_comp_assoc, κ₀]) a
    (by simp only [Category.assoc, hRφ, hH, a])
    (by rw [Category.assoc, hκ, whiskerRight_fst_assoc, ht])
  let ε := D ◁ stdSimplex.δ (1 : Fin 3) ≫ γ
  have hε₀ : ι₀ ≫ ε = pullback.fst _ _ ≫ T ≫ R ≫ φ := by
    have h : ι₀ ≫ ε = ι₀ ≫ D ◁ stdSimplex.δ (2 : Fin 3) ≫ γ := by
      simp only [ε, ← Category.assoc, ι₀, lift_whiskerLeft, const_comp]
      refine congrArg (fun x => lift (𝟙 D) (SSet.const x) ≫ γ) ?_
      exact SSet.stdSimplex.ext _ _ fun i => rfl
    rw [h, hγ₂, reassoc_of% H₀]
  have hε₁ : ι₁ ≫ ε = t := by
    have h : ι₁ ≫ ε = ι₁ ≫ D ◁ stdSimplex.δ (0 : Fin 3) ≫ γ := by
      simp only [ε, ← Category.assoc, ι₁, lift_whiskerLeft, const_comp]
      refine congrArg (fun x => lift (𝟙 D) (SSet.const x) ≫ γ) ?_
      exact SSet.stdSimplex.ext _ _ fun i => rfl
    rw [h, hγ₀, ι₁_comp_assoc, κ₁, Category.comp_id]
  have hεA : ε ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ a := by
    rw [Category.assoc, hγ, whiskerLeft_fst_assoc]
  refine ⟨ε ≫ pullback.snd _ _, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Category.assoc, reassoc_of% hε₀]
    have : φ ≫ pullback.snd _ _ ≫ (selfTensored qE).ι =
        arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC := hφa
    rw [this]
    exact ((congrArg (fun k => pullback.fst _ _ ≫ k ≫ arrow qC g ≫
      (ihom (Δ[1] : SSet.{u})).map hC) hΦ').trans
        (congrArg (pullback.fst _ _ ≫ ·) (Category.assoc _ _ _))).symm
  · rw [← Category.assoc, hε₁, hts]
  · rw [Category.assoc, ← pullback.condition, ← toAlgebra, reassoc_of% hεA,
      transformData.snd_output_toOperad, ← hfg]
    simp only [a, Category.assoc]
  -- the components
  let n := t.app _ z
  have hn : (toAlgebra qE (g ≫ hC) ≫ p).app _ n = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [← snd_toBase hgE, ← NatTrans.comp_app_apply, reassoc_of% hts]
    simpa only [NatTrans.comp_app_apply] using hz
  have ha : p.app _ (a.app _ z) = NDelta.pt (fun _ => ⦋0⦌) := by
    rw [← ht, NatTrans.comp_app_apply, ← NatTrans.comp_app_apply _ p]
    exact hn
  have hbase : ∀ {K : SSet.{u}} (x : K ⟶ leftModuleOfFunctor qE (g ≫ hC)),
      x ≫ toAlgebra qE (g ≫ hC) = SSet.const (a.app _ z) →
      x ≫ source qE (g ≫ hC) ≫ qE = SSet.const (NDelta.corolla.{u} 1) := fun x hx => by
    rw [source_comp hgE, Category.assoc, reassoc_of% hx, ← Category.assoc, const_comp, const_comp,
      ha]
    exact congrArg SSet.const (NDelta.addMarked_pt.{u} 0)
  let σ : Δ[2] ⟶ E := lift (SSet.const z) (𝟙 _) ≫ γ ≫ source qE (g ≫ hC)
  have hface : ∀ i : Fin 3, stdSimplex.δ i ≫ σ =
      lift (SSet.const z) (𝟙 _) ≫ D ◁ stdSimplex.δ i ≫ γ ≫ source qE (g ≫ hC) := fun i => by
    simp only [σ, ← Category.assoc]
    refine congrArg (fun k => (k ≫ γ) ≫ source qE (g ≫ hC))
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [D]
  let m := squareToTopTriangle.{u}
  have hm₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ m =
      stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have hm₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ m =
      stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have hm₂ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ m =
      stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have hm₃ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ m =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have hend : ∀ i : Fin 2,
      (lift (SSet.const z) (𝟙 Δ[1]) ≫ H).app _ (stdSimplex.obj₀Equiv.symm i) =
        (lift (𝟙 D) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app _ z := fun i => by
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) z (stdSimplex.obj₀Equiv.symm i)
    · exact (SSet.const_app_vertex (Z := D) (stdSimplex.obj₀Equiv.symm i) z).symm
  let d : Δ[1] ⟶ C := lift (SSet.const z) (𝟙 _) ≫ H ≫ R ≫ source qC g
  refine (hval n hn).of_square d (m ≫ σ) (σ.app _ (stdSimplex.obj₀Equiv.symm 2)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · simp only [d, Category.assoc]
    rw [source_comp hg.1, Category.assoc, reassoc_of% hR.1, reassoc_of% hH, lift_fst_assoc]
    simp only [← Category.assoc, const_comp]
    refine congrArg SSet.const (Eq.trans ?_ (NDelta.addMarked_pt.{u} 0))
    exact congrArg ((NDelta.addMarked.{u}).app _) ha
  · simp only [σ, Category.assoc]
    rw [← Category.assoc _ γ, hbase (lift (SSet.const z) (𝟙 _) ≫ γ)
      (by rw [Category.assoc, hγ, lift_fst_assoc, const_comp]), comp_const]
  · rw [reassoc_of% hm₂, hface, reassoc_of% hγ₂]
    simp only [d, Category.assoc]
    rw [IsMonoidalFunctor.moduleMap_source hφa]
  · rw [reassoc_of% hm₃, const_comp]
  · refine Eq.trans ?_ (congrArg (fun k : leftModuleOfFunctor qB f ⊗
      (deltaUnderlying 1 qE : SSet.{u}) ⟶ leftModuleOfFunctor qC g => (source qC g).app (op ⦋0⦌)
        (k.app _ ((pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ z))) hΦ').symm
    exact congrArg (fun x => (source qC g).app _ (R.app _ x))
      ((hend 0).trans (congrArg (fun k : D ⟶ _ => k.app (op ⦋0⦌) z) H₀))
  · exact congrArg (fun x => (source qC g).app _ (R.app _ x))
      ((hend 1).trans (congrArg (fun k : D ⟶ _ => k.app (op ⦋0⦌) z) H₁))
  · rw [reassoc_of% hm₀, hface, Equiv.symm_apply_apply]
    simp only [ε, Category.assoc]
    rfl
  · rw [reassoc_of% hm₁, hface, reassoc_of% hγ₀, Equiv.symm_apply_apply]
    simp only [← Category.assoc, lift_whiskerRight, const_comp]
    rfl
  · refine isInvertibleEdge_of_edge_eq ?_ ((hHi z).map (R ≫ source qC g))
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    simp only [d, Category.assoc]

end InfinityCat
