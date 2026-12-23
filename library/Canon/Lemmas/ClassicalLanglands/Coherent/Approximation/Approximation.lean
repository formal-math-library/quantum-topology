import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.FlatModel
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Proper
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Spreading

/-!
# Noetherian approximation of proper flat families of modules

A proper scheme of finite presentation over a ring, with a finitely presented module flat over
the ring, is the base change of a proper scheme over a finitely generated, hence Noetherian,
subring with a coherent module flat over that subring.

## Main results

* `GLCoherent.exists_noetherian_model`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace GLCoherent

open AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The base change to the limit, seen over a later stage. -/
theorem isPullback_lift_stage {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {i j : I} (h : j ⟶ i) {P X : Scheme.{u}} {p : P ⟶ D.obj i} {f : X ⟶ c.pt} {ψ : X ⟶ P}
    (sq : IsPullback f ψ (c.π.app i) p) :
    IsPullback f (pullback.lift (f ≫ c.π.app j) ψ (by rw [Category.assoc, c.w, sq.w]))
      (c.π.app j) (pullback.fst (D.map h) p) :=
  IsPullback.of_bot (by simpa using sq) (by simp) (IsPullback.of_hasPullback _ _)

/-- Flatness over the base only depends on the module up to isomorphism. -/
theorem isFlatOver_of_iso {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    {M N : X.Modules} [M.IsQuasicoherent] (e : M ≅ N) (hM : IsFlatOverSpec f M) :
    IsFlatOverSpec f N := by
  have := isQuasicoherent_of_iso e
  refine isFlatOver_of_flat_sections f fun x => ?_
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  let := sectionsModuleOver f M U
  let := sectionsModuleOver f N U
  refine ⟨U, hU, hx, ?_⟩
  have := flat_sections_of_isFlatOver f hM hU
  exact Module.Flat.of_linearEquiv (M := Γ(M, U))
    ((AddEquiv.ofBijective (e.hom.app U).hom
      (ConcreteCategory.bijective_of_isIso (e.hom.app U))).toLinearEquiv
      fun a y => Hom.app_smul e.hom (baseToSections f U a) y).symm

/-- A proper scheme of finite presentation over a ring, with a finitely presented module flat
over the ring, comes by base change from a proper scheme over a finitely generated subring with a
coherent module flat over that subring. -/
theorem exists_noetherian_model {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    [IsProper f] [LocallyOfFinitePresentation f] (F : X.Modules)
    [SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) F] (hF : IsFlatOverSpec f F) :
    ∃ (S : FGSubalgebra A) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of S.1)) (ψ : X ⟶ X₀)
      (F₀ : X₀.Modules), IsProper f₀ ∧
        IsPullback f ψ (Spec.map (CommRingCat.ofHom S.1.val.toRingHom)) f₀ ∧
        coherent F₀ ∧ IsFlatOverSpec f₀ F₀ ∧ Nonempty ((Scheme.Modules.pullback ψ).obj F₀ ≅ F) := by
  obtain ⟨T₀, P, p, ψ, hp, hPc, hPq, sq⟩ := hasStageModel_subring f
  -- separated, then proper
  obtain ⟨T₁, h₁, hsep⟩ :=
    exists_stage_isSeparated (subringDiagram A) (subringCone A) (isLimitSubringCone A) p sq
  have sq₁ := isPullback_lift_stage (subringDiagram A) (subringCone A) h₁ sq
  obtain ⟨T₂, h₂, hprop⟩ := exists_stage_isProper (pullback.fst ((subringDiagram A).map h₁) p) sq₁
  have sq₂ := isPullback_lift_stage (subringDiagram A) (subringCone A) h₂ sq₁
  let P₂ := pullback ((subringDiagram A).map h₂) (pullback.fst ((subringDiagram A).map h₁) p)
  let p₂ : P₂ ⟶ (subringDiagram A).obj T₂ := pullback.fst _ _
  have : IsProper p₂ := hprop
  have : CompactSpace P₂ := QuasiCompact.compactSpace_of_compactSpace p₂
  -- the module descends
  have hN (j : Over T₂) :
      AlgebraicGeometry.IsNoetherian ((baseDiagram (subringDiagram A) p₂).obj j) := by
    have : IsLocallyNoetherian ((subringDiagram A).obj j.left) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of j.left.unop.1)))
    have : IsLocallyNoetherian ((baseDiagram (subringDiagram A) p₂).obj j) :=
      LocallyOfFiniteType.isLocallyNoetherian
        (pullback.fst ((subringDiagram A).map j.hom) p₂)
    exact ⟨⟩
  let e : Cone (baseDiagram (subringDiagram A) p₂) :=
    (baseCone (subringDiagram A) (subringCone A) p₂).extend sq₂.isoPullback.hom
  have he : IsLimit e := IsLimit.ofIsoLimit
    (isLimitBaseCone (subringDiagram A) (subringCone A) p₂ (isLimitSubringCone A))
    (Cone.ext sq₂.isoPullback.symm fun j => by simp [e])
  have : SheafOfModules.IsFinitePresentation.{u} (R := e.pt.ringCatSheaf) F :=
    ‹SheafOfModules.IsFinitePresentation.{u} (R := X.ringCatSheaf) F›
  obtain ⟨j, F₁, hF₁, ⟨i₁⟩⟩ := exists_stage_coherent_model _ e he F
  let p₃ := pullback.fst ((subringDiagram A).map j.hom) p₂
  let ψ₃ : X ⟶ pullback ((subringDiagram A).map j.hom) p₂ := e.π.app j
  have sq₃ : IsPullback f ψ₃ ((subringCone A).π.app j.left) p₃ := by
    convert! isPullback_lift_stage (subringDiagram A) (subringCone A) j.hom sq₂ using 1
    apply pullback.hom_ext
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      simp [ψ₃, e]
      exact sq₂.isoPullback_hom_fst_assoc _
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      simp [ψ₃, e]
      exact sq₂.isoPullback_hom_snd
  -- flatness descends
  have := hF₁.1
  have := isQuasicoherent_pullback_obj ψ₃ F₁
  have := isQuasicoherent_of_isFinitePresentation F
  obtain ⟨T₄, h₄, hflat⟩ := exists_stage_isFlatOver sq₃ F₁ hF₁ (isFlatOver_of_iso f i₁.symm hF)
  have sq₄ := isPullback_lift_stage (subringDiagram A) (subringCone A) h₄ sq₃
  let ψ₄ := pullback.lift (f ≫ (subringCone A).π.app T₄) ψ₃
    (by rw [Category.assoc, (subringCone A).w, sq₃.w]) (f := (subringDiagram A).map h₄) (g := p₃)
  refine ⟨T₄.unop, _, pullback.fst ((subringDiagram A).map h₄) p₃, ψ₄, _, inferInstance, sq₄,
    coherent_pullback _ hF₁, hflat, ⟨?_⟩⟩
  exact (pullbackComp ψ₄ (pullback.snd _ _)).app F₁ ≪≫
    (pullbackCongr (pullback.lift_snd _ _ _)).app F₁ ≪≫ i₁

end GLCoherent
