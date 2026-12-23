/-
Identity expansions and associators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityExpansionRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit

/-!
# Identity expansions and associators

Expanding an identity sector by two further defects one after the other is expanding it by their
composite, up to the associators, as soon as the presentations of the fused vacuum sectors are
associative.

## Main results

* `FieldTheoryResults.ConformalNets.IsLeftIdentityExpansion.assoc`,
  `FieldTheoryResults.ConformalNets.IsRightIdentityExpansion.assoc`: the two laws.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : Operations} {A B C N : FiniteNet} {c : ℝ → ℝ} {hc : IsGapCollapse c}
  {D : Defect A B} {E : Defect B C} {F : Defect C N}
  {cDE : O.VacuumPresentation D E} {cEF : O.VacuumPresentation E F}
  {c₁ : O.VacuumPresentation (O.comp D E) F} {c₂ : O.VacuumPresentation D (O.comp E F)}

/-- **Left identity expansions commute with the associators.** -/
theorem IsLeftIdentityExpansion.assoc (hT : Operations.IsAssociativeTriple cDE cEF c₁ c₂)
    {a : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {a₁ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.leftUnit (O.comp D E)).sector.space}
    {a₂ : (O.vacuum (O.comp (O.comp D E) F)).sector.space ≃ₗᵢ[ℂ]
      (O.leftUnit (O.comp (O.comp D E) F)).sector.space}
    {a₃ : (O.vacuum (O.comp D (O.comp E F))).sector.space ≃ₗᵢ[ℂ]
      (O.leftUnit (O.comp D (O.comp E F))).sector.space}
    (ha : IsLeftTwist O hc a) (ha₁ : IsLeftTwist O hc a₁)
    {i₁ : (⟨A, C, _, _, O.whiskerRight (O.leftUnit D) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, O.leftUnit (O.comp D E)⟩}
    (hi₁ : IsLeftIdentityExpansion cDE a a₁ (SectorHom.toCLM i₁))
    {i₂ : (⟨A, N, _, _, O.whiskerRight (O.leftUnit (O.comp D E)) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.leftUnit (O.comp (O.comp D E) F)⟩}
    (hi₂u : SectorObj.upperFunctor.map i₂ =
      (O.compAssociator (Defect.identity A) (O.comp D E) F).hom)
    (hi₂l : SectorObj.lowerFunctor.map i₂ = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hi₂ : IsLeftIdentityExpansion c₁ a₁ a₂ (SectorHom.toCLM i₂))
    {i₃ : (⟨A, N, _, _, O.whiskerRight (O.leftUnit D) (O.comp E F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.leftUnit (O.comp D (O.comp E F))⟩}
    (hi₃u : SectorObj.upperFunctor.map i₃ =
      (O.compAssociator (Defect.identity A) D (O.comp E F)).hom)
    (hi₃l : SectorObj.lowerFunctor.map i₃ = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hi₃ : IsLeftIdentityExpansion c₂ a a₃ (SectorHom.toCLM i₃))
    {k : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight (O.leftUnit D) E) F⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerRight (O.leftUnit (O.comp D E)) F⟩}
    (hku : Operations.IsFusedFirst O (O.compAssociator (Defect.identity A) D E).hom F
      (SectorObj.upperFunctor.map k))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hk : IsHorizontalValue (O.rightFusion (O.whiskerRight (O.leftUnit D) E) F)
      (O.rightFusion (O.leftUnit (O.comp D E)) F) i₁ (SectorHom.id ⟨C, N, F, F, O.vacuum F⟩)
      (SectorHom.toCLM k))
    {m : (⟨A, N, _, _, O.leftUnit (O.comp (O.comp D E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.leftUnit (O.comp D (O.comp E F))⟩}
    (hmu : Operations.IsFusedSecond O (Defect.identity A) (O.compAssociator D E F).hom
      (SectorObj.upperFunctor.map m))
    (hml : SectorObj.lowerFunctor.map m = (O.compAssociator D E F).hom)
    (hm : ∀ v, SectorHom.toCLM m (a₂ v) =
      a₃ (SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) v)) :
    k ≫ i₂ ≫ m = (Operations.whiskerCompositeRight (O.leftUnit D) cEF).hom ≫ i₃ := by
  obtain ⟨hw₁, hw₂, hW⟩ :=
    (Operations.exists_whiskerCompositeRight (O.leftUnit D) cEF).choose_spec
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hi₂u, hi₃u]
    exact (Operations.compAssociator_pentagon hku hmu).symm.trans (congrArg (· ≫ _) hw₁.symm)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hkl, hi₂l, hi₃l, hml]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans
      ((Category.comp_id _).symm.trans (congrArg (· ≫ _) hw₂.symm))
  obtain ⟨W, hk⟩ := hk
  obtain rfl := hk.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  refine ext_of_triples (O.rightFusion (O.leftUnit D) E)
    (O.rightFusion (O.whiskerRight (O.leftUnit D) E) F) fun ξ η θ ζ hθ => ?_
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule,
      ∀ v, ξ.1 v = a (ξ₀.1 v) :=
    ⟨(O.middle B).boundedVectorsComp (X := (O.leftUnit D).sector.firstBimodule)
      (X' := (O.vacuum D).sector.firstBimodule)
      (a.symm.toContinuousLinearEquiv :
        (O.leftUnit D).sector.space →L[ℂ] (O.vacuum D).sector.space)
      (fun n => ContinuousLinearMap.ext fun v => a.injective <| (a.apply_symm_apply _).trans
        ((congrArg ((O.leftUnit D).sector.firstBimodule.right n).unop
          (a.apply_symm_apply v)).symm.trans (ha.comp_right n (a.symm v)).symm)) ξ,
      fun v => (a.apply_symm_apply _).symm⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_pairVector cDE ξ₀ η
  obtain ⟨θ₁, hθ₁⟩ := exists_boundedVector_transfer ha₁.comp_right θ₀
  have h₁ : ∀ v, θ₁.1 v = SectorHom.toCLM i₁ (θ.1 v) := fun v =>
    (hθ₁ v).trans ((congrArg a₁ (hθ₀ v)).trans
      ((hi₁ ξ₀ ξ _ hξ₀).symm.trans (congrArg (SectorHom.toCLM i₁) (hθ v)).symm))
  have e₁ : SectorHom.toCLM k ((O.rightFusion (O.whiskerRight (O.leftUnit D) E) F).iso
        ((O.rightFusion (O.whiskerRight (O.leftUnit D) E) F).product.tmul θ ζ)) =
      (O.rightFusion (O.leftUnit (O.comp D E)) F).iso
        ((O.rightFusion (O.leftUnit (O.comp D E)) F).product.tmul θ₁ ζ) :=
    (LinearIsometryEquiv.symm_apply_eq _).1 (hk.map_tmul θ θ₁ ζ h₁)
  show SectorHom.toCLM m (SectorHom.toCLM i₂ (SectorHom.toCLM k _)) =
    SectorHom.toCLM i₃ (SectorHom.toCLM (Operations.whiskerCompositeRight (O.leftUnit D) cEF).hom _)
  refine ((congrArg (fun z => SectorHom.toCLM m (SectorHom.toCLM i₂ z)) e₁).trans
    ((congrArg (SectorHom.toCLM m) (hi₂ θ₀ θ₁ ζ hθ₁)).trans ((hm _).trans ?_))).trans
    ((congrArg (SectorHom.toCLM i₃) (hW ξ η θ ζ hθ)).trans (hi₃ ξ₀ ξ _ hξ₀)).symm
  exact congrArg a₃ (hT ξ₀ η θ₀ ζ hθ₀)

/-- **Right identity expansions commute with the associators.** -/
theorem IsRightIdentityExpansion.assoc (hT : Operations.IsAssociativeTriple cDE cEF c₁ c₂)
    {b : (O.vacuum F).sector.space ≃ₗᵢ[ℂ] (O.rightUnit F).sector.space}
    {b₁ : (O.vacuum (O.comp E F)).sector.space ≃ₗᵢ[ℂ] (O.rightUnit (O.comp E F)).sector.space}
    {b₂ : (O.vacuum (O.comp (O.comp D E) F)).sector.space ≃ₗᵢ[ℂ]
      (O.rightUnit (O.comp (O.comp D E) F)).sector.space}
    {b₃ : (O.vacuum (O.comp D (O.comp E F))).sector.space ≃ₗᵢ[ℂ]
      (O.rightUnit (O.comp D (O.comp E F))).sector.space}
    {i₁ : (⟨B, N, _, _, O.whiskerLeft E (O.rightUnit F)⟩ : SectorObj) ⟶
      ⟨B, N, _, _, O.rightUnit (O.comp E F)⟩}
    (hi₁l : SectorObj.lowerFunctor.map i₁ = 𝟙 (⟨B, N, O.comp E F⟩ : DefectObj))
    (hi₁ : IsRightIdentityExpansion cEF b b₁ (SectorHom.toCLM i₁))
    {i₂ : (⟨A, N, _, _, O.whiskerLeft D (O.rightUnit (O.comp E F))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.rightUnit (O.comp D (O.comp E F))⟩}
    (hi₂u : SectorObj.upperFunctor.map i₂ =
      (O.compAssociator D (O.comp E F) (Defect.identity N)).inv)
    (hi₂l : SectorObj.lowerFunctor.map i₂ = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hi₂ : IsRightIdentityExpansion c₂ b₁ b₃ (SectorHom.toCLM i₂))
    {i₃ : (⟨A, N, _, _, O.whiskerLeft (O.comp D E) (O.rightUnit F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.rightUnit (O.comp (O.comp D E) F)⟩}
    (hi₃u : SectorObj.upperFunctor.map i₃ =
      (O.compAssociator (O.comp D E) F (Defect.identity N)).inv)
    (hi₃l : SectorObj.lowerFunctor.map i₃ = 𝟙 (⟨A, N, O.comp (O.comp D E) F⟩ : DefectObj))
    (hi₃ : IsRightIdentityExpansion c₁ b b₂ (SectorHom.toCLM i₃))
    {g : (⟨A, N, O.comp D (O.comp (O.comp E F) (Defect.identity N))⟩ : DefectObj) ≅
      ⟨A, N, O.comp D (O.comp E (O.comp F (Defect.identity N)))⟩}
    (hg : Operations.IsFusedSecond O D (O.compAssociator E F (Defect.identity N)).hom g.hom)
    {l : (⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E (O.rightUnit F))⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.whiskerLeft D (O.rightUnit (O.comp E F))⟩}
    (hlu : SectorObj.upperFunctor.map l = g.inv)
    (hll : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, N, O.comp D (O.comp E F)⟩ : DefectObj))
    (hl : IsHorizontalValue (O.leftFusion D (O.whiskerLeft E (O.rightUnit F)))
      (O.leftFusion D (O.rightUnit (O.comp E F))) (SectorHom.id ⟨A, B, D, D, O.vacuum D⟩) i₁
      (SectorHom.toCLM l))
    {m : (⟨A, N, _, _, O.rightUnit (O.comp (O.comp D E) F)⟩ : SectorObj) ⟶
      ⟨A, N, _, _, O.rightUnit (O.comp D (O.comp E F))⟩}
    (hmu : Operations.IsFusedFirst O (O.compAssociator D E F).hom (Defect.identity N)
      (SectorObj.upperFunctor.map m))
    (hml : SectorObj.lowerFunctor.map m = (O.compAssociator D E F).hom)
    (hm : ∀ v, SectorHom.toCLM m (b₂ v) =
      b₃ (SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) v)) :
    (Operations.whiskerCompositeLeft cDE (O.rightUnit F)).hom ≫ l ≫ i₂ = i₃ ≫ m := by
  obtain ⟨hw₁, hw₂, hW⟩ :=
    (Operations.exists_whiskerCompositeLeft cDE (O.rightUnit F)).choose_spec
  refine Operations.sectorHom_eq ?_ ?_ (DFunLike.congr_fun ?_)
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hlu, hi₂u, hi₃u]
    refine (congrArg (· ≫ _) hw₁).trans ((Iso.eq_inv_comp _).2 ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Operations.compAssociator_pentagon hmu hg)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (g.hom_inv_id_assoc _)).trans (Iso.hom_inv_id _)))).trans
        (Category.comp_id _))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hll, hi₂l, hi₃l, hml]
    exact (congrArg₂ (· ≫ ·) hw₂ (Category.id_comp _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨W, hl⟩ := hl
  have hcan := hl.isCanonicalUnitary
  rw [show i₁.src = NetIso.id B.net from congrArg DefectHom.src hi₁l] at hcan
  obtain rfl := hcan.unique Function.bijective_id (isCanonicalUnitary_id _)
  refine ext_of_triples cDE (O.leftFusion (O.comp D E) (O.rightUnit F)) fun ξ η θ ζ hθ => ?_
  obtain ⟨x, rfl⟩ := b.surjective ζ
  show SectorHom.toCLM i₂ (SectorHom.toCLM l
      (SectorHom.toCLM (Operations.whiskerCompositeLeft cDE (O.rightUnit F)).hom _)) =
    SectorHom.toCLM m (SectorHom.toCLM i₃ _)
  have e₁ : SectorHom.toCLM l ((O.leftFusion D (O.whiskerLeft E (O.rightUnit F))).iso
        ((O.leftFusion D (O.whiskerLeft E (O.rightUnit F))).product.tmul ξ
          ((O.leftFusion E (O.rightUnit F)).iso
            ((O.leftFusion E (O.rightUnit F)).product.tmul η (b x))))) =
      (O.leftFusion D (O.rightUnit (O.comp E F))).iso
        ((O.leftFusion D (O.rightUnit (O.comp E F))).product.tmul ξ
          (b₁ (cEF.iso (cEF.product.tmul η x)))) :=
    (LinearIsometryEquiv.symm_apply_eq _).1 ((hl.map_tmul ξ ξ _ fun _ => rfl).trans
      (congrArg (fun z => (O.leftFusion D (O.rightUnit (O.comp E F))).product.tmul ξ z)
        (hi₁ η x)))
  refine ((congrArg (fun z => SectorHom.toCLM i₂ (SectorHom.toCLM l z))
    (hW ξ η θ (b x) hθ)).trans ((congrArg (SectorHom.toCLM i₂) e₁).trans (hi₂ ξ _))).trans
    ((congrArg (SectorHom.toCLM m) (hi₃ θ x)).trans ((hm _).trans ?_)).symm
  exact congrArg b₃ (hT ξ η θ x hθ)

end FieldTheoryResults.ConformalNets
