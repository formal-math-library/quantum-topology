/-
Associativity of positive presentations.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.PositiveComposition

/-!
# Associativity of positive presentations

The product with a positive vector is completely positive, so the vector of a pair of positive
vectors is positive. Both bracketings of three positive presentations therefore send a total set
of elementary tensors into the cone, and their comparison is the map of vacuum sectors of the
associator.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsPositive.isConeMap`: complete positivity of a positive
  presentation in the second vector.
* `FieldTheoryResults.ConformalNets.Operations.IsPositive.associative`: associativity.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (isUpper_standard)

namespace Operations

variable {O : Operations} {A B C N : FiniteNet}
  {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {U' : (O.middle C).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity C)).sector.space}
  {D : Defect A B} {E : Defect B C} {F : Defect C N}

/-- **The product with a positive vector is completely positive** for a positive presentation. -/
theorem IsPositive.isConeMap (hU : O.IsRealUnit B U) {p : O.VacuumPresentation D E}
    (hp : O.IsPositive U p) {ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule}
    (hξ : IsPositiveVector (O.middleRead B U) (O.vacuumIso D) ξ)
    {L : (O.standard E).space →L[ℂ] (O.standard (O.comp D E)).space}
    (hL : ∀ k, L k = (O.vacuumIso (O.comp D E)).symm
      (p.iso (p.product.tmul ξ (O.vacuumIso E k)))) :
    IsConeMap (O.standard E) (O.standard (O.comp D E)) L := by
  obtain ⟨q, hq, hpos, hd, hcp, -⟩ := dense_positiveTensors hU (D := D) (E := E) p.product
  refine hcp ξ L hξ fun k => (hL k).trans (congrArg _ ?_)
  exact hp.unique (O.isBimoduleUnitary_vacuumIso (O.comp D E)) hpos hd ξ (O.vacuumIso E k)

set_option maxHeartbeats 400000 in
-- the Connes fusion makes the unification of instances slow
/-- **Positive presentations are associative.** -/
theorem IsPositive.associative (hU : O.IsRealUnit B U) (hU' : O.IsRealUnit C U')
    {cDE : O.VacuumPresentation D E} (h₁ : O.IsPositive U cDE)
    {cEF : O.VacuumPresentation E F} (h₂ : O.IsPositive U' cEF)
    {c₁ : O.VacuumPresentation (O.comp D E) F} (h₃ : O.IsPositive U' c₁)
    {c₂ : O.VacuumPresentation D (O.comp E F)} (h₄ : O.IsPositive U c₂) :
    IsAssociativeTriple cDE cEF c₁ c₂ := by
  have : SeparableSpace ((BicolouredNet.identity C.net).alg BiInterval.standard).space :=
    (Defect.identity C).separable BiInterval.standard
  have := E.separable BiInterval.standard
  have := (O.comp D E).separable BiInterval.standard
  let α := (O.exists_compAssociator D E F).choose
  have hα : BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) F) (O.fusion E F)
      (O.fusion D (O.comp E F)) α := (O.exists_compAssociator D E F).choose_spec
  let H := (O.vacuum D).sector
  let K := (O.vacuum E).sector
  let M₁ := (O.vacuum (O.comp D E)).sector
  obtain ⟨W, hup, -, htriple⟩ := exists_horizontalAssociator B.isConformal C.isConformal hα hα
    (H := H) (K := K) (L := (O.vacuum F).sector) (M₁ := M₁)
    (M₂ := (O.vacuum (O.comp E F)).sector) ⟨O.middle B, cDE.product⟩ ⟨O.middle C, cEF.product⟩
    c₁.product c₂.product (U₁ := cDE.iso) cDE.isHorizontalFusionUnitary.halves (U₂ := cEF.iso)
    cEF.isHorizontalFusionUnitary.halves (U₃ := c₁.iso) c₁.isHorizontalFusionUnitary.halves
    (U₄ := c₂.iso) c₂.isHorizontalFusionUnitary.halves
  -- the map of vacuum sectors of the associator
  obtain ⟨Wk, hWk, hT⟩ :=
    (O.isVacuumMap_vacuumFunctor (O.compAssociator D E F).hom).exists_isCanonicalUnitary
  let T := SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom)
  let uX := O.vacuumIso (O.comp (O.comp D E) F)
  let uY := O.vacuumIso (O.comp D (O.comp E F))
  obtain ⟨huX, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp (O.comp D E) F)
  obtain ⟨huY, -⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D (O.comp E F))
  let z : (O.standard (O.comp D (O.comp E F))).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp D (O.comp E F))).space :=
    ((uY.trans W.symm).trans uX.symm).trans Wk
  have hzrep : ∀ x v, z ((O.standard (O.comp D (O.comp E F))).rep x v) =
      (O.standard (O.comp D (O.comp E F))).rep x (z v) := fun x v => by
    obtain ⟨x, rfl⟩ := α.bijective BiInterval.standard |>.2 x
    show Wk (uX.symm (W.symm (uY _))) = _
    refine Eq.trans (congrArg Wk ?_) (hWk.1 x _)
    refine uX.injective ((uX.apply_symm_apply _).trans (Eq.trans ?_ (huX x _).symm))
    refine W.injective ((W.apply_symm_apply _).trans (Eq.trans ?_ (hup x _).symm))
    refine (huY _ v).trans (congrArg ((O.vacuum (O.comp D (O.comp E F))).sector.upper _
      isUpper_standard (α.hom BiInterval.standard x)) ?_)
    exact ((congrArg W (uX.apply_symm_apply _)).trans (W.apply_symm_apply _)).symm
  -- the elementary tensors of positive vectors
  let P : Set (O.standard (O.comp D (O.comp E F))).space :=
    {p | ∃ (ξ : (O.middle B).boundedVectors H.firstBimodule)
      (η : (O.middle C).boundedVectors K.firstBimodule) (ζ : (O.vacuum F).sector.space),
      IsPositiveVector (O.middleRead B U) (O.vacuumIso D) ξ ∧
        IsPositiveVector (O.middleRead C U') (O.vacuumIso E) η ∧
          (O.vacuumIso F).symm ζ ∈ (O.standard F).cone ∧
            uY.symm (c₂.iso (c₂.product.tmul ξ (cEF.iso (cEF.product.tmul η ζ)))) = p}
  have hP : ∀ p ∈ P, p ∈ (O.standard (O.comp D (O.comp E F))).cone ∧
      z p ∈ (O.standard (O.comp D (O.comp E F))).cone := by
    rintro _ ⟨ξ, η, ζ, hξ, hη, hζ, rfl⟩
    refine ⟨h₄ ξ _ hξ (h₂ η ζ hη hζ), ?_⟩
    obtain ⟨θ, hθ⟩ := exists_pairVector (H := O.vacuum D) (K := O.vacuum E)
      (M₁ := O.vacuum (O.comp D E)) cDE (T := O.middle C) ξ η
    -- the vector of the pair is positive
    let uE : (O.standard E).space →L[ℂ] K.space := (O.vacuumIso E).toContinuousLinearEquiv
    let L : (O.standard E).space →L[ℂ] (O.standard (O.comp D E)).space :=
      ((O.vacuumIso (O.comp D E)).symm.toContinuousLinearEquiv :
          M₁.space →L[ℂ] (O.standard (O.comp D E)).space) ∘L
        (cDE.iso.toContinuousLinearEquiv : cDE.product.toBimodule.space →L[ℂ] M₁.space) ∘L
          (cDE.product.tmulₗ ξ).mkContinuous _ (cDE.product.norm_tmul_le ξ) ∘L uE
    have hL : ∀ k, L k = (O.vacuumIso (O.comp D E)).symm
        (cDE.iso (cDE.product.tmul ξ (O.vacuumIso E k))) := fun _ => rfl
    have hθpos : IsPositiveVector (O.middleRead C U') (O.vacuumIso (O.comp D E)) θ := by
      refine (congrArg (IsConeMap _ _) (ContinuousLinearMap.ext fun v => ?_)).mp
        (IsConeMap.comp hη (IsPositive.isConeMap hU h₁ hξ hL))
      refine (hL _).trans (Eq.trans ?_ (congrArg (O.vacuumIso (O.comp D E)).symm (hθ _)).symm)
      exact congrArg (fun k => (O.vacuumIso (O.comp D E)).symm
        (cDE.iso (cDE.product.tmul ξ k))) ((O.vacuumIso E).apply_symm_apply _)
    show Wk (uX.symm (W.symm (uY (uY.symm _)))) ∈ _
    rw [uY.apply_symm_apply, ← htriple ξ η θ ζ hθ, W.symm_apply_apply]
    exact (hWk.2 _).1 (h₃ θ ζ hθpos hζ)
  -- they are total
  have hd : Dense (Submodule.span ℂ P : Set (O.standard (O.comp D (O.comp E F))).space) := by
    obtain ⟨q, hq, hqpos, hdD, -⟩ :=
      dense_positiveTensors hU (D := D) (E := O.comp E F) c₂.product
    obtain ⟨q', hq', -, hdE, -⟩ := dense_positiveTensors hU' (D := E) (E := F) cEF.product
    let j : c₂.product.toBimodule.space ≃ₗᵢ[ℂ] (O.standard (O.comp D (O.comp E F))).space :=
      c₂.iso.trans uY.symm
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
    rw [← (j.surjective.denseRange.dense_image j.continuous hdD).closure_eq]
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨w, hw, rfl⟩
    rw [← Submodule.topologicalClosure_coe]
    refine (Submodule.map_span_le j.toLinearEquiv.toLinearMap _ _).2 ?_ ⟨w, hw, rfl⟩
    rintro _ ⟨ξ, k, hξ, -, rfl⟩
    -- the second factor runs over a total set
    let f : cEF.product.toBimodule.space →L[ℂ] (O.standard (O.comp D (O.comp E F))).space :=
      (j.toContinuousLinearEquiv :
          c₂.product.toBimodule.space →L[ℂ] (O.standard (O.comp D (O.comp E F))).space) ∘L
        (c₂.product.tmulₗ ξ).mkContinuous _ (c₂.product.norm_tmul_le ξ) ∘L
          (cEF.iso.toContinuousLinearEquiv :
            cEF.product.toBimodule.space →L[ℂ] (O.vacuum (O.comp E F)).sector.space)
    have hf : f (cEF.iso.symm k) = j (c₂.product.tmul ξ k) :=
      congrArg (fun w => j (c₂.product.tmul ξ w)) (cEF.iso.apply_symm_apply k)
    show j (c₂.product.tmul ξ k) ∈ _
    rw [← hf]
    refine hdE.induction (P := fun w => f w ∈ (Submodule.span ℂ P).topologicalClosure)
      (fun w hw => ?_) ((Submodule.span ℂ P).isClosed_topologicalClosure.preimage f.continuous) _
    refine Submodule.span_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) hw
    · obtain ⟨η, ζ, hη, hζ, rfl⟩ := hx
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, η, ζ, hξ, hη, hζ, rfl⟩)
    · rw [map_zero]; exact zero_mem _
    · rw [map_add]; exact add_mem hx hy
    · rw [map_smul]; exact Submodule.smul_mem _ c hx
  -- the two maps agree
  have hz : ∀ v, z v = v :=
    eq_self_of_commute_of_mem_cone _ z.toLinearIsometry hzrep hP hd
  intro ξ η θ ζ hθ
  rw [← htriple ξ η θ ζ hθ]
  obtain ⟨v, hv⟩ := uX.surjective (c₁.iso (c₁.product.tmul θ ζ))
  have e := hz (uY.symm (W (uX v)))
  change Wk (uX.symm (W.symm (uY (uY.symm (W (uX v)))))) = uY.symm (W (uX v)) at e
  rw [uY.apply_symm_apply, W.symm_apply_apply, uX.symm_apply_apply] at e
  show T (c₁.iso (c₁.product.tmul θ ζ)) = W (c₁.iso (c₁.product.tmul θ ζ))
  rw [← hv]
  exact (hT v).trans ((congrArg uY e).trans (uY.apply_symm_apply _))

end Operations

end FieldTheoryResults.ConformalNets
