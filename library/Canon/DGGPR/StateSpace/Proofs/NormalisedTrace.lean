import Canon.DGGPR.StateSpace.NormalisedTrace
import Canon.DGGPR.StateSpace.Proofs.HopfAlgebra
import Canon.DGGPR.StateSpace.Proofs.Normalisation

/-!
# The cointegral and the normalised trace

The form `ω(Λ ⊗ -)` of an integral `Λ` of a factorizable category is `Δ₊ Δ₋` times the cointegral
with value one at `Λ`.

## Main results

* `DGGPR.integral_pairing_integral`: the pairing of `Λ` with itself is `Δ₊ Δ₋`.
* `DGGPR.isNormalisedTrace_iff`: the normalised trace through the pairing.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe v

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
  {Λ : 𝟙_ C ⟶ F} (hΛ : IsTwoSidedIntegral m ε Λ) {T : F ≅ F}
  (hT : ∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)

include hC h1 hθ hF hw hnd hm hε hΛ hT in
/-- The form `ω(Λ ⊗ -)` does not see the twist of the coend. -/
theorem twist_pairing_integral :
    T.hom ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = (λ_ F).inv ≫ Λ ▷ F ≫ w := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨M, hM, -, hfac⟩ := hF.exists_factor_unit k hΔ hw.2
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hw.2
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1)
    (hF.pairing_cointegral hΔ hw.2 hnd hm (fun X => by simpa using hε.2 X) hΛ.2)
  refine hF.hom_ext fun X => ?_
  obtain ⟨n, b, q, j, ⟨hb⟩, -, hqj⟩ := hfac X
  obtain ⟨s, hs⟩ : ∃ s : ∀ X : C, X ⟶ X, s = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hn : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ s Y = s X ≫ f := fun X Y f => by
    subst hs
    exact θ.hom.naturality f
  have hb1 : s b.pt = 𝟙 b.pt := hb.isLimit.hom_ext fun ⟨l⟩ => by
    change s b.pt ≫ b.π l = 𝟙 _ ≫ b.π l
    rw [← hn, Category.id_comp]
    subst hs
    exact (congrArg (b.π l ≫ ·) (ModifiedTrace.twist_app_tensorUnit hθ.1)).trans
      (Category.comp_id _)
  have hT' : i X ≫ T.hom = s X ▷ (ᘁX : C) ≫ i X := by
    subst hs
    exact hT X
  change i X ≫ _ = i X ≫ _
  rw [reassoc_of% hT', hM, ← comp_whiskerRight_assoc, hqj, ← Category.assoc, ← hn q, hb1,
    Category.comp_id]

include hC h1 hθ hF hw hnd hm hε hΛ hT in
/-- The pairing of the integral with itself is the product of its two twist values. -/
theorem integral_pairing_integral {dp dm : k} (hdp : Λ ≫ T.hom ≫ ε = dp • 𝟙 (𝟙_ C))
    (hdm : Λ ≫ T.inv ≫ ε = dm • 𝟙 (𝟙_ C)) :
    Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = (dp * dm) • 𝟙 (𝟙_ C) := by
  have hT' : ∀ X : C, i X ≫ T.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hT, ← comp_whiskerRight_assoc]
    simp
  have h : Λ ≫ T.hom ≫ ε ≫ Λ ≫ T.inv ≫ ε = (dp * dm) • 𝟙 (𝟙_ C) := by
    rw [hdm, reassoc_of% hdp]
    simp [smul_smul, mul_comm]
  have hinv : T.inv ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = (λ_ F).inv ≫ Λ ▷ F ≫ w := by
    rw [Iso.inv_comp_eq, twist_pairing_integral hC h1 hθ hF hw hnd hm hε hΛ hT]
  rw [← h, ← hF.loop_inv_twist hθ hw.2 hm (fun X => by simpa using hε.2 X) hT' hΛ.2, ← hinv,
    ← Category.assoc Λ T.inv, leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, unitors_inv_equal]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The two contractions of the coproduct of the coend with a form agree. -/
theorem comul_contract {Δ : F ⟶ F ⊗ F} (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (f : F ⟶ 𝟙_ C) :
    Δ ≫ F ◁ f ≫ (ρ_ F).hom = Δ ≫ f ▷ F ≫ (λ_ F).hom := by
  refine hF.hom_ext fun X => ?_
  obtain ⟨L, hL⟩ := exists_loop (i := i) f X
  have hdin : L ▷ (ᘁX : C) ≫ i X = X ◁ (ᘁL) ≫ i X := hF.1 L
  change i X ≫ _ = i X ≫ _
  rw [reassoc_of% hΔ X, reassoc_of% hΔ X, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, hL,
    MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, Category.assoc,
    Category.assoc, rightUnitor_naturality, leftUnitor_naturality]
  have h₁ := coendComulLeg_evaluate_left L
  have h₂ := coendComulLeg_evaluate_right L
  rw [reassoc_of% h₁, reassoc_of% h₂, hdin]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The unit of a Hopf algebra with the product of the coend is that of the coend. -/
theorem one_eq_coendUnit [MonObj F] (hm : IsDualCoendMul (𝟭 C) hF MonObj.mul) :
    (MonObj.one : 𝟙_ C ⟶ F) = coendUnit (𝟭 C) i := by
  have h := whisker_exchange_assoc (MonObj.one : 𝟙_ C ⟶ F) (coendUnit (𝟭 C) i) MonObj.mul
  rw [MonObj.one_mul, hF.isLegFamily.mul_coendUnit hm.isLegMul, leftUnitor_naturality,
    rightUnitor_naturality, unitors_equal, cancel_epi] at h
  exact h.symm

section HopfObj

variable [HopfObj F] (hH : IsHopfCoend F i) (hΛ0 : Λ ≠ 0)
  (hΛ' : IsTwoSidedIntegral MonObj.mul ComonObj.counit Λ) {dp dm : k}
  (hdp : Λ ≫ T.hom ≫ ComonObj.counit = dp • 𝟙 (𝟙_ C))
  (hdm : Λ ≫ T.inv ≫ ComonObj.counit = dm • 𝟙 (𝟙_ C))

include hC h1 hθ hu hw hnd hH hT hΛ' hdp hdm in
/-- The form `ω(Λ ⊗ -)` is the product of the twist values times the cointegral with value one at
`Λ`. -/
theorem pairing_integral_eq_smul {l : F ⟶ 𝟙_ C}
    (hl : IsTwoSidedCointegral ComonObj.comul MonObj.one l) (hl1 : Λ ≫ l = 𝟙 (𝟙_ C)) :
    (λ_ F).inv ≫ Λ ▷ F ≫ w = (dp * dm) • l := by
  have hF := hH.isCoendComul.1
  have hm := hH.isDualCoendMul
  have hval := integral_pairing_integral hC h1 hθ hF hw hnd hm hH.isCoendCounit hΛ' hT hdp hdm
  have hΔ : ∀ X : C, i X ≫ ComonObj.comul = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hH.isCoendComul.2 X
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have hl0 : l ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
    rw [IsZero.iff_id_eq_zero, ← hl1, h, comp_zero])
  obtain ⟨c, hc⟩ := hF.exists_eq_smul_cointegral k hu hΔ hw.2
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hw.2
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1)
    (hl.1.trans (by rw [one_eq_coendUnit hF hm])) hl0
    (hF.pairing_cointegral hΔ hw.2 hnd hm (fun X => by simpa using hH.isCoendCounit.2 X) hΛ'.2)
  rw [hc, Linear.comp_smul, hl1] at hval
  have hid : (𝟙 (𝟙_ C)) ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) ((IsZero.iff_id_eq_zero _).2 h)
  rw [hc, smul_left_injective k hid hval]

include hC h1 hθ hu hw hnd hH hT hΛ0 hΛ' hdp hdm in
/-- **The normalised trace through the pairing.** -/
theorem isNormalisedTrace_iff (hd : dp * dm ≠ 0)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) :
    IsNormalisedTrace θ hH Λ t ↔ ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (η : 𝟙_ C ⟶ P),
        (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = (dp * dm) • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
        t ⟨P, hp.projective⟩ (p ≫ η) = 1 := by
  have hF := hH.isCoendComul.1
  have hm := hH.isDualCoendMul
  have hε := hH.isCoendCounit
  have hΔ : ∀ X : C, i X ≫ ComonObj.comul = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hH.isCoendComul.2 X
  have e (P : C) : (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  constructor
  · rintro ⟨-, ht, l, hl, hl1, h⟩
    refine ⟨ht, fun P p hp η' hη' => ?_⟩
    obtain ⟨η, hη, ht1⟩ := h P p hp
    rw [e, pairing_integral_eq_smul hC h1 hθ hu hw hnd hT hH hΛ' hdp hdm hl hl1, Linear.comp_smul,
      hη] at hη'
    rwa [← RibbonCategory.whiskerRight_evaluation_injective (smul_right_injective _ hd hη')]
  · rintro ⟨ht, hN⟩
    have hL := (StatementNotions.DGGPR.normalised_iff hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ' hd t).1 hN
    have hl : ComonObj.comul ≫ ((dp * dm)⁻¹ • ((λ_ F).inv ≫ Λ ▷ F ≫ w)) ▷ F ≫ (λ_ F).hom =
        ((dp * dm)⁻¹ • ((λ_ F).inv ≫ Λ ▷ F ≫ w)) ≫ MonObj.one := by
      rw [one_eq_coendUnit hF hm, Linear.smul_comp, ← hF.pairing_cointegral hΔ hw.2 hnd hm
        (fun X => by simpa using hε.2 X) hΛ'.2]
      simp [MonoidalLinear.smul_whiskerRight]
    refine ⟨hΛ', ht, (dp * dm)⁻¹ • ((λ_ F).inv ≫ Λ ▷ F ≫ w),
      ⟨hl, (comul_contract hF hΔ _).trans hl⟩, ?_, fun P p hp => ?_⟩
    · rw [Linear.comp_smul, integral_pairing_integral hC h1 hθ hF hw hnd hm hε hΛ' hT hdp hdm,
        inv_smul_smul₀ hd]
    · obtain ⟨η, hη, ht1⟩ := exists_section_of_normalised hC h1 hu hF hw hnd hm hε hΛ0 hΛ' ht hd
        hL P p hp
      exact ⟨η, by rw [Linear.comp_smul, ← e, hη, inv_smul_smul₀ hd], ht1⟩

end HopfObj

end DGGPR
