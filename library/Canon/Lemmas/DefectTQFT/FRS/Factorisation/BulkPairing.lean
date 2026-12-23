/-
The pairing of bulk fields through two copairings.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkFields
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.PairingProjection
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# The pairing of bulk fields through two copairings

In a fusion category, morphisms `U ⊗ V ⟶ A` and `U' ⊗ V' ⟶ A`, for duals `U'` of `U` and `V'` of
`V`, are paired perfectly through the two coevaluations and the form of `A`. So are the bulk
fields, and dual bases of bulk fields give the same sums as averaged dual bases of all morphisms.

## Main results

* `DefectTQFT.injective_copairedValue`: the pairing of all morphisms separates the points.
* `DefectTQFT.isPerfPair_bulkFields`: the pairing of bulk fields is perfect.
* `DefectTQFT.sum_bilinear_average_eq_sum`: dual bases of bulk fields from averaged ones.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two copairings are the nested ones, the outer legs then crossed. -/
theorem fieldCopairing_eq {U U' V V' : C} (a : 𝟙_ C ⟶ U ⊗ U') (c : 𝟙_ C ⟶ V ⊗ V') :
    fieldCopairing a c = a ⊗≫ U ◁ c ▷ U' ⊗≫ U ◁ V ◁ (β_ U' V').inv ⊗≫ 𝟙 _ := by
  have h : U' ◁ c ⊗≫ (β_ U' V).hom ▷ V' ⊗≫ V ◁ (β_ U' V').hom = 𝟙 _ ⊗≫ c ▷ U' ⊗≫ 𝟙 _ := by
    have hn := BraidedCategory.braiding_naturality_right U' c
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at hn
    calc _ = 𝟙 _ ⊗≫ (U' ◁ c ≫ (α_ U' V V').inv ≫ (β_ U' V).hom ▷ V' ≫ (α_ V U' V').hom ≫
          V ◁ (β_ U' V').hom ≫ (α_ V V' U').inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [hn]; monoidal
  calc fieldCopairing a c = a ⊗≫ U ◁ U' ◁ c ⊗≫ U ◁ (β_ U' V).hom ▷ V' ⊗≫
        U ◁ V ◁ ((β_ U' V').hom ≫ (β_ U' V').inv) ⊗≫ 𝟙 _ := by
        rw [fieldCopairing, tensorμ, MonoidalCategory.tensorHom_def, Iso.hom_inv_id]
        monoidal
    _ = a ⊗≫ U ◁ (U' ◁ c ⊗≫ (β_ U' V).hom ▷ V' ⊗≫ V ◁ (β_ U' V').hom) ⊗≫
          U ◁ V ◁ (β_ U' V').inv ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

section Pairing

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A : C} [FrobeniusObj A] {U U' V V' : C} [ExactPairing U U']
  [ExactPairing V V']

/-- The pairing of two morphisms through the two coevaluations and the form of `A`. -/
def copairedValue (f : U ⊗ V ⟶ A) (g : U' ⊗ V' ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  fieldCopairing (η_ U U') (η_ V V') ≫ (f ⊗ₘ g) ≫ μ[A] ≫ ε[A]

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
private theorem exists_section [TensorCat.IsFusion k C] {W : C} {r : W ⟶ 𝟙_ C} (hr : r ≠ 0) :
    ∃ φ : 𝟙_ C ⟶ W, φ ≫ r = 𝟙 _ := by
  have := TensorCat.IsLocallyFinite.hasKernels k C
  have := TensorCat.IsFusion.simple_unit k C
  obtain ⟨D⟩ := TensorCat.nonempty_decomposition_out k W
  obtain ⟨j, hj⟩ : ∃ j, D.ι j ≫ r ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hr (by rw [← D.total_comp r]; simp [h])
  have := isIso_of_hom_simple hj
  exact ⟨inv (D.ι j ≫ r) ≫ D.ι j, by rw [Category.assoc, IsIso.inv_hom_id]⟩

/-- **The pairing of all morphisms separates the points.** -/
theorem injective_copairedValue [TensorCat.IsFusion k C]
    (P : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] k) {r : k}
    (hP : ∀ f g, copairedValue f g = (r * P f g) • 𝟙 (𝟙_ C)) :
    Function.Injective P ∧ Function.Injective P.flip := by
  have := TensorCat.IsLocallyFinite.hasKernels k C
  have := TensorCat.IsFusion.simple_unit k C
  have hid : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  let e : (U' ⊗ V' ⟶ A) ≃ₗ[k] (𝟙_ C ⟶ U ⊗ V ⊗ A) :=
    ((Linear.homCongr k ((β_ U' V') ≪≫ Iso.refl _) (Iso.refl A)).trans
      (Semisimple.tensorLeftHomLinearEquiv U' V V' A)).trans
      ((Linear.homCongr k (ρ_ U').symm (Iso.refl _)).trans
        (Semisimple.tensorLeftHomLinearEquiv (𝟙_ C) U U' (V ⊗ A)))
  have he : ∀ g, e g ≫ (α_ U V A).inv =
      fieldCopairing (η_ U U') (η_ V V') ≫ (U ⊗ V) ◁ g := by
    intro g
    rw [fieldCopairing_eq]
    simp only [e, Semisimple.tensorLeftHomLinearEquiv, tensorLeftHomEquiv,
      LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv,
      Iso.refl_hom, Category.comp_id]
    dsimp
    monoidal
  have hv : ∀ f g, copairedValue f g =
      (e g ≫ (α_ U V A).inv) ≫ f ▷ A ≫ μ[A] ≫ ε[A] := by
    intro f g
    rw [he, copairedValue, MonoidalCategory.tensorHom_def']
    simp
  let up : (U ⊗ V ⟶ A) → ((U ⊗ V) ⊗ A ⟶ 𝟙_ C) := fun f => f ▷ A ≫ μ[A] ≫ ε[A]
  let down : ((U ⊗ V) ⊗ A ⟶ 𝟙_ C) → (U ⊗ V ⟶ A) := fun q =>
    (ρ_ _).inv ≫ (U ⊗ V) ◁ FrobeniusNetwork.copairing A ≫ (α_ _ A A).inv ≫ q ▷ A ≫ (λ_ A).hom
  have hud : ∀ q, up (down q) = q := by
    intro q
    calc up (down q) = 𝟙 _ ⊗≫ (U ⊗ V) ◁ FrobeniusNetwork.copairing A ▷ A ⊗≫
          (q ▷ (A ⊗ A) ≫ 𝟙_ C ◁ FrobeniusNetwork.pairing A) ⊗≫ 𝟙 _ := by
          simp only [up, down, FrobeniusNetwork.pairing]
          monoidal
      _ = 𝟙 _ ⊗≫ (U ⊗ V) ◁ (FrobeniusNetwork.copairing A ▷ A ≫ (α_ A A A).hom ≫
            A ◁ FrobeniusNetwork.pairing A) ⊗≫ q ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = q := by
          rw [FrobeniusNetwork.copairing_whiskerRight_pairing]
          monoidal
  have hdu : ∀ f, down (up f) = f := by
    intro f
    calc down (up f) = 𝟙 _ ⊗≫ ((U ⊗ V) ◁ FrobeniusNetwork.copairing A ≫ f ▷ (A ⊗ A)) ⊗≫
          FrobeniusNetwork.pairing A ▷ A ⊗≫ 𝟙 _ := by
          simp only [up, down, FrobeniusNetwork.pairing]
          monoidal
      _ = 𝟙 _ ⊗≫ f ⊗≫ (A ◁ FrobeniusNetwork.copairing A ≫ (α_ A A A).inv ≫
            FrobeniusNetwork.pairing A ▷ A) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = f := by
          rw [FrobeniusNetwork.whiskerLeft_copairing_pairing]
          monoidal
  have hval : ∀ f g, P f g = 0 → (e g ≫ (α_ U V A).inv) ≫ up f = 0 := by
    intro f g h
    rw [← hv, hP, h, mul_zero, zero_smul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_,
    (injective_iff_map_eq_zero _).2 fun g hg => ?_⟩
  · by_contra hf0
    have hq : up f ≠ 0 := by
      intro h
      exact hf0 (by rw [← hdu f, h]; simp [down])
    obtain ⟨φ, hφ⟩ := exists_section (k := k) hq
    obtain ⟨g, hg⟩ := e.surjective (φ ≫ (α_ U V A).hom)
    have h0 := hval f g (LinearMap.congr_fun hf g)
    rw [hg, Category.assoc φ, Iso.hom_inv_id, Category.comp_id, hφ] at h0
    exact hid h0
  · by_contra hg0
    have hφ : e g ≫ (α_ U V A).inv ≠ 0 := by
      intro h
      exact hg0 (e.injective (by
        rw [map_zero, ← cancel_mono (α_ U V A).inv, h, Limits.zero_comp]))
    obtain ⟨q, hq⟩ := TensorCat.IsSemisimpleObject.exists_comp_eq_id
      (TensorCat.exists_bicone_simple k _) hφ
    have h0 := hval (down q) g (LinearMap.congr_fun hg (down q))
    rw [hud, hq] at h0
    exact hid h0

variable (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)
  (P : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] k) {r : k} (hr : r ≠ 0)
  (hP : ∀ f g, copairedValue f g = (r * P f g) • 𝟙 (𝟙_ C))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hA hr hP in
private theorem adjoint [TensorCat.IsFusion k C] (f : U ⊗ V ⟶ A) (g : U' ⊗ V' ⟶ A) :
    P (TensorCat.average (fieldCrossing A U V).hom (FrobeniusNetwork.copairing A) f) g =
      P f (TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) g) := by
  have := TensorCat.IsFusion.simple_unit k C
  have h := average_fieldCrossing_adjoint k hA (η_ U U') (η_ V V') f g
  change copairedValue _ _ = copairedValue _ _ at h
  rw [hP, hP, ← sub_eq_zero, ← sub_smul] at h
  exact mul_left_cancel₀ hr (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (id_nonzero _)))

include hμΔ hA hr hP in
/-- **The pairing of bulk fields is perfect.** -/
theorem isPerfPair_bulkFields [TensorCat.IsFusion k C] :
    ((P.compl₁₂ ((Submodule.subtype _).comp (bulkFieldsEquivCentral k U V).toLinearMap)
      ((Submodule.subtype _).comp (bulkFieldsEquivCentral k U' V').toLinearMap)) :
        bulkFields k A U V →ₗ[k] bulkFields k A U' V' →ₗ[k] k).IsPerfPair := by
  have := TensorCat.IsLocallyFinite.finite_hom (k := k) (U ⊗ V) A
  obtain ⟨hl, hr'⟩ := injective_copairedValue P hP
  have hperf := LinearMap.isPerfPair_domRestrict₁₂
    (isProj_averageMap_fieldCrossing k hμΔ U V) (isProj_averageMap_fieldCrossing k hμΔ U' V')
    (adjoint hA P hr hP) hl hr'
  have : FiniteDimensional k (bulkFields k A U V) :=
    LinearEquiv.finiteDimensional (bulkFieldsEquivCentral k U V).symm
  refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun s hs => ?_)
    ((injective_iff_map_eq_zero _).2 fun s' hs' => ?_)
  · refine (bulkFieldsEquivCentral k U V).injective ?_
    rw [map_zero]
    refine hperf.bijective_left.1 (LinearMap.ext fun t => ?_)
    obtain ⟨t, rfl⟩ := (bulkFieldsEquivCentral k U' V').surjective t
    rw [map_zero]
    exact LinearMap.congr_fun hs t
  · refine (bulkFieldsEquivCentral k U' V').injective ?_
    rw [map_zero]
    refine hperf.bijective_right.1 (LinearMap.ext fun t => ?_)
    obtain ⟨t, rfl⟩ := (bulkFieldsEquivCentral k U V).surjective t
    rw [map_zero]
    exact LinearMap.congr_fun hs' t

include hμΔ hA hr hP in
/-- **Averaged dual bases of all morphisms give dual bases of bulk fields.** -/
theorem sum_bilinear_average_eq_sum [TensorCat.IsFusion k C] {ι κ X : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup X] [Module k X] (e : ι → (U ⊗ V ⟶ A))
    (e' : Module.Basis ι k (U' ⊗ V' ⟶ A)) (he : ∀ i j, P (e i) (e' j) = (Pi.single i 1 : ι → k) j)
    (b : Module.Basis κ k (bulkFields k A U V)) (b' : κ → bulkFields k A U' V')
    (hb : ∀ a a', P (bulkFieldsEquivCentral k U V (b a)).1
      (bulkFieldsEquivCentral k U' V' (b' a')).1 = (Pi.single a 1 : κ → k) a')
    (β : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] X) :
    ∑ i, β (TensorCat.average (fieldCrossing A U V).hom (FrobeniusNetwork.copairing A) (e i))
        (TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) (e' i)) =
      ∑ a, β (bulkFieldsEquivCentral k U V (b a)).1 (bulkFieldsEquivCentral k U' V' (b' a)).1 := by
  refine (LinearMap.sum_bilinear_proj_eq_sum (P := P) (isProj_averageMap_fieldCrossing k hμΔ U V)
    (isProj_averageMap_fieldCrossing k hμΔ U' V') (adjoint hA P hr hP) e e' he
    (b.map (bulkFieldsEquivCentral k U V)) (fun a => bulkFieldsEquivCentral k U' V' (b' a))
    (fun a a' => ?_) β).trans ?_
  · simpa using hb a a'
  · simp

end Pairing

end DefectTQFT

end
