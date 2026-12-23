import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Overlap
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Twist

/-!
# Removing any point of the curve from a bundle

Over `k` the bundle of any point of the second chart lies in the structure bundle, and tensoring
with it lowers the Euler characteristic by one, also when the point is a zero of the coordinate:
then nothing changes on the first chart and on the overlap.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.removeSectionHom`,
  `TwoChartCurve.Bundle.euler_tensor_ofSection`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

namespace Bundle

variable (C) in
/-- The bundle of a point in the structure bundle. -/
noncomputable def sectionHom (e : C.A₁ →ₐ[k] k) : Hom (ofSection C e) (trivial C k) where
  map₀ := Submodule.subtype _
  map₁ := Submodule.subtype _
  map := Submodule.subtype _
  map_ι₀ _ := rfl
  map_ι₁ _ := rfl

/-- The inclusion `L(-e) → L` for a point `e` of the second chart. -/
noncomputable def removeSectionHom (L : C.Bundle k) (e : C.A₁ →ₐ[k] k) :
    Hom (L.tensor (ofSection C e)) L :=
  ((sectionHom C e).lTensor L).comp L.rid

variable (L : C.Bundle k) (e : C.A₁ →ₐ[k] k)

/-- The inclusion `L(-e) → L` is injective. -/
theorem injective_removeSectionHom : Function.Injective (L.removeSectionHom e).map :=
  L.isIso_rid.bijective.1.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := L.M) _ Subtype.val_injective)

/-- Sections of `L(-e)` on the first chart vanish at the point. -/
theorem range_removeSectionHom₀ :
    LinearMap.range (L.removeSectionHom e).map₀ = C.sectionIdeal₀ e • ⊤ := by
  have h : LinearMap.range (sectionHom C e).map₀ =
      C.sectionIdeal₀ e • (⊤ : Submodule (k ⊗[k] C.A₀) (trivial C k).M₀) :=
    (Submodule.range_subtype _).trans (Ideal.mul_top _).symm
  exact (LinearMap.range_comp _ _).trans ((congrArg (Submodule.map L.rid.map₀)
    (range_lTensor_of_range_eq (M := L.M₀) h)).trans ((Submodule.map_smul'' _ _ _).trans
      (congrArg (C.sectionIdeal₀ e • ·)
        ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 L.isIso_rid.bijective₀.2)))))

/-- Sections of `L(-e)` on the second chart vanish at the point. -/
theorem range_removeSectionHom₁ :
    LinearMap.range (L.removeSectionHom e).map₁ = C.sectionIdeal₁ e • ⊤ := by
  have h : LinearMap.range (sectionHom C e).map₁ =
      C.sectionIdeal₁ e • (⊤ : Submodule (k ⊗[k] C.A₁) (trivial C k).M₁) :=
    (Submodule.range_subtype _).trans (Ideal.mul_top _).symm
  exact (LinearMap.range_comp _ _).trans ((congrArg (Submodule.map L.rid.map₁)
    (range_lTensor_of_range_eq (M := L.M₁) h)).trans ((Submodule.map_smul'' _ _ _).trans
      (congrArg (C.sectionIdeal₁ e • ·)
        ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 L.isIso_rid.bijective₁.2)))))

/-- Sections of `L(-e)` on the overlap vanish at the point. -/
theorem range_removeSectionHom :
    LinearMap.range (L.removeSectionHom e).map = C.sectionIdeal e • ⊤ := by
  have h : LinearMap.range (sectionHom C e).map =
      C.sectionIdeal e • (⊤ : Submodule (k ⊗[k] C.A) (trivial C k).M) :=
    (Submodule.range_subtype _).trans (Ideal.mul_top _).symm
  exact (LinearMap.range_comp _ _).trans ((congrArg (Submodule.map L.rid.map)
    (range_lTensor_of_range_eq (M := L.M) h)).trans ((Submodule.map_smul'' _ _ _).trans
      (congrArg (C.sectionIdeal e • ·)
        ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 L.isIso_rid.bijective.2)))))

/-- At a point of the overlap the inclusion is a twist. -/
theorem isTwist_removeSectionHom (g : C.A →ₐ[k] k) :
    (L.removeSectionHom (g.comp C.i₁)).IsTwist g := by
  have he : C.evalOverlap g = C.evalAt (K := k) g :=
    Algebra.TensorProduct.ext' fun r a ↦ by simp [evalOverlap, evalAt]
  refine ⟨L.injective_removeSectionHom _, ?_, ?_, ?_⟩
  · rw [range_removeSectionHom, sectionIdeal_comp, he]
    rfl
  · rw [range_removeSectionHom₀, sectionIdeal₀_comp, he]
    rfl
  · rw [range_removeSectionHom₁, sectionIdeal₁_comp, he]
    rfl

/-- Removing a point lowers the Euler characteristic by one. -/
theorem euler_tensor_ofSection : L.euler = (L.tensor (ofSection C e)).euler + 1 := by
  by_cases hs : e C.s = 0
  swap
  · let ψ : k ≃ₐ[k] Localization.Away (e C.s) :=
      IsLocalization.atUnit k (Localization.Away (e C.s)) _ (isUnit_iff_ne_zero.2 hs)
    let g : C.A →ₐ[k] k := ψ.symm.toAlgHom.comp (C.sectionOverlap e)
    have hg : g.comp C.i₁ = e := AlgHom.ext fun a ↦ ψ.injective (by
      change ψ (ψ.symm _) = ψ (e a)
      rw [ψ.apply_symm_apply]
      exact (C.sectionOverlap_i₁ e a).trans (ψ.commutes (e a)).symm)
    rw [← hg]
    exact (L.isTwist_removeSectionHom g).euler_eq
  have := C.isDomain₁ (K := k)
  have : Subsingleton (Localization.Away (e C.s)) :=
    IsLocalization.subsingleton (S := Localization.Away (e C.s)) (M := Submonoid.powers (e C.s))
      ⟨1, by simp [hs]⟩
  have htop : C.sectionIdeal e = ⊤ := eq_top_iff.2 fun x _ ↦ Subsingleton.elim _ _
  have htop₀ : C.sectionIdeal₀ e = ⊤ := eq_top_iff.2 fun x _ ↦ Subsingleton.elim _ _
  set f := L.removeSectionHom e
  have hf : Function.Injective f.map := L.injective_removeSectionHom e
  have := f.finite_coker_map hf
  have := f.finite_coker_map₀ hf
  have := f.finite_coker_map₁ hf
  have e₂ : Module.finrank k (L.M ⧸ LinearMap.range (f.map.restrictScalars k)) = 0 := by
    have : Subsingleton (L.M ⧸ LinearMap.range (f.map.restrictScalars k)) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ ↦ by
        change x ∈ LinearMap.range f.map
        rw [L.range_removeSectionHom e, htop, Submodule.top_smul]
        trivial)
    exact Module.finrank_zero_of_subsingleton
  have e₀ : Module.finrank k (L.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars k)) = 0 := by
    have : Subsingleton (L.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars k)) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ ↦ by
        change x ∈ LinearMap.range f.map₀
        rw [L.range_removeSectionHom₀ e, htop₀, Submodule.top_smul]
        trivial)
    exact Module.finrank_zero_of_subsingleton
  have e₁ : Module.finrank k (L.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars k)) = 1 := by
    obtain ⟨ε, hε, hsmul⟩ := exists_fibreForm L.M₁ (C.evalSection₁ e)
    rw [show LinearMap.range (f.map₁.restrictScalars k) = LinearMap.ker ε from
      Submodule.ext fun y ↦ by
        change y ∈ LinearMap.range f.map₁ ↔ ε y = 0
        rw [L.range_removeSectionHom₁ e, fibreForm_eq_zero_iff hε hsmul]
        rfl]
    exact Hom.IsTwist.finrank_quotient_ker_eq_one hε
  rw [euler_eq_add _ L f hf, e₀, e₁, e₂]
  omega

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve
