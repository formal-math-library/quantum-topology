import Canon.Lemmas.KTheory.OddAutomorphism

/-!
# Odd automorphisms whose square is not one

If no element of the group is odd, an odd automorphism of a graded twisted bundle gives one of square
one: the automorphism on the even part and its inverse on the odd part.

## Main results

* `AdditionalLemmas.exists_gradation_of_odd`: the gradation that anticommutes with the given one.
-/

noncomputable section

open Bundle KTheory Supplements

namespace AdditionalLemmas

variable {τ : EquivariantTwist} {P : GradedTwistedBundle τ (.trivial τ)}

/-- Without odd elements of the group an odd automorphism gives an anticommuting gradation: itself on
the even half and its inverse on the odd half. -/
theorem exists_gradation_of_odd (hτ : τ.paritySign = 1) (q : ∀ x, P.bundle.E x ≃ₗ[ℂ] P.bundle.E x)
    (hc : Continuous fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ P.bundle.E))
    (hc' : Continuous fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, (q p.proj).symm p.snd⟩ : TotalSpace ℂ P.bundle.E))
    (hg : ∀ x v, q x (P.grading.toFun x v) = -P.grading.toFun x (q x v))
    (ho : ∀ (e : τ.extension.carrier) {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x),
      P.op e h (q x v) = q y (P.op e h v)) :
    ∃ r : P.toTwistedBundle.Gradation,
      ∀ x v, r.toFun x (P.grading.toFun x v) = -P.grading.toFun x (r.toFun x v) := by
  have hq : ∀ x v, P.grading.toFun x (q x v) = -q x (P.grading.toFun x v) := fun x v => by
    rw [hg, neg_neg]
  have hq' : ∀ x v, P.grading.toFun x ((q x).symm v) = -(q x).symm (P.grading.toFun x v) :=
    fun x v => by
      rw [← neg_eq_iff_eq_neg, eq_comm, LinearEquiv.symm_apply_eq, map_neg, hg,
        LinearEquiv.apply_symm_apply, neg_neg]
  have ho' : ∀ (e : τ.extension.carrier) {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.bundle.E x),
      P.op e h ((q x).symm v) = (q y).symm (P.op e h v) := fun e {x y} h v => by
    rw [eq_comm, LinearEquiv.symm_apply_eq, ← ho, LinearEquiv.apply_symm_apply]
  have hp := P.bundle.continuous_proj
  have half : ∀ s : ℂ, Continuous fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, (2⁻¹ : ℂ) • p.snd + s • P.grading.toFun p.proj p.snd⟩ :
        TotalSpace ℂ P.bundle.E) := fun s =>
    continuous_total_lincomb _ hp continuous_const continuous_const continuous_id
      P.grading.continuous_toFun
  have hc₁ : Continuous fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, q p.proj ((2⁻¹ : ℂ) • p.snd + (2⁻¹ : ℂ) • P.grading.toFun p.proj p.snd)⟩ :
        TotalSpace ℂ P.bundle.E) := hc.comp (half 2⁻¹)
  have hc₂ : Continuous fun p : TotalSpace ℂ P.bundle.E =>
      (⟨p.proj, (q p.proj).symm
        ((2⁻¹ : ℂ) • p.snd + (-2⁻¹ : ℂ) • P.grading.toFun p.proj p.snd)⟩ :
        TotalSpace ℂ P.bundle.E) := hc'.comp (half (-2⁻¹))
  refine ⟨
    { toFun := fun x => (q x).toLinearMap ∘ₗ ((2⁻¹ : ℂ) • LinearMap.id +
          (2⁻¹ : ℂ) • P.grading.toFun x) + (q x).symm.toLinearMap ∘ₗ
            ((2⁻¹ : ℂ) • LinearMap.id + (-2⁻¹ : ℂ) • P.grading.toFun x)
      toFun_toFun := fun x v => ?_
      continuous_toFun := (continuous_total_lincomb _ hp (continuous_const (y := 1))
        (continuous_const (y := 1)) hc₁ hc₂).congr fun p => by simp
      op_toFun := fun e {x y} h v => ?_ }, fun x v => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_add, map_smul, map_neg, hq, hq', P.grading.toFun_toFun,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    module
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_add, LinearMap.map_smulₛₗ, map_smul, map_neg, map_inv₀, map_ofNat,
      ho, ho', P.grading.op_toFun, hτ, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_add, map_smul, hq, hq', P.grading.toFun_toFun]
    module

end AdditionalLemmas

end
