/-
The endomorphisms of the standard representation of `GL n ℂ` in the category of formal
representations.
-/
import Canon.DrinfeldCategory.Group
import Canon.Lemmas.DrinfeldCategory.Standard

/-!
# The standard formal representation of the general linear group

The category of formal representations of `GL n ℂ` is linear over `ℂ⟦ħ⟧`
(`LinearAlgebraicGroup.IsFormalRep.linear`).  This file computes a concrete morphism space: the
endomorphisms of the standard representation on column vectors are the multiples `s • 𝟙` of the
identity by the series `s`, each by exactly one `s`.

## Main results

* `Checks.FormalReps.exists_standard`: the ring of endomorphisms of the standard object is
  `ℂ⟦ħ⟧`.
-/

open CategoryTheory LinearAlgebraicGroup
open scoped Matrix.Norms.L2Operator

namespace Checks.FormalReps

variable (n : Type) [Fintype n] [DecidableEq n]

/-- The standard representation of `GL n ℂ` on column vectors as a formal representation. -/
private noncomputable def standard : (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory :=
  ⟨TopologicallyFreeLieModule.ofLieHom (standardAction ⊤),
    ofLieHom_spec ⊤ (standardRep ⊤) (standardAction ⊤) (isRational_standardRep ⊤)
      (isDifferential_standardRep ⊤)⟩

private theorem smul_id_apply (s : PowerSeries ℂ) (j : ℕ) (v : n → ℂ) :
    (s • 𝟙 (standard n)).hom.1 j v = PowerSeries.coeff j s • v := by
  change FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap ℂ (Module.End ℂ (n → ℂ)))))
    (FormalHom.const LinearMap.id) j v = _
  rw [FormalHom.comp_const_id, FormalHom.ofSeries_apply, PowerSeries.coeff_map,
    Module.algebraMap_end_apply]

private theorem exists_smul_of_comp {F : ℕ → ((n → ℂ) →ₗ[ℂ] (n → ℂ))}
    (hF : ∀ A : Matrix n n ℂ, FormalHom.comp F (FormalHom.ofSeries (PowerSeries.C A.toLin')) =
      FormalHom.comp (FormalHom.ofSeries (PowerSeries.C A.toLin')) F) (j : ℕ) :
    ∃ c : ℂ, ∀ v, F j v = c • v := by
  have hA : ∀ A : Matrix n n ℂ, F j ∘ₗ A.toLin' = A.toLin' ∘ₗ F j := fun A => by
    have h1 : FormalHom.ofSeries (PowerSeries.C A.toLin') = FormalHom.const A.toLin' :=
      funext fun i => PowerSeries.coeff_C i _
    have h := hF A
    rw [h1, FormalHom.comp_const, FormalHom.const_comp] at h
    exact congrFun h j
  obtain ⟨c, hc⟩ : (F j).toMatrix' ∈ Set.range (Matrix.scalar n) :=
    Matrix.mem_range_scalar_of_commute_single fun a b _ => by
      have h := congrArg LinearMap.toMatrix' (hA (Matrix.single a b 1))
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at h
      exact h.symm
  refine ⟨c, fun v => ?_⟩
  rw [← Matrix.toLin'_toMatrix' (F j), ← hc, Matrix.toLin'_apply]
  simp

/-- The standard representation of `GL n ℂ`, `n` not empty, is a formal representation of rank
`n`, and a series `s` in `ℂ⟦ħ⟧` goes bijectively to the endomorphism `s • 𝟙` of it. -/
theorem exists_standard [Nonempty n] :
    ∃ S : (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory,
      Module.finrank ℂ S.obj.V = Fintype.card n ∧
        Function.Bijective fun s : PowerSeries ℂ => s • 𝟙 S := by
  refine ⟨standard n, Module.finrank_pi ℂ, fun s s' h => ?_, fun f => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : n → ℂ)
    ext j
    refine smul_left_injective ℂ hv ?_
    change PowerSeries.coeff j s • v = PowerSeries.coeff j s' • v
    rw [← smul_id_apply, ← smul_id_apply]
    exact congrArg (fun g : standard n ⟶ standard n => g.hom.1 j v) h
  · choose c hc using exists_smul_of_comp n (F := f.hom.1) fun A => by
      have h := TopologicallyFreeLieModule.ofLieHom_ρ (standardAction ⊤)
        ⟨A, mem_lieAlgebra_of_eq_top rfl A⟩
      have h' := f.hom.2 ⟨A, mem_lieAlgebra_of_eq_top rfl A⟩
      exact h ▸ h'
    refine ⟨PowerSeries.mk c, ObjectProperty.hom_ext _ (Subtype.ext (funext fun j => ?_))⟩
    exact LinearMap.ext fun v => (smul_id_apply n _ j v).trans
      ((congrArg (· • v) (PowerSeries.coeff_mk j c)).trans (hc j v).symm)

end Checks.FormalReps
