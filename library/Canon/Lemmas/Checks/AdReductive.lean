/-
Reductive homomorphisms to `PGL_m(ℝ)` and semisimple representations.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Mathlib.RepresentationTheory.Semisimple

/-!
# Reductive homomorphisms and semisimple representations

A homomorphism `ρ : Γ → PGL_m(ℝ)` acts on the Lie algebra `sl_m(ℝ)` by the adjoint representation.
It is reductive exactly when this representation is semisimple.

## Main statements

* `Checks.AdReductive.isAdReductive_iff`: reductive means that the adjoint action is semisimple.
-/

namespace Checks.AdReductive

open FockGoncharov Matrix

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- Conjugation of the traceless matrices by invertible matrices. -/
@[simps]
noncomputable def conjugation (m : ℕ) : GL (Fin m) ℝ →* Module.End ℝ (traceZero m) where
  toFun A :=
    { toFun := fun X => ⟨A * X.1 * (A⁻¹ : GL (Fin m) ℝ), by
        have hX : Matrix.trace X.1 = 0 := X.2
        change Matrix.trace (_ : Matrix (Fin m) (Fin m) ℝ) = 0
        rw [trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul, hX]⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  map_one' := by ext X; simp
  map_mul' A B := by
    ext1 X
    exact Subtype.ext (by simp [Matrix.mul_assoc])

/-- Scalar matrices act trivially by conjugation. -/
theorem center_le_ker (m : ℕ) : Subgroup.center (GL (Fin m) ℝ) ≤ (conjugation m).ker := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  rintro _ ⟨u, rfl⟩
  refine LinearMap.ext fun X => Subtype.ext ?_
  change _ * X.1 * ((GeneralLinearGroup.scalar (Fin m) u)⁻¹ : GL (Fin m) ℝ).1 = X.1
  rw [← map_inv]
  ext i j
  simp [-map_inv, mul_right_comm]

/-- The adjoint representation `Ad ∘ ρ` of `Γ` on the traceless matrices. -/
noncomputable def adjoint (ρ : Γ →* RealPGL m) : Representation ℝ Γ (traceZero m) :=
  (QuotientGroup.lift _ (conjugation m) (center_le_ker m)).comp ρ

/-- The adjoint representation is conjugation by any lift. -/
theorem coe_adjoint_apply (ρ : Γ →* RealPGL m) {γ : Γ} {A : GL (Fin m) ℝ}
    (hA : (A : RealPGL m) = ρ γ) (X : traceZero m) :
    (adjoint ρ γ X : Matrix (Fin m) (Fin m) ℝ) = A * X.1 * (A⁻¹ : GL (Fin m) ℝ) := by
  have h : adjoint ρ γ = conjugation m A := by
    change QuotientGroup.lift _ (conjugation m) (center_le_ker m) (ρ γ) = _
    rw [← hA]
    rfl
  rw [h]
  rfl

/-- A space of traceless matrices is stable under the adjoint action of `ρ` exactly when it is
a subrepresentation of the adjoint representation. -/
theorem isAdStable_map_iff (ρ : Γ →* RealPGL m) (W : Submodule ℝ (traceZero m)) :
    IsAdStable ρ (W.map (traceZero m).subtype) ↔ ∀ γ, ∀ X ∈ W, adjoint ρ γ X ∈ W := by
  constructor
  · intro h γ X hX
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
    have := h γ A hA X ⟨X, hX, rfl⟩
    rw [← coe_adjoint_apply ρ hA] at this
    obtain ⟨Y, hY, hYX⟩ := this
    rwa [← Subtype.ext hYX]
  · rintro h γ A hA _ ⟨X, hX, rfl⟩
    exact ⟨_, h γ X hX, coe_adjoint_apply ρ hA X⟩

/-- **Reductive homomorphisms.** A homomorphism to `PGL_m(ℝ)` is reductive exactly when its adjoint
representation is semisimple. -/
theorem isAdReductive_iff (ρ : Γ →* RealPGL m) :
    IsAdReductive ρ ↔ (adjoint ρ).IsSemisimpleRepresentation := by
  have hinj := (traceZero m).injective_subtype
  constructor
  · refine fun h => ⟨fun σ => ?_⟩
    obtain ⟨W', hs, hd, hu⟩ := h (σ.toSubmodule.map (traceZero m).subtype)
      (Submodule.map_subtype_le _ _) ((isAdStable_map_iff ρ _).2 σ.apply_mem_toSubmodule)
    obtain ⟨V, rfl⟩ : ∃ V : Submodule ℝ (traceZero m), V.map (traceZero m).subtype = W' :=
      ⟨W'.comap (traceZero m).subtype, by
        rw [Submodule.map_comap_subtype, inf_eq_right, ← hu]; exact le_sup_right⟩
    refine ⟨⟨V, (isAdStable_map_iff ρ V).1 hs⟩, ?_, ?_⟩
    · rw [disjoint_iff]
      refine Subrepresentation.toSubmodule_injective (Submodule.map_injective_of_injective hinj ?_)
      change (σ.toSubmodule ⊓ V).map _ = (⊥ : Submodule ℝ (traceZero m)).map _
      rw [Submodule.map_inf _ hinj, disjoint_iff.1 hd, Submodule.map_bot]
    · rw [codisjoint_iff]
      refine Subrepresentation.toSubmodule_injective (Submodule.map_injective_of_injective hinj ?_)
      change (σ.toSubmodule ⊔ V).map _ = (⊤ : Submodule ℝ (traceZero m)).map _
      rw [Submodule.map_sup, hu, Submodule.map_subtype_top]
  · intro h W hW hs
    obtain ⟨V, rfl⟩ : ∃ V : Submodule ℝ (traceZero m), V.map (traceZero m).subtype = W :=
      ⟨W.comap (traceZero m).subtype, by rwa [Submodule.map_comap_subtype, inf_eq_right]⟩
    obtain ⟨σ, hσ⟩ := h.exists_isCompl ⟨V, (isAdStable_map_iff ρ V).1 hs⟩
    refine ⟨σ.toSubmodule.map (traceZero m).subtype,
      (isAdStable_map_iff ρ _).2 σ.apply_mem_toSubmodule, ?_, ?_⟩
    · exact Submodule.disjoint_map hinj
        (disjoint_iff.2 (congrArg Subrepresentation.toSubmodule (disjoint_iff.1 hσ.disjoint)))
    · rw [← Submodule.map_sup]
      exact (congrArg (Submodule.map _) (congrArg Subrepresentation.toSubmodule
        (codisjoint_iff.1 hσ.codisjoint))).trans (Submodule.map_subtype_top _)

end Checks.AdReductive
