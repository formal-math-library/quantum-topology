import Canon.Lemmas.ComplementaryLemmas.CompactProjective.Dualizable
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Compact projective vector spaces

Over vector spaces, the enriched hom-functor out of a space preserves small weighted colimits
exactly if the space is finite-dimensional.
-/

universe u

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.CompactProjective

variable {k : Type u} [Field k]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

open TensorProduct in
/-- Only finite-dimensional vector spaces have a dual. -/
theorem finite_of_hasLeftDual (M : ModuleCat.{u} k) [HasLeftDual M] : Module.Finite k M := by
  let D : ModuleCat.{u} k := ᘁM
  let ε : M ⊗[k] D →ₗ[k] k := (ε_ (ᘁM) M).hom
  let φ (m : M) : D ⊗[k] M →ₗ[k] M := TensorProduct.lid k M ∘ₗ ε.rTensor M ∘ₗ
    (TensorProduct.assoc k M D M).symm ∘ₗ TensorProduct.mk k M _ m
  let t₀ : D ⊗[k] M := (η_ (ᘁM) M).hom (1 : k)
  have hφ (m : M) : φ m t₀ = m := by
    have h : ε.rTensor M ((TensorProduct.assoc k M D M).symm (m ⊗ₜ t₀)) =
        (TensorProduct.lid k M).symm (TensorProduct.rid k M (m ⊗ₜ[k] (1 : k))) :=
      ConcreteCategory.congr_hom (ExactPairing.coevaluation_evaluation (ᘁM) M) (m ⊗ₜ[k] (1 : k))
    rw [LinearEquiv.eq_symm_apply, TensorProduct.rid_tmul, one_smul] at h
    exact h
  have key (t : D ⊗[k] M) : ∃ N : Submodule k M, N.FG ∧ ∀ m, φ m t ∈ N := by
    induction t with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun m => by simp⟩
    | tmul f y =>
      exact ⟨Submodule.span k {y}, Submodule.fg_span_singleton y, fun m =>
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩
    | add t t' h h' =>
      obtain ⟨N, hN, h⟩ := h
      obtain ⟨N', hN', h'⟩ := h'
      refine ⟨N ⊔ N', hN.sup hN', fun m => ?_⟩
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (h m)) (Submodule.mem_sup_right (h' m))
  obtain ⟨N, hN, h⟩ := key t₀
  refine ⟨?_⟩
  rwa [← eq_top_iff.2 fun m _ => hφ m ▸ h m]

/-- A finite-dimensional vector space has a dual. -/
theorem nonempty_hasLeftDual_of_finite (M : ModuleCat.{u} k) [Module.Finite k M] :
    Nonempty (HasLeftDual M) := by
  let D := ModuleCat.of k (Module.Dual k M)
  let : ExactPairing M D := {
    coevaluation' := ModuleCat.ofHom (coevaluation k M)
    evaluation' := ModuleCat.ofHom (contractLeft k M)
    coevaluation_evaluation' := by
      ext : 1
      exact contractLeft_assoc_coevaluation k M
    evaluation_coevaluation' := by
      ext : 1
      exact contractLeft_assoc_coevaluation' k M }
  exact ⟨@HasLeftDual.mk _ _ _ _ _ (BraidedCategory.exactPairing_swap M D)⟩

/-- Over vector spaces, the enriched hom-functor out of `M` preserves small weighted colimits
exactly if `M` is finite-dimensional. -/
theorem preservesWeightedColimits_iff_finite (M : ModuleCat.{u} k) :
    PreservesWeightedColimits (closedEnrichedCoyoneda (ModuleCat.{u} k) M) ↔ Module.Finite k M :=
  (preservesWeightedColimits_iff_hasLeftDual M).trans
    ⟨fun ⟨_⟩ => finite_of_hasLeftDual M, fun h =>
      have := h
      nonempty_hasLeftDual_of_finite M⟩

end ComplementaryLemmas.CompactProjective
