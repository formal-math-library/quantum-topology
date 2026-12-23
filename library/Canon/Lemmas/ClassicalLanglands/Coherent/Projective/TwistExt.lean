import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Groups

/-!
# Ext out of a module of transition functions

Let two cocycles on finitely many opens covering a scheme be inverse to each other. The maps out
of the module of the first into `M` are then the global sections of the twist of `M` by the second,
and the higher `Ext` groups vanish when the cohomology of the twist does.

## Main results

* `AlgebraicGeometry.TransitionCocycle.subsingleton_ext_module`.
-/

universe u

open CategoryTheory Abelian TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

namespace TransitionCocycle

variable {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens} (C C' : TransitionCocycle U)
  (hinv : ∀ j k, C'.g j k = Y.presheaf.map (homOfLE (inf_comm (U j) (U k)).le).op (C.g k j))

include hinv in
/-- Maps out of the module lift along a map that is surjective on the global sections of the
twists. -/
theorem exists_comp_eq_of_surjective (hU : ⨆ j, U j = ⊤) {M N : Y.Modules} (g : M ⟶ N)
    (hg : Function.Surjective ((C.twistMap g).app ⊤)) (ψ : C'.module ⟶ N) :
    ∃ φ : C'.module ⟶ M, φ ≫ g = ψ := by
  obtain ⟨σ, hσ⟩ := exists_coordinate_eq (C := C) (W := ⊤)
    (fun j ↦ N.res inf_le_left (ψ.app (U j) (C'.generator j))) fun j k ↦ by
      have hj : U j ⊓ U k ⊓ ⊤ ≤ U j := inf_le_left.trans inf_le_left
      have hk : U j ⊓ U k ⊓ ⊤ ≤ U k := inf_le_left.trans inf_le_right
      simp only [res_res, res_app]
      rw [← Hom.app_smul]
      refine congrArg (ψ.app _) ?_
      rw [C'.res_generator hk hj, hinv]
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  obtain ⟨τ, hτ⟩ := hg σ
  obtain ⟨φ, hφ⟩ := C'.exists_hom hU (fun j ↦ M.res (le_inf le_rfl le_top) (coordinate τ j))
    fun j l ↦ by
      have hj : U j ⊓ U l ≤ U j ⊓ ⊤ := le_inf inf_le_left le_top
      have hl : U j ⊓ U l ≤ U l ⊓ ⊤ := le_inf inf_le_right le_top
      rw [res_res, res_res, res_coordinate τ hl hj, hinv]
  refine ⟨φ, C'.hom_ext_generator hU fun j ↦ ?_⟩
  rw [Hom.comp_app, ConcreteCategory.comp_apply, hφ, ← res_app, ← coordinate_twistMap, hτ, hσ,
    res_res]
  exact res_self _

include hinv in
/-- The group `Ext^{n+1}` out of the module of a cocycle into `M` vanishes with `H^{n+1}` of the
twist of `M` by the inverse cocycle. -/
theorem subsingleton_ext_module [Finite ι] (hU : ⨆ j, U j = ⊤) (n : ℕ) :
    ∀ M : Y.Modules, (∀ α : openCohomology ⊤ (C.twistModule M) (n + 1), α = 0) →
      Subsingleton (Ext.{u} C'.module M (n + 1)) := by
  have hflasque (M : Y.Modules) : (C.twistModule (Injective.under M)).IsAcyclicOn ⊤ :=
    (isFlasque_twistModule hU (isFlasque_of_injective _)).isAcyclicOn ⊤
  induction n with
  | zero =>
    intro M hM
    have hS := injectiveEmbedding_shortExact M
    have hT := shortExact_twist (C := C) hU hS
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ :=
      Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) (zero_add 1)
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    obtain ⟨φ, rfl⟩ := exists_comp_eq_of_surjective C C' hinv hU _
      (app_surjective_of_openCohomology_eq_zero hT hM) ψ
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
      hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro M hM
    have hS := injectiveEmbedding_shortExact M
    have hT := shortExact_twist (C := C) hU hS
    have h3 : ∀ β : openCohomology ⊤ (C.twistModule (injectiveEmbedding M).X₃) (n + 1), β = 0 :=
      fun β => by
        obtain ⟨γ, rfl⟩ := Ext.covariant_sequence_exact₃ _ hT β rfl (hM _)
        rw [show γ = 0 from hflasque M n γ]
        exact Ext.zero_comp _ (n + 1) _ _ (add_zero _)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α (Ext.eq_zero_of_injective _) rfl
    rw [(ih _ h3).elim β 0, Ext.zero_comp]

end TransitionCocycle

end AlgebraicGeometry
