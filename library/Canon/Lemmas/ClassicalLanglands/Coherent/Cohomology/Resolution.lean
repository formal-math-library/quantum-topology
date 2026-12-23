import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Groups
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Cohomology from acyclic resolutions

If `0 ⟶ M ⟶ K⁰ ⟶ K¹ ⟶ …` is exact and every `Kᵏ` is acyclic on `W`, the cohomology of `M` over
`W` in a positive degree `n` vanishes if and only if the sections over `W` of the complex are
exact in degree `n`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {W : X.Opens}

/-- In a short exact sequence with acyclic middle term, `H¹` of the first term vanishes exactly
when sections of the last term lift. -/
lemma forall_openCohomology_one_eq_zero_iff {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : S.X₂.IsAcyclicOn W) :
    (∀ α : openCohomology W S.X₁ 1, α = 0) ↔ Function.Surjective (S.g.app W) :=
  ⟨app_surjective_of_openCohomology_eq_zero hS,
    fun h α ↦ eq_zero_of_app_surjective hS h α (h₂ 0 _)⟩

/-- In a short exact sequence with acyclic middle term, the cohomology shifts by one degree. -/
lemma forall_openCohomology_succ_eq_zero_iff {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : S.X₂.IsAcyclicOn W) (n : ℕ) :
    (∀ α : openCohomology W S.X₁ (n + 1 + 1), α = 0) ↔
      ∀ α : openCohomology W S.X₃ (n + 1), α = 0 := by
  constructor
  · intro h α
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS α rfl (h _)
    rw [h₂ n β, Abelian.Ext.zero_comp]
  · intro h α
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS α (h₂ (n + 1) _) rfl
    rw [h β, Abelian.Ext.zero_comp]

variable (K : CochainComplex X.Modules ℕ)

/-- The short exact sequence of cycles in degree `k`. -/
abbrev cyclesSequence (k : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι (K.d k (k + 1)))
    (kernel.lift (K.d (k + 1) (k + 1 + 1)) (K.d k (k + 1)) (K.d_comp_d _ _ _))
    (by rw [← cancel_mono (kernel.ι _)]; simp)

variable {K}

lemma cyclesSequence_shortExact (hK : ∀ k, (K.sc' k (k + 1) (k + 1 + 1)).Exact) (k : ℕ) :
    (cyclesSequence K k).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T} g hg ↦
    ⟨kernel.lift _ g (by
      have := hg =≫ kernel.ι (K.d (k + 1) (k + 1 + 1))
      simpa using this), kernel.lift_ι _ _ _⟩)
  epi_g := (K.sc' k (k + 1) (k + 1 + 1)).exact_iff_epi_kernel_lift.mp (hK k)

/-- The cohomology of the cycles in degree `k` is read off from the sections of the complex. -/
theorem forall_openCohomology_cycles_eq_zero_iff
    (hK : ∀ k, (K.sc' k (k + 1) (k + 1 + 1)).Exact) (hW : ∀ k, (K.X k).IsAcyclicOn W) (n k : ℕ) :
    (∀ α : openCohomology W (kernel (K.d k (k + 1))) (n + 1), α = 0) ↔
      ∀ s : Γ(K.X (k + n + 1), W), (K.d (k + n + 1) (k + n + 1 + 1)).app W s = 0 →
        ∃ t : Γ(K.X (k + n), W), (K.d (k + n) (k + n + 1)).app W t = s := by
  induction n generalizing k with
  | zero =>
    rw [forall_openCohomology_one_eq_zero_iff (cyclesSequence_shortExact hK k) (hW k)]
    let i := kernel.ι (K.d (k + 1) (k + 1 + 1))
    constructor
    · intro h s hs
      obtain ⟨z, hz⟩ := exists_app_eq_of_exact
        (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk i _ (kernel.condition _))
          (kernelIsKernel _)) W s hs
      obtain ⟨t, ht⟩ := h z
      refine ⟨t, ?_⟩
      rw [← hz, ← ht]
      exact (congr(($(kernel.lift_ι (K.d (k + 1) (k + 1 + 1)) (K.d k (k + 1))
        (K.d_comp_d _ _ _))).app W t)).symm
    · intro h z
      have hi : i ≫ K.d (k + 1) (k + 1 + 1) = 0 := kernel.condition _
      obtain ⟨t, ht⟩ := h (i.app W z) (congr(($hi).app W z))
      refine ⟨t, app_injective_of_mono i W ?_⟩
      exact (congr(($(kernel.lift_ι (K.d (k + 1) (k + 1 + 1)) (K.d k (k + 1))
        (K.d_comp_d _ _ _))).app W t)).trans ht
  | succ n ih =>
    rw [forall_openCohomology_succ_eq_zero_iff (cyclesSequence_shortExact hK k) (hW k),
      ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

variable {M : X.Modules}

/-- The cohomology of a module with an acyclic resolution. -/
theorem forall_openCohomology_eq_zero_iff (ε : M ⟶ K.X 0) [Mono ε] (w : ε ≫ K.d 0 1 = 0)
    (hε : (ShortComplex.mk ε _ w).Exact) (hK : ∀ k, (K.sc' k (k + 1) (k + 1 + 1)).Exact)
    (hW : ∀ k, (K.X k).IsAcyclicOn W) (n : ℕ) :
    (∀ α : openCohomology W M (n + 1), α = 0) ↔
      ∀ s : Γ(K.X (n + 1), W), (K.d (n + 1) (n + 1 + 1)).app W s = 0 →
        ∃ t : Γ(K.X n, W), (K.d n (n + 1)).app W t = s := by
  let e : kernel (K.d 0 1) ≅ M :=
    (kernelIsKernel (K.d 0 1)).conePointUniqueUpToIso hε.fIsKernel
  have h := forall_openCohomology_cycles_eq_zero_iff hK hW n 0
  rw [show (0 : ℕ) + n = n from zero_add n] at h
  refine Iff.trans ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩ h
  · rw [← Abelian.Ext.comp_mk₀_id α, ← e.hom_inv_id, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, h (α.comp _ _), Abelian.Ext.zero_comp]
  · rw [← Abelian.Ext.comp_mk₀_id α, ← e.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, h (α.comp _ _), Abelian.Ext.zero_comp]

end AlgebraicGeometry.Scheme.Modules
