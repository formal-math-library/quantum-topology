/-
Scalar operators `c • 1` on an inner product space: spectrum, eigenspaces and their spans.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Scalar operators

The operator `c • 1` of an inner product space `𝓗` over `𝕜 = ℝ` or `ℂ` has the single point `c`
in its spectrum, its eigenspace for `c` is the whole space and its other eigenspaces vanish.
For a real `r` the operator `(r : 𝕜) • 1` is self-adjoint, and the span of its eigenspaces for
the eigenvalues in a set `s` of reals is everything or zero according to whether `r ∈ s`.
The statements are about Mathlib's spectrum and eigenspaces only.
-/

namespace ContinuousLinearMap

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]

/-- The spectrum of the scalar operator `c • 1` of a nonzero space is `{c}`. -/
theorem spectrum_smul_one [Nontrivial 𝓗] (c : 𝕜) :
    spectrum 𝕜 (c • (1 : 𝓗 →L[𝕜] 𝓗)) = {c} := by
  have : Nontrivial (𝓗 →L[𝕜] 𝓗) := NormOneClass.nontrivial
  rw [← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]

/-- Every vector is an eigenvector of `c • 1` for `c`. -/
theorem eigenspace_smul_one_self (c : 𝕜) :
    Module.End.eigenspace ((c • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) c = ⊤ :=
  eq_top_iff.2 fun x _ => by
    rw [Module.End.mem_eigenspace_iff]
    simp

/-- The operator `c • 1` has no eigenvector for `μ ≠ c`. -/
theorem eigenspace_smul_one_of_ne {c μ : 𝕜} (h : μ ≠ c) :
    Module.End.eigenspace ((c • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) μ = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx
    have hx' : c • x = μ • x := by simpa using hx
    rw [Submodule.mem_bot]
    by_contra hx0
    exact h (smul_left_injective 𝕜 hx0 hx').symm

/-- The eigenspaces of `(r : 𝕜) • 1` for the eigenvalues in a set containing `r` span the
space. -/
theorem iSup_eigenspace_ofReal_smul_one_of_mem {r : ℝ} {s : Set ℝ} (h : r ∈ s) :
    (⨆ μ ∈ s, Module.End.eigenspace
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) = ⊤ :=
  eq_top_iff.2 (le_iSup₂_of_le r h (eigenspace_smul_one_self _).ge)

/-- The operator `(r : 𝕜) • 1` has no eigenvector for an eigenvalue in a set without `r`. -/
theorem iSup_eigenspace_ofReal_smul_one_of_notMem {r : ℝ} {s : Set ℝ} (h : r ∉ s) :
    (⨆ μ ∈ s, Module.End.eigenspace
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) = ⊥ :=
  eq_bot_iff.2 (iSup₂_le fun μ hμ => (eigenspace_smul_one_of_ne fun hμr =>
    h ((RCLike.ofReal_injective (K := 𝕜) hμr : μ = r) ▸ hμ)).le)

open Classical in
/-- The dimension of the span of the eigenspaces of `(r : 𝕜) • 1` for the eigenvalues in a set
`s` of reals: the dimension of the space if `r ∈ s`, zero otherwise. -/
theorem finrank_iSup_eigenspace_ofReal_smul_one (r : ℝ) (s : Set ℝ) :
    Module.finrank 𝕜 ↥(⨆ μ ∈ s, Module.End.eigenspace
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) =
      if r ∈ s then Module.finrank 𝕜 𝓗 else 0 := by
  split_ifs with h
  · rw [iSup_eigenspace_ofReal_smul_one_of_mem h, finrank_top]
  · rw [iSup_eigenspace_ofReal_smul_one_of_notMem h, finrank_bot]

/-- The span of the eigenspaces of `(r : 𝕜) • 1` for the eigenvalues in a set of reals
containing `r` has the dimension of the space. -/
theorem finrank_iSup_eigenspace_ofReal_smul_one_of_mem {r : ℝ} {s : Set ℝ} (h : r ∈ s) :
    Module.finrank 𝕜 ↥(⨆ μ ∈ s, Module.End.eigenspace
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) =
      Module.finrank 𝕜 𝓗 := by
  rw [iSup_eigenspace_ofReal_smul_one_of_mem h, finrank_top]

/-- The span of the eigenspaces of `(r : 𝕜) • 1` for the eigenvalues in a set of reals without
`r` has dimension zero. -/
theorem finrank_iSup_eigenspace_ofReal_smul_one_of_notMem {r : ℝ} {s : Set ℝ} (h : r ∉ s) :
    Module.finrank 𝕜 ↥(⨆ μ ∈ s, Module.End.eigenspace
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) = 0 := by
  rw [iSup_eigenspace_ofReal_smul_one_of_notMem h, finrank_bot]

/-- A real `μ` is an eigenvalue of `(r : 𝕜) • 1` on a nonzero space exactly when `μ = r`. -/
theorem hasEigenvalue_ofReal_smul_one_iff [Nontrivial 𝓗] (r μ : ℝ) :
    Module.End.HasEigenvalue
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜) ↔ μ = r := by
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro h
    by_contra hne
    exact h (eigenspace_smul_one_of_ne fun hμr => hne (RCLike.ofReal_injective hμr))
  · rintro rfl
    rw [eigenspace_smul_one_self]
    exact top_ne_bot

open Classical in
/-- The number of distinct eigenvalues of `(r : 𝕜) • 1` on a nonzero space in a set `s` of
reals: one if `r ∈ s`, zero otherwise. -/
theorem ncard_setOf_hasEigenvalue_ofReal_smul_one [Nontrivial 𝓗] (r : ℝ) (s : Set ℝ) :
    Set.ncard {μ : ℝ | μ ∈ s ∧ Module.End.HasEigenvalue
      (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)} =
      if r ∈ s then 1 else 0 := by
  split_ifs with h
  · have : {μ : ℝ | μ ∈ s ∧ Module.End.HasEigenvalue
        (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)} = {r} := by
      ext μ
      rw [Set.mem_ofPred_eq, hasEigenvalue_ofReal_smul_one_iff, Set.mem_singleton_iff]
      exact ⟨fun hμ => hμ.2, fun hμ => ⟨hμ ▸ h, hμ⟩⟩
    rw [this, Set.ncard_singleton]
  · have : {μ : ℝ | μ ∈ s ∧ Module.End.HasEigenvalue
        (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)} = ∅ := by
      ext μ
      rw [Set.mem_ofPred_eq, hasEigenvalue_ofReal_smul_one_iff]
      exact ⟨fun hμ => h (hμ.2 ▸ hμ.1), fun hμ => (Set.notMem_empty _ hμ).elim⟩
    rw [this, Set.ncard_empty]

/-- A real `a ≠ r` is not in the spectrum of `(r : 𝕜) • 1`. -/
theorem notMem_spectrum_ofReal_smul_one [Nontrivial 𝓗] {r a : ℝ} (h : r ≠ a) :
    ((a : ℝ) : 𝕜) ∉ spectrum 𝕜 ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) := by
  rw [spectrum_smul_one, Set.mem_singleton_iff, RCLike.ofReal_inj]
  exact fun h' => h h'.symm

/-- The operator `(r : 𝕜) • 1` of a nonzero finite-dimensional space and a real `a` other
than `r` and `-r`: neither `a` nor `-a` is in the spectrum, the spectrum has finitely many
reals in `[-a, a]`, and the eigenspaces are finite-dimensional. -/
theorem window_ofReal_smul_one [Nontrivial 𝓗] [FiniteDimensional 𝕜 𝓗] {r a : ℝ} (h1 : r ≠ a)
    (h2 : r ≠ -a) :
    ((a : ℝ) : 𝕜) ∉ spectrum 𝕜 ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) ∧
      ((-a : ℝ) : 𝕜) ∉ spectrum 𝕜 ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) ∧
      {μ : ℝ | μ ∈ Set.Icc (-a) a ∧
        ((μ : ℝ) : 𝕜) ∈ spectrum 𝕜 ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗))}.Finite ∧
      ∀ μ ∈ Set.Icc (-a) a, FiniteDimensional 𝕜 (Module.End.eigenspace
        (((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗) : 𝓗 →L[𝕜] 𝓗) : Module.End 𝕜 𝓗) ((μ : ℝ) : 𝕜)) :=
  ⟨notMem_spectrum_ofReal_smul_one h1, notMem_spectrum_ofReal_smul_one h2,
    (Set.finite_singleton r).subset fun μ hμ => by
      have := hμ.2
      rw [spectrum_smul_one, Set.mem_singleton_iff, RCLike.ofReal_inj] at this
      exact this,
    fun _ _ => inferInstance⟩

/-- A real multiple of the identity is self-adjoint. -/
theorem isSelfAdjoint_ofReal_smul_one [CompleteSpace 𝓗] (r : ℝ) :
    IsSelfAdjoint ((r : 𝕜) • (1 : 𝓗 →L[𝕜] 𝓗)) :=
  IsSelfAdjoint.smul (RCLike.conj_ofReal r) (IsSelfAdjoint.one _)

end ContinuousLinearMap
