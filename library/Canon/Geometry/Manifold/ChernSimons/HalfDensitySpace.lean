/-
The inner product on the half-densities of compact support.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityIntegral
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Square-integrable half-densities

The product of a half-density with the conjugate of another one is a density, which can be
integrated over the manifold. On the continuous half-densities which vanish outside a compact set
this is an inner product, and the completion is the Hilbert space of square-integrable
half-densities.

## Main definitions

* `ComplementaryLemmas.CompactHalfDensity I P h`: the continuous half-densities on `P` which vanish outside
  a compact set, with the inner product `⟪ψ, φ⟫ = ∫_P conj ψ · φ`.
-/

open Bundle Module MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (P : Type*) [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P] {n : ℕ} (h : finrank ℝ E = n)

/-- The continuous half-densities on `P` which vanish over the complement of a compact set. -/
def compactHalfDensities :
    Submodule ℂ C((frameBundle E (TangentSpace I : P → Type _) h).E, ℂ) where
  carrier := {ψ | ψ ∈ (frameBundle E (TangentSpace I : P → Type _) h).halfDensities ∧
    ∃ K : Set P, IsCompact K ∧
      ∀ p, (frameBundle E (TangentSpace I : P → Type _) h).proj p ∉ K → ψ p = 0}
  zero_mem' := ⟨Submodule.zero_mem _, ∅, isCompact_empty, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨hψ, K, hK, hK0⟩ ⟨hφ, L, hL, hL0⟩ ↦ ⟨Submodule.add_mem _ hψ hφ, K ∪ L,
    hK.union hL, fun p hp ↦ by
      rw [ContinuousMap.add_apply, hK0 p fun h ↦ hp (Or.inl h), hL0 p fun h ↦ hp (Or.inr h),
        add_zero]⟩
  smul_mem' := fun a _ ⟨hψ, K, hK, hK0⟩ ↦ ⟨Submodule.smul_mem _ a hψ, K, hK, fun p hp ↦ by
    rw [ContinuousMap.smul_apply, hK0 p hp, smul_zero]⟩

/-- The space of continuous half-densities on `P` which vanish over the complement of a compact set.
It carries the inner product `⟪ψ, φ⟫ = ∫_P conj ψ · φ`, the integral of a density, and not the
topology of the space of continuous functions. -/
def CompactHalfDensity : Type _ := compactHalfDensities I P h

namespace CompactHalfDensity

instance : AddCommGroup (CompactHalfDensity I P h) :=
  inferInstanceAs (AddCommGroup (compactHalfDensities I P h))

instance : Module ℂ (CompactHalfDensity I P h) :=
  inferInstanceAs (Module ℂ (compactHalfDensities I P h))

variable {I P h}

/-- The product of a half-density with the conjugate of another one is a density. -/
theorem conj_mul_smul (ψ φ : CompactHalfDensity I P h) (g : GL (Fin n) ℝ)
    (p : (frameBundle E (TangentSpace I : P → Type _) h).E) :
    conj (ψ.1 (op g • p)) * φ.1 (op g • p) =
      ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) : ℝ) : ℂ) * (conj (ψ.1 p) * φ.1 p) := by
  have hg : |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 : ℝ) =
      |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) *
        |(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), add_halves]
  rw [ψ.2.1 g p, φ.2.1 g p, hg, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, mul_mul_mul_comm]

/-- The square of the absolute value of a half-density is a density. -/
theorem normSq_smul (ψ : CompactHalfDensity I P h) (g : GL (Fin n) ℝ)
    (p : (frameBundle E (TangentSpace I : P → Type _) h).E) :
    Complex.normSq (ψ.1 (op g • p)) =
      |(g : Matrix (Fin n) (Fin n) ℝ).det| * Complex.normSq (ψ.1 p) := by
  have hψ := conj_mul_smul ψ ψ g p
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, Real.rpow_one,
    ← Complex.ofReal_mul] at hψ
  exact Complex.ofReal_injective hψ

variable [MeasurableSpace E] [BorelSpace E] [T2Space P] [SigmaCompactSpace P]

/-- The inner product `⟪ψ, φ⟫ = ∫_P conj ψ · φ` of half-densities. -/
@[implicit_reducible]
def innerCore : InnerProductSpace.Core ℂ (CompactHalfDensity I P h) where
  inner ψ φ := densityIntegral I h fun p ↦ conj (ψ.1 p) * φ.1 p
  conj_inner_symm ψ φ := by
    rw [← densityIntegral_conj]
    refine congrArg _ (funext fun p ↦ ?_)
    rw [map_mul, Complex.conj_conj, mul_comm]
  re_inner_nonneg ψ := by
    simp only [← Complex.normSq_eq_conj_mul_self]
    exact re_densityIntegral_nonneg I h (normSq_smul ψ) fun p ↦ Complex.normSq_nonneg _
  add_left ψ φ χ := by
    obtain ⟨K, hK, hK0⟩ := χ.2.2
    refine Eq.trans (congrArg _ (funext fun p ↦ ?_)) (densityIntegral_add I h (conj_mul_smul ψ χ)
      (conj_mul_smul φ χ) ((Complex.continuous_conj.comp ψ.1.continuous).mul χ.1.continuous)
      ((Complex.continuous_conj.comp φ.1.continuous).mul χ.1.continuous) hK hK
      (fun p hp ↦ by rw [hK0 p hp, mul_zero]) fun p hp ↦ by rw [hK0 p hp, mul_zero])
    exact (congrArg (· * χ.1 p) (map_add conj (ψ.1 p) (φ.1 p))).trans (add_mul _ _ _)
  smul_left ψ φ a := by
    rw [← densityIntegral_smul]
    refine congrArg _ (funext fun p ↦ ?_)
    exact (congrArg (· * φ.1 p) (map_mul conj a (ψ.1 p))).trans (mul_assoc _ _ _)
  definite ψ h0 := by
    obtain ⟨K, hK, hK0⟩ := ψ.2.2
    simp only [← Complex.normSq_eq_conj_mul_self] at h0
    exact Subtype.ext (ContinuousMap.ext fun p ↦ Complex.normSq_eq_zero.1
      (eq_zero_of_densityIntegral_eq_zero I h (normSq_smul ψ) (fun p ↦ Complex.normSq_nonneg _)
        (Complex.continuous_normSq.comp ψ.1.continuous) hK
        (fun p hp ↦ by rw [hK0 p hp, map_zero]) h0 p))

instance : NormedAddCommGroup (CompactHalfDensity I P h) := innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ (CompactHalfDensity I P h) :=
  InnerProductSpace.ofCore innerCore.toCore

end CompactHalfDensity

end ComplementaryLemmas
