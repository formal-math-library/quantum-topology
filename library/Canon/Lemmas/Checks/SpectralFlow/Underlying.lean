/-
The real operators underlying unbounded operators over the real or complex numbers.
-/
import Canon.Lemmas.Checks.SpectralFlow.CrossingOperator
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The underlying real operators

An unbounded operator over `𝕜 = ℝ` or `ℂ` is also a real one.  Its eigenspaces for real numbers are
the same sets of vectors, so spectral flows and multiplicities are multiplied by `[𝕜 : ℝ]`; and a
self-adjoint operator is symmetric and holds its weak solutions.

## Main results

* `Checks.CrossingSum.isSpectralFlow_iff_of_eigenspace_eq`: the spectral flow of the real family.
* `Checks.CrossingSum.exists_apply_eq_of_isSelfAdjoint`: weak solutions lie in the domain.
-/

open Module Set
open scoped InnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow

variable {𝕜 : Type*} [RCLike 𝕜]

section Count

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- If a real operator has the eigenspaces of an operator over `𝕜`, it has its spectral
subspaces. -/
theorem spectralSubspace_eq_restrictScalars {S : V →ₗ.[ℝ] V} {T : V →ₗ.[𝕜] V}
    (h : ∀ μ, eigenspace S μ = (eigenspace T μ).restrictScalars ℝ) (s : Set ℝ) :
    spectralSubspace S s = (spectralSubspace T s).restrictScalars ℝ := by
  unfold spectralSubspace
  simp_rw [Submodule.restrictScalars_iSup, h]

/-- Its multiplicities are `[𝕜 : ℝ]` times as large. -/
theorem eigenCount_eq_mul {S : V →ₗ.[ℝ] V} {T : V →ₗ.[𝕜] V}
    (h : ∀ μ, eigenspace S μ = (eigenspace T μ).restrictScalars ℝ) (s : Set ℝ) :
    eigenCount S s = finrank ℝ 𝕜 * eigenCount T s := by
  unfold eigenCount
  rw [spectralSubspace_eq_restrictScalars h, Module.finrank_mul_finrank ℝ 𝕜]
  rfl

variable {D' : ℝ → (V →ₗ.[ℝ] V)} {D : ℝ → (V →ₗ.[𝕜] V)}

/-- A family of real operators with the eigenspaces of a family over `𝕜` has its gap levels. -/
theorem isGapLevel_iff_of_eigenspace_eq
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).restrictScalars ℝ) (σ τ a : ℝ) :
    IsGapLevel D' σ τ a ↔ IsGapLevel D σ τ a := by
  have hpos : finrank ℝ 𝕜 ≠ 0 := Module.finrank_pos.ne'
  have hfin : ∀ t s, FiniteDimensional ℝ (spectralSubspace (D' t) s) ↔
      FiniteDimensional 𝕜 (spectralSubspace (D t) s) := fun t s => by
    rw [spectralSubspace_eq_restrictScalars (h t)]
    constructor
    · intro h1
      have h2 : Module.Finite ℝ (spectralSubspace (D t) s) := h1
      exact Module.Finite.of_restrictScalars_finite ℝ 𝕜 _
    · intro h1
      have h2 : Module.Finite ℝ (spectralSubspace (D t) s) := Module.Finite.trans 𝕜 _
      exact h2
  unfold IsGapLevel
  simp only [h, eigenCount_eq_mul (h _), hfin, Submodule.restrictScalars_eq_bot_iff,
    mul_right_inj' hpos]

/-- Its spectral flows are the multiples by `[𝕜 : ℝ]`. -/
theorem isSpectralFlow_iff_of_eigenspace_eq
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).restrictScalars ℝ) {a b : ℝ} {n : ℤ} :
    IsSpectralFlow D' a b (finrank ℝ 𝕜 * n) ↔ IsSpectralFlow D a b n := by
  have hpos : (finrank ℝ 𝕜 : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  unfold IsSpectralFlow IsPartitionCount
  refine exists_congr fun k => exists_congr fun t => exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ ?_
  · exact forall₂_congr fun i _ => and_congr_right fun _ => isGapLevel_iff_of_eigenspace_eq h _ _ _
  · simp only [eigenCount_eq_mul (h _), Nat.cast_mul, ← mul_sub, ← Finset.mul_sum]
    exact mul_right_inj' hpos

end Count

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗] {j T : X →L[𝕜] 𝓗}

section SelfAdjoint

variable [CompleteSpace 𝓗]

/-- A self-adjoint operator is symmetric. -/
theorem inner_apply_eq_of_isSelfAdjoint (hj : Function.Injective j)
    (hT : IsSelfAdjoint (ofDomain j T)) (v w : X) : ⟪T v, j w⟫_𝕜 = ⟪j v, T w⟫_𝕜 := by
  have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.1 hT] at h
  have hd : ∀ u, j u ∈ (ofDomain j T).domain := fun u => (mem_domain_ofPair hj _).2 ⟨u, rfl⟩
  have happ : ∀ u, ofDomain j T ⟨j u, hd u⟩ = T u := fun u => ofPair_apply hj _ u (hd u)
  rw [← happ, ← happ]
  exact h ⟨j v, hd v⟩ ⟨j w, hd w⟩

/-- The graph of a self-adjoint operator holds its weak solutions. -/
theorem exists_apply_eq_of_isSelfAdjoint (hj : Function.Injective j)
    (hT : IsSelfAdjoint (ofDomain j T)) {x y : 𝓗} (h : ∀ v, ⟪x, T v⟫_𝕜 = ⟪y, j v⟫_𝕜) :
    ∃ v, j v = x ∧ T v = y := by
  have h0 : ∀ z : (ofDomain j T).domain, ⟪y, (z : 𝓗)⟫_𝕜 = ⟪x, ofDomain j T z⟫_𝕜 := by
    rintro ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := (mem_domain_ofPair hj _).1 hz
    exact (h v).symm.trans (congrArg _ (ofPair_apply hj _ v hz).symm)
  have h1 := LinearPMap.mem_adjoint_domain_of_exists x ⟨y, h0⟩
  have h2 := LinearPMap.adjoint_apply_eq hT.dense_domain ⟨x, h1⟩ h0
  have h3 : ∃ hx : x ∈ (ofDomain j T).domain, ofDomain j T ⟨x, hx⟩ = y := by
    rw [← LinearPMap.isSelfAdjoint_def.1 hT]
    exact ⟨h1, h2⟩
  obtain ⟨hx, hxy⟩ := h3
  obtain ⟨v, rfl⟩ := (mem_domain_ofPair hj _).1 hx
  exact ⟨v, rfl, (ofPair_apply hj _ v hx).symm.trans hxy⟩

end SelfAdjoint

end Checks.CrossingSum
