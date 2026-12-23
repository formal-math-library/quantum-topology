/-
Compact groups over `O(n)` with a reversal of time are symmetry types.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs
import Canon.Lemmas.Checks.SymmetryType.LorentzianForm
import Canon.Lemmas.FurtherNotions.Stabilization.OrthogonalRepresentation
import Canon.Lemmas.StableHomotopy.PlaneLift

/-!
# Compact groups over `O(n)` with a reversal of time

A continuous homomorphism `ρ : K → O(n)` from a compact group with a faithful orthogonal
representation has a Lorentzian real form if its image contains `SO(n)` and the group has a reversal
of time (`Checks.LorentzianForm.IsTimeReversal`).

## Main results

* `Checks.LorentzianForm.IsTimeReversal.exists_symmetryType`: a compact group with a reversal of
  time is a symmetry type.
* `Checks.LorentzianForm.exists_symmetryType_of_involution`: so is a compact Lie group with an
  involution over the conjugation by the Lorentz form that is trivial on the kernel of `ρ`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Checks.LorentzianForm

open AlgebraicHull JonesRep SymmetryType SymmetryType.PlaneLift

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {N n : ℕ} {φ : K →* orthogonalGroup (Fin N) ℝ} {ρ : K →* orthogonalGroup (Fin n) ℝ}

/-- A complex skew-symmetric matrix is a combination of the generators of coordinate rotations. -/
theorem sum_planeGenerator_eq {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᵀ = -J) :
    ∑ p : Fin n × Fin n, (J p.2 p.1 / 2) • (planeGenerator p.1 p.2).map (algebraMap ℝ ℂ) = J := by
  ext r c
  have h : J c r = -J r c := congrFun (congrFun hJ r) c
  simp [planeGenerator, Matrix.sum_apply, Fintype.sum_prod_type, vecMulVec_apply, Pi.single_apply,
    mul_sub, Finset.sum_sub_distrib, apply_ite Complex.ofReal, h]
  ring

omit [IsTopologicalGroup K] in
/-- If the group reaches the rotations, then every complex skew-symmetric matrix is the last block
of a matrix of the Lie algebra of its hull. -/
theorem exists_lastBlock_eq (hφ : Continuous φ) (hρ : Continuous ρ)
    (hSO : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∃ k, ρ k = A) {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᵀ = -J) :
    ∃ Y ∈ lieSet (hull (pair φ ρ)), lastBlock N Y = J := by
  have hzero : (0 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) ∈ lieSet (hull (pair φ ρ)) := fun t => by
    rw [smul_zero, NormedSpace.exp_zero]
    exact one_mem
  have hex : ∀ p : Fin n × Fin n, ∃ Y ∈ lieSet (hull (pair φ ρ)),
      lastBlock N Y = (planeGenerator p.1 p.2).map (algebraMap ℝ ℂ) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      refine ⟨0, hzero, ?_⟩
      rw [planeGenerator, sub_self, Matrix.map_zero _ (map_zero _)]
      rfl
    · obtain ⟨X, hX⟩ := exists_isGenerator hφ hρ hSO hij
      refine ⟨blocks N n ℂ (X.map (algebraMap ℝ ℂ), (planeGenerator i j).map (algebraMap ℝ ℂ)),
        fun t => ?_, lastBlock_blocks _⟩
      obtain ⟨k, h1, h2⟩ := hX t
      have h3 := point_pair φ ρ k
      rw [h1, h2, map_exp_smul, map_exp_smul] at h3
      rw [smul_blocks, exp_blocks, ← h3]
      exact point_mem (pair φ ρ) k
  choose Y hY hYp using hex
  refine ⟨∑ p : Fin n × Fin n, (J p.2 p.1 / 2) • Y p, ?_, ?_⟩
  · exact Finset.sum_induction _ (· ∈ lieSet (hull (pair φ ρ)))
      (fun _ _ => add_mem_lieSet) hzero fun p _ => smul_mem_lieSet _ (hY p)
  · conv_rhs => rw [← sum_planeGenerator_eq hJ]
    simp only [← hYp]
    ext i j
    simp [lastBlock, Matrix.sum_apply]

/-- **Compact Lie groups over `O(n)` with a reversal of time are symmetry types**: a continuous
homomorphism to `O(n)` from a compact group with a faithful orthogonal representation is the
homomorphism of a symmetry type if its image contains the rotations and the group has a reversal of
time. -/
theorem IsTimeReversal.exists_symmetryType {P : orthogonalGroup (Fin N) ℝ}
    (hP : IsTimeReversal φ ρ P) (hφ : Continuous φ) (hφi : Function.Injective φ)
    (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ k, (ρ k : Matrix (Fin n) (Fin n) ℝ) = A) :
    ∃ S : SymmetryType n K, S.ρ = ρ :=
  ⟨{ isTopologicalGroup := inferInstance
     compactSpace := inferInstance
     exists_faithful := exists_injective_continuous_of_injective φ hφ hφi
     ρ := ρ
     continuous_ρ := hρ
     specialOrthogonal_le := hSO
     exists_lorentzianRealForm := ⟨hP.lorentzianRealForm hφ hφi hρ fun _ =>
       exists_lastBlock_eq hφ hρ fun A hA => by
         obtain ⟨k, hk⟩ := hSO A (mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
         exact ⟨k, Subtype.ext hk⟩⟩ }, rfl⟩

/-! ### Reversals of time from involutions -/

variable (N) in
/-- The matrix that exchanges the two halves of the coordinates. -/
def swapMatrix : orthogonalGroup (Fin (N + N)) ℝ :=
  ⟨(fromBlocks 0 1 1 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, fromBlocks_transpose, submatrix_mul_equiv,
      fromBlocks_multiply]
    simp⟩

/-- The square of the exchange of the two halves is the identity. -/
theorem swapMatrix_mul_self : swapMatrix N * swapMatrix N = 1 := by
  refine Subtype.ext ?_
  change (fromBlocks 0 1 1 0).submatrix _ _ * (fromBlocks 0 1 1 0).submatrix _ _ = 1
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] in
/-- An involution `c` of the group over the conjugation by the Lorentz form, trivial over the
identity, is a reversal of time in the representation `φ ⊕ φ ∘ c`. -/
theorem isTimeReversal_swapMatrix {c : K →* K} (hc : ∀ k, c (c k) = k)
    (hρc : ∀ k, (ρ (c k) : Matrix (Fin n) (Fin n) ℝ) = lorentzForm n * ρ k * lorentzForm n)
    (hker : ∀ k, ρ k = 1 → c k = k) :
    IsTimeReversal (pair φ (φ.comp c)) ρ (swapMatrix N) := by
  have h : ∀ k, pair φ (φ.comp c) (c k) * swapMatrix N =
      swapMatrix N * pair φ (φ.comp c) k := fun k => by
    refine Subtype.ext ?_
    change (fromBlocks (φ (c k)).1 0 0 (φ (c (c k))).1).submatrix _ _ *
      (fromBlocks 0 1 1 0).submatrix _ _ = (fromBlocks 0 1 1 0).submatrix _ _ *
        (fromBlocks (φ k).1 0 0 (φ (c k)).1).submatrix _ _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply, hc]
    simp
  exact ⟨fun k => ⟨c k, eq_mul_inv_of_mul_eq (h k), hρc k⟩,
    fun k => swapMatrix_mul_self (N := N) ▸ Commute.one_left _,
    fun k hk => by
      have h1 := h k
      rw [hker k hk] at h1
      exact h1.symm⟩

/-- A compact Lie group over `O(n)` that reaches the rotations is a symmetry type if it has a
continuous involution over the conjugation by the Lorentz form that is trivial over the
identity. -/
theorem exists_symmetryType_of_involution {L : ℕ} {f : K →* GL (Fin L) ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ k, (ρ k : Matrix (Fin n) (Fin n) ℝ) = A)
    {c : K →* K} (hcc : Continuous c) (hc : ∀ k, c (c k) = k)
    (hρc : ∀ k, (ρ (c k) : Matrix (Fin n) (Fin n) ℝ) = lorentzForm n * ρ k * lorentzForm n)
    (hker : ∀ k, ρ k = 1 → c k = k) : ∃ S : SymmetryType n K, S.ρ = ρ := by
  obtain ⟨N, φ, hφ, hφi⟩ := FurtherNotions.exists_orthogonal_faithful hf hfi
  exact (isTimeReversal_swapMatrix (φ := φ) hc hρc hker).exists_symmetryType
    (continuous_pair hφ (hφ.comp hcc)) (pair_injective fun _ _ h _ => hφi h) hρ hSO

end Checks.LorentzianForm
