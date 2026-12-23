/-
The constant orthogonal ring spectrum of a commutative topological algebra over the real numbers.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Constant orthogonal ring spectra

A commutative topological algebra `A` over the real numbers is an orthogonal ring spectrum all of
whose levels are `A`, with the trivial action of the orthogonal groups. The structure map multiplies
an element of `A` by the function `exp (-|v|²)` of the vector `v`, which vanishes at infinity, is
invariant under the orthogonal group, and is multiplicative on direct sums. The product is the one
of `A`.

## Main definitions

* `ComplementaryLemmas.gaussian m`: the function `exp (-|v|²)` on the sphere of dimension `m`.
* `ComplementaryLemmas.constantRing A`: the ring spectrum.
-/

open OnePoint Filter Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

/-- The function `exp (-|v|²)` on the one-point compactification of `ℝᵐ`. -/
def gaussian (m : ℕ) (v : OnePoint (Fin m → ℝ)) : ℝ :=
  v.elim 0 fun w => Real.exp (-(w ⬝ᵥ w))

theorem gaussian_coe {m : ℕ} (w : Fin m → ℝ) :
    gaussian m (w : OnePoint (Fin m → ℝ)) = Real.exp (-(w ⬝ᵥ w)) :=
  rfl

theorem tendsto_dotProduct_self (m : ℕ) :
    Tendsto (fun w : Fin m → ℝ => w ⬝ᵥ w) (cocompact (Fin m → ℝ)) atTop := by
  refine tendsto_atTop_mono (fun w => ?_)
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  have h : ‖w‖ ≤ √(w ⬝ᵥ w) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.abs_le_sqrt ((sq (w i)).trans_le (Finset.single_le_sum (f := fun i => w i * w i)
      (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)))
  exact (Real.le_sqrt (norm_nonneg w) (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))).1 h

theorem continuous_gaussian (m : ℕ) : Continuous (gaussian m) := by
  refine (continuous_iff _).2 ⟨?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_dotProduct_self m)
  · have : Continuous fun w : Fin m → ℝ => w ⬝ᵥ w := by
      unfold dotProduct
      fun_prop
    exact Real.continuous_exp.comp this.neg

theorem gaussian_map {m : ℕ} (B : Matrix.orthogonalGroup (Fin m) ℝ) (v : OnePoint (Fin m → ℝ)) :
    gaussian m (OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec v) = gaussian m v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe w =>
    have hB : (B : Matrix (Fin m) (Fin m) ℝ)ᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 B.2
    change Real.exp (-(_ ⬝ᵥ _)) = Real.exp (-(_ ⬝ᵥ _))
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hB,
      Matrix.one_mulVec]

theorem gaussian_append {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) :
    gaussian (m + p) (Fin.append a b : Fin (m + p) → ℝ) =
      gaussian m (a : OnePoint (Fin m → ℝ)) * gaussian p (b : OnePoint (Fin p → ℝ)) := by
  rw [gaussian_coe, gaussian_coe, gaussian_coe, ← Real.exp_add]
  congr 1
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

variable (A : Type) [CommRing A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul ℝ A]

/-- The constant orthogonal ring spectrum of a commutative topological algebra over `ℝ`. -/
def constantRing : OrthogonalRingSpectrum.{0} where
  X _ := A
  base _ := 0
  act _ _ a := a
  σ _ m _ _ a v := gaussian m v • a
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ m _ _ := ((continuous_gaussian m).comp continuous_snd).smul continuous_fst
  σ_base _ _ _ _ _ := smul_zero _
  σ_infty _ _ _ _ a := zero_smul ℝ a
  σ_zero _ _ := by
    rw [gaussian_coe, dotProduct_zero, neg_zero, Real.exp_zero, one_smul]
  σ_assoc _ _ _ _ _ _ _ _ _ _ := by
    rw [gaussian_append, smul_smul, mul_comm]
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := by
    rw [gaussian_map]
  μ _ _ _ _ a b := a * b
  ι := 1
  continuous_μ _ _ _ _ := continuous_mul
  μ_base _ _ _ _ x y := ⟨zero_mul y, mul_zero x⟩
  μ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl
  μ_assoc _ _ _ _ _ _ _ x y z := mul_assoc x y z
  μ_unit _ x := ⟨one_mul x, mul_one x⟩
  σ_eq_μ _ _ _ _ _ _ := by
    rw [mul_smul_comm, mul_one]
  central _ _ _ _ _ := mul_comm _ _

end ComplementaryLemmas
