import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Pairs of vectors of `ℝ^N`

The planes of round discs are spanned by orthonormal pairs.  An independent pair is straightened
to an orthonormal one, smoothly and compatibly with isometries, and a vector of a plane is
recovered smoothly from its products with a basis of it.

## Main definitions

* `CobordismProgram.RoundDiscs.turn T v`: the pair of combinations of `v` with coefficients `T`.
* `CobordismProgram.RoundDiscs.IsOrthPair u`: `u` is orthonormal for the dot product.
* `CobordismProgram.RoundDiscs.straighten a`: the orthonormal pair of an independent pair.
* `CobordismProgram.RoundDiscs.dualVector b t`: the vector of the span of `b` with products `t`.

## Main results

* `CobordismProgram.RoundDiscs.straighten_turn`: straightening in a plane.
* `CobordismProgram.RoundDiscs.contDiffAt_straighten`: straightening is smooth.
-/

open scoped Matrix ContDiff

noncomputable section

namespace CobordismProgram.RoundDiscs

section Turn

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The two combinations of a pair with the rows of `T` as coefficients. -/
def turn (T : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → M) (j : Fin 2) : M := T j 0 • v 0 + T j 1 • v 1

/-- A combination of turned vectors is the combination with turned back coefficients. -/
theorem combination_turn (T : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → M) (a : Fin 2 → ℝ) :
    a 0 • turn T v 0 + a 1 • turn T v 1 =
      (a 0 • T 0 + a 1 • T 1) 0 • v 0 + (a 0 • T 0 + a 1 • T 1) 1 • v 1 := by
  simp [turn, smul_add, smul_smul, add_smul]
  abel

end Turn

variable {N : ℕ}

/-- An orthonormal pair for the dot product. -/
def IsOrthPair (u : Fin 2 → Fin N → ℝ) : Prop := ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0

namespace IsOrthPair

variable {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u)
include hu

/-- The products of combinations of an orthonormal pair. -/
theorem dot_combination (m m' : Fin 2 → ℝ) :
    (m 0 • u 0 + m 1 • u 1) ⬝ᵥ (m' 0 • u 0 + m' 1 • u 1) = m ⬝ᵥ m' := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, hu 0 0, hu 0 1, hu 1 0, hu 1 1]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- The coefficients of a combination are its products with the pair. -/
theorem combination_dot (m : Fin 2 → ℝ) (i : Fin 2) : (m 0 • u 0 + m 1 • u 1) ⬝ᵥ u i = m i := by
  fin_cases i <;> simp [add_dotProduct, hu _ _]

/-- The coefficients of a combination are unique. -/
theorem combination_injective {m m' : Fin 2 → ℝ}
    (h : m 0 • u 0 + m 1 • u 1 = m' 0 • u 0 + m' 1 • u 1) : m = m' :=
  funext fun i => (hu.combination_dot m i).symm.trans (h ▸ hu.combination_dot m' i)

/-- An orthonormal pair turned by one is orthonormal. -/
theorem turn {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) : IsOrthPair (turn T u) := fun i j =>
  (hu.dot_combination (T i) (T j)).trans (hT i j)

/-- The entries of an orthonormal pair are at most one. -/
theorem abs_le_one (i : Fin 2) (r : Fin N) : |u i r| ≤ 1 := by
  refine (sq_le_one_iff_abs_le_one _).1 (le_of_eq_of_le (pow_two _) ?_)
  refine (Finset.single_le_sum (f := fun r => u i r * u i r) (fun r _ => mul_self_nonneg _)
    (Finset.mem_univ r)).trans_eq ?_
  exact (hu i i).trans (if_pos rfl)

end IsOrthPair

/-- The columns of an orthonormal pair of the plane are orthonormal. -/
theorem IsOrthPair.transpose {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T) :
    IsOrthPair fun i j => T j i := by
  have h : Matrix.of T * (Matrix.of T).transpose = 1 := by
    ext i j
    exact (hT i j).trans (Matrix.one_apply).symm
  intro i j
  have h' : ((Matrix.of T).transpose * Matrix.of T) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by rw [mul_eq_one_comm.1 h]
  exact h'.trans Matrix.one_apply

/-- Turning with the rows and then with the columns of an orthonormal pair gives back. -/
theorem IsOrthPair.combination_transpose {T : Fin 2 → Fin 2 → ℝ} (hT : IsOrthPair T)
    (a : Fin 2 → ℝ) :
    (a ⬝ᵥ T 0) • T 0 + (a ⬝ᵥ T 1) • T 1 = a := by
  funext k
  have h0 := hT.transpose k 0
  have h1 := hT.transpose k 1
  simp [dotProduct, Fin.sum_univ_two] at h0 h1 ⊢
  revert h0 h1
  revert k
  refine Fin.forall_fin_two.2 ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩ <;> simp at h0 h1
  · linear_combination a 0 * h0 + a 1 * h1
  · linear_combination a 0 * h0 + a 1 * h1

/-- A vector divided by its length. -/
def unitVec (a : Fin N → ℝ) : Fin N → ℝ := (Real.sqrt (a ⬝ᵥ a))⁻¹ • a

/-- The orthonormal pair with the first line and the plane of an independent pair. -/
def straighten (a : Fin 2 → Fin N → ℝ) : Fin 2 → Fin N → ℝ :=
  ![unitVec (a 0), unitVec (a 1 - (a 1 ⬝ᵥ unitVec (a 0)) • unitVec (a 0))]

/-- The pair is independent. -/
def IsStraightenable (a : Fin 2 → Fin N → ℝ) : Prop := a 0 ≠ 0 ∧ ∀ γ : ℝ, a 1 ≠ γ • a 0

/-- A nonzero vector has positive square. -/
theorem dot_self_pos {a : Fin N → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fun h => ha (dotProduct_self_eq_zero.1 h.symm)

/-- A unit vector has square one. -/
theorem unitVec_dot_self {a : Fin N → ℝ} (ha : a ≠ 0) : unitVec a ⬝ᵥ unitVec a = 1 := by
  have h := dot_self_pos ha
  simp only [unitVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- A unit vector is its own unit vector. -/
theorem unitVec_eq {a : Fin N → ℝ} (ha : a ⬝ᵥ a = 1) : unitVec a = a := by simp [unitVec, ha]

/-- The second vector off the first line is not zero. -/
theorem IsStraightenable.residual_ne {a : Fin 2 → Fin N → ℝ} (ha : IsStraightenable a) :
    a 1 - (a 1 ⬝ᵥ unitVec (a 0)) • unitVec (a 0) ≠ 0 := fun h =>
  ha.2 ((a 1 ⬝ᵥ unitVec (a 0)) * (Real.sqrt (a 0 ⬝ᵥ a 0))⁻¹)
    ((sub_eq_zero.1 h).trans (smul_smul _ _ _))

/-- **A straightened pair is orthonormal.** -/
theorem isOrthPair_straighten {a : Fin 2 → Fin N → ℝ} (ha : IsStraightenable a) :
    IsOrthPair (straighten a) := by
  have h0 := unitVec_dot_self ha.1
  set e := unitVec (a 0) with he
  have h1 := unitVec_dot_self ha.residual_ne
  have h01 : e ⬝ᵥ unitVec (a 1 - (a 1 ⬝ᵥ e) • e) = 0 := by
    have hr : e ⬝ᵥ (a 1 - (a 1 ⬝ᵥ e) • e) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, h0, dotProduct_comm e (a 1)]
      simp
    show e ⬝ᵥ ((Real.sqrt _)⁻¹ • (a 1 - (a 1 ⬝ᵥ e) • e)) = 0
    rw [dotProduct_smul, hr, smul_zero]
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simpa [straighten, ← he] using h0
  · simpa [straighten, ← he] using h01
  · simpa [straighten, ← he] using (dotProduct_comm _ _).trans h01
  · simpa [straighten, ← he] using h1

/-- An orthonormal pair is independent. -/
theorem IsOrthPair.isStraightenable {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) :
    IsStraightenable u := by
  refine ⟨fun h => ?_, fun γ h => ?_⟩
  · simpa [h] using hu 0 0
  · have h10 := hu 1 0
    have h11 := hu 1 1
    simp [h, hu 0 0] at h10 h11
    simp [h10] at h11

/-- An orthonormal pair stays as it is. -/
theorem IsOrthPair.straighten_eq {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) :
    straighten u = u := by
  have h0 : unitVec (u 0) = u 0 := unitVec_eq ((hu 0 0).trans (if_pos rfl))
  refine funext (Fin.forall_fin_two.2 ⟨h0, ?_⟩)
  simp [straighten, h0, hu 1 0, unitVec_eq ((hu 1 1).trans (if_pos rfl))]

/-- Straightening commutes with a linear map that keeps products. -/
theorem straighten_comp {M : ℕ} (L : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hL : ∀ x y, L x ⬝ᵥ L y = x ⬝ᵥ y) (a : Fin 2 → Fin M → ℝ) :
    straighten (fun j => L (a j)) = fun j => L (straighten a j) := by
  have hu : ∀ x, unitVec (L x) = L (unitVec x) := fun x => by
    simp [unitVec, hL]
  refine funext (Fin.forall_fin_two.2 ⟨hu _, ?_⟩)
  show unitVec (L (a 1) - (L (a 1) ⬝ᵥ unitVec (L (a 0))) • unitVec (L (a 0))) =
    L (unitVec (a 1 - (a 1 ⬝ᵥ unitVec (a 0)) • unitVec (a 0)))
  rw [hu (a 0), hL, ← map_smul, ← map_sub, hu]

/-- **Straightening in a plane** is straightening the coefficients. -/
theorem straighten_turn {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) (T : Fin 2 → Fin 2 → ℝ) :
    straighten (turn T u) = turn (straighten T) u :=
  straighten_comp
    { toFun := fun x : Fin 2 → ℝ => x 0 • u 0 + x 1 • u 1
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun t x => by simp [smul_smul] }
    hu.dot_combination T

/-- Coefficients near the identity are independent. -/
theorem isStraightenable_of_near {T : Fin 2 → Fin 2 → ℝ}
    (h : ∀ i j, |T i j - if i = j then 1 else 0| ≤ 1 / 4) : IsStraightenable T := by
  have h00 := abs_le.1 (h 0 0)
  have h01 := abs_le.1 (h 0 1)
  have h10 := abs_le.1 (h 1 0)
  have h11 := abs_le.1 (h 1 1)
  simp at h00 h01 h10 h11
  refine ⟨fun e => ?_, fun γ e => ?_⟩
  · have := congrFun e 0
    simp at this
    linarith
  · have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    nlinarith

/-- Independence passes to a turn of an orthonormal pair. -/
theorem IsStraightenable.turn {T : Fin 2 → Fin 2 → ℝ} (hT : IsStraightenable T)
    {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) : IsStraightenable (turn T u) := by
  refine ⟨fun h => hT.1 (hu.combination_injective (h.trans (by simp))), fun γ h => hT.2 γ
    (hu.combination_injective (h.trans ?_))⟩
  simp [RoundDiscs.turn, smul_add, smul_smul]

/-- The unit vector is smooth off zero. -/
theorem contDiffAt_unitVec {a : Fin N → ℝ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ unitVec a := by
  have hd : ContDiff ℝ ∞ fun x : Fin N → ℝ => x ⬝ᵥ x := by
    unfold dotProduct
    fun_prop
  exact ((hd.contDiffAt.sqrt (dot_self_pos ha).ne').inv
    (Real.sqrt_pos.2 (dot_self_pos ha)).ne').smul contDiffAt_id

/-- **Straightening is smooth** on independent pairs. -/
theorem contDiffAt_straighten {a : Fin 2 → Fin N → ℝ} (ha : IsStraightenable a) :
    ContDiffAt ℝ ∞ straighten a := by
  have h0 : ContDiffAt ℝ ∞ (fun x : Fin 2 → Fin N → ℝ => unitVec (x 0)) a :=
    (contDiffAt_unitVec ha.1).comp (g := unitVec) a (contDiff_apply ℝ _ (0 : Fin 2)).contDiffAt
  have hd : ContDiff ℝ ∞ fun x : (Fin N → ℝ) × (Fin N → ℝ) => x.1 ⬝ᵥ x.2 := by
    unfold dotProduct
    fun_prop
  have h1' : ContDiffAt ℝ ∞ (fun x : Fin 2 → Fin N → ℝ => x 1) a :=
    (contDiff_apply ℝ _ (1 : Fin 2)).contDiffAt
  refine contDiffAt_pi.2 (Fin.forall_fin_two.2 ⟨h0, ?_⟩)
  exact (contDiffAt_unitVec ha.residual_ne).comp (g := unitVec) a
    (h1'.sub ((hd.contDiffAt.comp (g := fun x : (Fin N → ℝ) × (Fin N → ℝ) => x.1 ⬝ᵥ x.2) a
      (h1'.prodMk h0)).smul h0))

/-- The Gram determinant of a pair. -/
def gramDet (b : Fin 2 → Fin N → ℝ) : ℝ := (b 0 ⬝ᵥ b 0) * (b 1 ⬝ᵥ b 1) - (b 0 ⬝ᵥ b 1) ^ 2

/-- The vector in the span of `b` with products `t` with it. -/
def dualVector (b : Fin 2 → Fin N → ℝ) (t : Fin 2 → ℝ) : Fin N → ℝ :=
  (((b 1 ⬝ᵥ b 1) * t 0 - (b 0 ⬝ᵥ b 1) * t 1) / gramDet b) • b 0 +
    (((b 0 ⬝ᵥ b 0) * t 1 - (b 0 ⬝ᵥ b 1) * t 0) / gramDet b) • b 1

/-- A vector of the span is read off its products. -/
theorem dualVector_eq {b : Fin 2 → Fin N → ℝ} (hb : gramDet b ≠ 0) {z : Fin N → ℝ}
    {γ : Fin 2 → ℝ} (hz : z = γ 0 • b 0 + γ 1 • b 1) {t : Fin 2 → ℝ}
    (ht : ∀ i, t i = z ⬝ᵥ b i) : dualVector b t = z := by
  have h0 := ht 0
  have h1 := ht 1
  simp only [hz, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (b 1) (b 0)]
    at h0 h1
  rw [dualVector, h0, h1, hz]
  unfold gramDet at hb ⊢
  congr 1 <;> congr 1 <;> rw [div_eq_iff hb] <;> ring

/-- The vector with given products is smooth in the basis and the products. -/
theorem contDiffAt_dualVector {b : Fin 2 → Fin N → ℝ} (hb : gramDet b ≠ 0) (t : Fin 2 → ℝ) :
    ContDiffAt ℝ ∞ (fun x : (Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ) => dualVector x.1 x.2) (b, t) := by
  have hd : ∀ i j, ContDiff ℝ ∞ fun x : (Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ) => x.1 i ⬝ᵥ x.1 j :=
    fun i j => by unfold dotProduct; fun_prop
  have hg : ContDiff ℝ ∞ fun x : (Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ) => gramDet x.1 :=
    ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).pow 2)
  have ht : ∀ i, ContDiff ℝ ∞ fun x : (Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ) => x.2 i := fun i => by
    fun_prop
  have hv : ∀ i, ContDiff ℝ ∞ fun x : (Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ) => x.1 i := fun i => by
    fun_prop
  exact ((((hd 1 1).mul (ht 0)).sub ((hd 0 1).mul (ht 1))).contDiffAt.div hg.contDiffAt hb).smul
    (hv 0).contDiffAt |>.add
    (((((hd 0 0).mul (ht 1)).sub ((hd 0 1).mul (ht 0))).contDiffAt.div hg.contDiffAt hb).smul
      (hv 1).contDiffAt)

/-- A pair with two new coordinates `ρ`, one for each vector. -/
def raise (a : Fin 2 → Fin N → ℝ) (ρ : ℝ) (i : Fin 2) : Fin (N + 2) → ℝ :=
  Fin.append (a i) fun k => if k = i then ρ else 0

/-- The products of a raised pair. -/
theorem raise_dot (a : Fin 2 → Fin N → ℝ) (ρ : ℝ) (i j : Fin 2) :
    raise a ρ i ⬝ᵥ raise a ρ j = a i ⬝ᵥ a j + if i = j then ρ * ρ else 0 := by
  simp [dotProduct, raise, Fin.sum_univ_add]
  split_ifs <;> simp_all

/-- A pair raised by a nonzero number is independent. -/
theorem isStraightenable_raise (a : Fin 2 → Fin N → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsStraightenable (raise a ρ) := by
  refine ⟨fun h => hρ ?_, fun γ h => hρ ?_⟩
  · simpa [raise] using congrFun h (Fin.natAdd N 0)
  · simpa [raise] using congrFun h (Fin.natAdd N 1)

/-- An orthonormal pair raised by zero is orthonormal. -/
theorem IsOrthPair.raise {u : Fin 2 → Fin N → ℝ} (hu : IsOrthPair u) :
    IsOrthPair (raise u 0) := fun i j => by simp [raise_dot, hu i j]

/-- The raising is smooth. -/
theorem contDiff_raise :
    ContDiff ℝ ∞ fun x : (Fin 2 → Fin N → ℝ) × ℝ => raise x.1 x.2 := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k
  · simp only [RoundDiscs.raise, Fin.append_left]
    fun_prop
  · simp only [RoundDiscs.raise, Fin.append_right]
    split_ifs <;> fun_prop

end CobordismProgram.RoundDiscs

end
