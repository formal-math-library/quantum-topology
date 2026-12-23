import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.LinearAlgebra.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The forward cone and the orthochronous Lorentz group

Facts about Minkowski space `ℝ^{1,n-1}` that the free scalar field rests on: the Minkowski pairing
in coordinates, its positivity on the forward cone, the orthochronous Lorentz transformation that
brings a vector of the forward cone to its rest frame, and the invariance of Lebesgue measure.
-/

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace ComplementaryLemmas.FreeField

variable {n : ℕ}

/-- The Minkowski pairing in coordinates: `⟨p, x⟩ = p₀x₀ - p₁x₁ - ⋯`. -/
theorem pairing_apply (p x : Fin n → ℝ) :
    Minkowski.pairing n p x = ∑ i : Fin n, (if (i : ℕ) = 0 then 1 else -1) * (p i * x i) := by
  simp only [Minkowski.pairing, Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The pairing of a vector with itself is the Minkowski form. -/
theorem pairing_self (v : Fin n → ℝ) :
    Minkowski.pairing n v v = Lorentz.minkowskiForm n v := by
  rw [pairing_apply, Lorentz.minkowskiForm, QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The Minkowski pairing is symmetric. -/
theorem pairing_comm (p x : Fin n → ℝ) : Minkowski.pairing n p x = Minkowski.pairing n x p := by
  simp only [pairing_apply, mul_comm (p _)]

/-- The Minkowski pairing separates the time coordinate from the others. -/
theorem pairing_succ (p x : Fin (n + 1) → ℝ) :
    Minkowski.pairing (n + 1) p x = p 0 * x 0 - ∑ i : Fin n, p i.succ * x i.succ := by
  rw [pairing_apply, Fin.sum_univ_succ]
  simp [sub_eq_add_neg]

/-- Lorentz transformations preserve the Minkowski pairing. -/
theorem pairing_map {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hL : L ∈ Lorentz.orthogonalGroup n)
    (p x : Fin n → ℝ) : Minkowski.pairing n (L p) (L x) = Minkowski.pairing n p x := by
  have h (v : Fin n → ℝ) : Minkowski.pairing n (L v) (L v) = Minkowski.pairing n v v := by
    rw [pairing_self, pairing_self]
    exact hL v
  have h₁ := h (p + x)
  simp only [map_add, LinearMap.add_apply, h p, h x, pairing_comm (L x), pairing_comm x] at h₁
  linarith

/-- A vector lies in the forward cone if its time coordinate exceeds the length of the others. -/
theorem mem_futureCone_succ (v : Fin (n + 1) → ℝ) :
    v ∈ Lorentz.futureCone (n + 1) ↔ √(∑ i : Fin n, v i.succ ^ 2) < v 0 := by
  have h : Lorentz.minkowskiForm (n + 1) v = v 0 ^ 2 - ∑ i : Fin n, v i.succ ^ 2 := by
    rw [← pairing_self, pairing_succ]
    simp only [sq]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have h₀ : 0 < v 0 := hv.2 0 rfl
    rw [Real.sqrt_lt' h₀]
    have := hv.1
    rw [h] at this
    linarith
  · have h₀ : 0 < v 0 := (Real.sqrt_nonneg _).trans_lt hv
    refine ⟨?_, fun i hi => ?_⟩
    · rw [h]
      rw [Real.sqrt_lt' h₀] at hv
      linarith
    · obtain rfl : i = 0 := Fin.ext hi
      exact h₀

/-- Cauchy-Schwarz for the space coordinates. -/
theorem sum_mul_le_sqrt (v w : Fin n → ℝ) :
    ∑ i, v i * w i ≤ √(∑ i, v i ^ 2) * √(∑ i, w i ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A vector `η` of the forward cone pairs with every `p` of the closed forward cone to at least
`(η₀ - |η⃗|) p₀`. -/
theorem mul_le_pairing {p : Fin (n + 1) → ℝ} (hp : √(∑ i : Fin n, p i.succ ^ 2) ≤ p 0)
    (η : Fin (n + 1) → ℝ) :
    (η 0 - √(∑ i : Fin n, η i.succ ^ 2)) * p 0 ≤ Minkowski.pairing (n + 1) p η := by
  rw [pairing_succ]
  have h₁ := sum_mul_le_sqrt (fun i : Fin n => p i.succ) fun i => η i.succ
  have h₂ := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (∑ i : Fin n, η i.succ ^ 2))
  linarith

/-- Two vectors of the forward cone have positive pairing. -/
theorem pairing_pos {p η : Fin n → ℝ} (hp : p ∈ Lorentz.futureCone n)
    (hη : η ∈ Lorentz.futureCone n) : 0 < Minkowski.pairing n p η := by
  cases n with
  | zero => exact absurd hp.1 (by simp [← pairing_self, pairing_apply])
  | succ n =>
    rw [mem_futureCone_succ] at hp hη
    exact (mul_pos (sub_pos.2 hη) ((Real.sqrt_nonneg _).trans_lt hp)).trans_le
      (mul_le_pairing hp.le η)

/-- The unit vector in the time direction. -/
def timeVector (n : ℕ) : Fin (n + 1) → ℝ := Pi.single 0 1

/-- Pairing with the unit vector in the time direction reads off the time coordinate. -/
theorem pairing_timeVector (p : Fin (n + 1) → ℝ) :
    Minkowski.pairing (n + 1) p (timeVector n) = p 0 := by
  simp [pairing_succ, timeVector]

/-- The unit vector in the time direction lies in the forward cone. -/
theorem timeVector_mem : timeVector n ∈ Lorentz.futureCone (n + 1) := by
  simp [mem_futureCone_succ, timeVector]

/-- The time coordinate of a vector of the forward cone is at least the square root of its
Minkowski square, with equality for multiples of the time direction only. -/
theorem sqrt_form_le {η : Fin (n + 1) → ℝ} (hη : η ∈ Lorentz.futureCone (n + 1)) :
    √(Lorentz.minkowskiForm (n + 1) η) ≤ η 0 ∧
      (√(Lorentz.minkowskiForm (n + 1) η) = η 0 →
        η = √(Lorentz.minkowskiForm (n + 1) η) • timeVector n) := by
  have h₀ : 0 < η 0 := hη.2 0 rfl
  have h : Lorentz.minkowskiForm (n + 1) η = η 0 ^ 2 - ∑ i : Fin n, η i.succ ^ 2 := by
    rw [← pairing_self, pairing_succ]
    simp only [sq]
  have hs : 0 ≤ ∑ i : Fin n, η i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨Real.sqrt_le_iff.2 ⟨h₀.le, by linarith⟩, fun he => ?_⟩
  have h₁ : Lorentz.minkowskiForm (n + 1) η = η 0 ^ 2 := by
    rw [← he, Real.sq_sqrt hη.1.le]
  have h₂ : ∑ i : Fin n, η i.succ ^ 2 = 0 := by linarith
  rw [he]
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [timeVector]
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (η (Fin.succ i))).1 h₂ i
      (Finset.mem_univ i)
    simpa [timeVector] using this

/-- Every vector `η` of the forward cone is brought to its rest frame `√⟨η, η⟩ e₀` by an
orthochronous Lorentz transformation, the reflection that exchanges the two vectors. -/
theorem exists_orthochronous {η : Fin (n + 1) → ℝ} (hη : η ∈ Lorentz.futureCone (n + 1)) :
    ∃ L ∈ Lorentz.orthochronousGroup (n + 1),
      L η = √(Lorentz.minkowskiForm (n + 1) η) • timeVector n := by
  set s := √(Lorentz.minkowskiForm (n + 1) η) with hs
  have hs₀ : 0 < s := Real.sqrt_pos.2 hη.1
  have hss : s * s = Minkowski.pairing (n + 1) η η := by
    rw [pairing_self, hs, Real.mul_self_sqrt hη.1.le]
  obtain ⟨hle, heq⟩ := sqrt_form_le hη
  rcases hle.eq_or_lt with he | hlt
  · exact ⟨1, one_mem _, heq he⟩
  set w := η - s • timeVector n with hw
  have hT : Minkowski.pairing (n + 1) (timeVector n) (timeVector n) = 1 := by
    rw [pairing_timeVector]; simp [timeVector]
  have hηw : 2 * Minkowski.pairing (n + 1) w η = Minkowski.pairing (n + 1) w w := by
    simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hT,
      pairing_comm (timeVector n) η, ← hss]
    ring
  have hww : Minkowski.pairing (n + 1) w w < 0 := by
    have : Minkowski.pairing (n + 1) w w = 2 * s * (s - η 0) := by
      simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hT,
        pairing_comm (timeVector n) η, ← hss, pairing_timeVector]
      ring
    rw [this]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hlt)
  set f : Module.Dual ℝ (Fin (n + 1) → ℝ) :=
    (2 / Minkowski.pairing (n + 1) w w) • Minkowski.pairing (n + 1) w with hf
  have hfw : f w = 2 := by simp [hf, hww.ne]
  have hfη : f η = 1 := by
    simp only [hf, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, hηw, div_self hww.ne]
  have hL (v : Fin (n + 1) → ℝ) : Module.reflection hfw v = v - f v • w :=
    Module.reflection_apply v hfw
  have hLη : Module.reflection hfw η = s • timeVector n := by
    rw [hL, hfη, one_smul, hw, sub_sub_cancel]
  have hO : Module.reflection hfw ∈ Lorentz.orthogonalGroup (n + 1) := fun v => by
    rw [← pairing_self, ← pairing_self, hL]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_comm v w]
    have : f v * Minkowski.pairing (n + 1) w w = 2 * Minkowski.pairing (n + 1) w v := by
      simp only [hf, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hww.ne]
    linear_combination f v * this
  have hc {v : Fin (n + 1) → ℝ} (hv : v ∈ Lorentz.futureCone (n + 1)) :
      Module.reflection hfw v ∈ Lorentz.futureCone (n + 1) := by
    refine ⟨(hO v).symm ▸ hv.1, fun i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext hi
    have h₁ := pairing_map hO v η
    rw [hLη, map_smul, pairing_timeVector, smul_eq_mul] at h₁
    exact pos_of_mul_pos_right (h₁ ▸ pairing_pos hv hη) hs₀.le
  refine ⟨Module.reflection hfw, ⟨hO, ?_⟩, hLη⟩
  refine MulAction.mem_stabilizer_iff.2 ?_
  refine Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun v hv => hc hv) fun v hv => ?_
  exact ⟨_, hc hv, Module.involutive_reflection hfw v⟩

/-- A matrix that preserves the Minkowski pairing has determinant `±1`. -/
theorem abs_det_eq_one {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hL : L ∈ Lorentz.orthogonalGroup n) :
    |LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 := by
  set B := Minkowski.pairing n with hB
  have h : B.compl₁₂ (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] _) = B :=
    LinearMap.ext₂ fun p x => pairing_map hL p x
  have h₁ := congrArg (fun b => (LinearMap.toMatrix₂' ℝ b).det) h
  simp only [LinearMap.toMatrix₂'_compl₁₂, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix'] at h₁
  have h₂ : (LinearMap.toMatrix₂' ℝ B).det ≠ 0 := by
    rw [hB, Minkowski.pairing, LinearMap.toMatrix'_toLinearMap₂', Matrix.det_diagonal,
      Finset.prod_ne_zero_iff]
    intro i _
    split_ifs <;> norm_num
  have h₃ : LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ^ 2 = 1 :=
    mul_right_cancel₀ h₂ (by linear_combination h₁)
  rcases sq_eq_one_iff.1 h₃ with h₄ | h₄ <;> simp [h₄]

/-- Lorentz transformations preserve Lebesgue measure. -/
theorem measurePreserving {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
    (hL : L ∈ Lorentz.orthogonalGroup n) : MeasurePreserving L volume volume := by
  refine ⟨L.toContinuousLinearEquiv.continuous.measurable, ?_⟩
  have h := abs_det_eq_one hL
  have h₀ : LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 := fun h₁ => by simp [h₁] at h
  refine (Measure.map_linearMap_addHaar_eq_smul_addHaar volume h₀).trans ?_
  rw [abs_inv, h]
  simp

end ComplementaryLemmas.FreeField
