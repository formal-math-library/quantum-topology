/-
Tests for the real subspace of the Hilbert space of the circle of a unitary surface theory.
-/
import Canon.Bordism.CircleRealSubspace
import Canon.Lemmas.Bordism.ColouringCoeff
import Canon.Lemmas.Bordism.EulerSurfaceTheory

/-!
# Tests for `realSubspace`

In the rank-one theory the real subspace is the real line inside `ℂ`; in the colouring theory
with `n` colours it is `ℝⁿ`.  In every theory each vector is uniquely `x + i y` with `x` and `y`
real, and the inner product of two real vectors is symmetric.
-/

noncomputable section

namespace BordismB

namespace UnitarySurfaceTheory

open scoped ComplexConjugate

/-- **Value.** In the rank-one theory the real subspace consists of the real numbers. -/
theorem mem_realSubspace_euler (κ : ℝ) (x : ℂ) : x ∈ (euler κ).realSubspace ↔ x.im = 0 :=
  Complex.conj_eq_iff_im

/-- **Non-example.** In the rank-one theory `i` is not real, and `1` is. -/
theorem one_mem_and_I_not_mem_realSubspace_euler (κ : ℝ) :
    (1 : ℂ) ∈ (euler κ).realSubspace ∧ Complex.I ∉ (euler κ).realSubspace :=
  ⟨(mem_realSubspace_euler κ 1).2 Complex.one_im, fun h => by
    simpa using (mem_realSubspace_euler κ Complex.I).1 h⟩

/-- **Value.** In the colouring theory with `n` colours the real subspace is `ℝⁿ`. -/
theorem mem_realSubspace_colouring (n : ℕ) (c : Fin n → ℂ) :
    (∑ k, c k • colouringBasis n k) ∈ (colouring n).realSubspace ↔ ∀ k, (c k).im = 0 := by
  have h : (colouring n).circleSpace.1.2.2 (∑ k, c k • colouringBasis n k) =
      ∑ k, conj (c k) • colouringBasis n k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smulₛₗ _ _ _).trans
      (congrArg (conj (c k) • ·) (colouring_circleStar_basis n k))
  show (colouring n).circleSpace.1.2.2 _ = _ ↔ _
  rw [h]
  refine ⟨fun e k => ?_, fun hk => Finset.sum_congr rfl fun k _ => ?_⟩
  · have h₁ := (colouringBasis n).toBasis.repr_sum_self fun k => conj (c k)
    have h₂ := (colouringBasis n).toBasis.repr_sum_self c
    simp only [OrthonormalBasis.coe_toBasis] at h₁ h₂
    rw [e, h₂] at h₁
    exact Complex.conj_eq_iff_im.1 (congrFun h₁ k).symm
  · rw [Complex.conj_eq_iff_im.2 (hk k)]

variable (T : UnitarySurfaceTheory)

/-- **Property.** `H = H_R ⊕ i H_R`: every vector is `a + i b` with `a` and `b` real in exactly
one way. -/
theorem existsUnique_real_add_I_smul_real (z : T.H circle) :
    ∃! p : T.realSubspace × T.realSubspace,
      z = (p.1 : T.H circle) + Complex.I • (p.2 : T.H circle) := by
  let s := T.circleSpace.1.2.2
  have hs : ∀ w, s (s w) = w := T.circleSpace.2.2.2.2.2.2.1
  have ha : (2⁻¹ : ℂ) • (z + s z) ∈ T.realSubspace := by
    show s _ = _
    rw [map_smulₛₗ, map_add, hs, map_inv₀, map_ofNat, add_comm]
  have hb : (2⁻¹ * (-Complex.I) : ℂ) • (z - s z) ∈ T.realSubspace := by
    show s _ = _
    rw [map_smulₛₗ, map_sub, hs, map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I, neg_neg,
      mul_neg, neg_smul, ← smul_neg, neg_sub]
  refine ⟨(⟨_, ha⟩, ⟨_, hb⟩), ?_, ?_⟩
  · show z = (2⁻¹ : ℂ) • (z + s z) + Complex.I • ((2⁻¹ * (-Complex.I) : ℂ) • (z - s z))
    rw [smul_smul, show Complex.I * (2⁻¹ * (-Complex.I)) = (2⁻¹ : ℂ) by
      rw [mul_left_comm, mul_neg, Complex.I_mul_I, neg_neg, mul_one],
      ← smul_add, add_add_sub_cancel, ← two_smul ℂ z, smul_smul,
      inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]
  · rintro ⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩ e
    have hz : s z = a - Complex.I • b := by
      rw [e, map_add, map_smulₛₗ, Complex.conj_I, show s a = a from ha',
        show s b = b from hb', neg_smul, ← sub_eq_add_neg]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show a = (2⁻¹ : ℂ) • (z + s z)
      rw [hz, e, add_add_sub_cancel, ← two_smul ℂ a, smul_smul,
        inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]
    · show b = (2⁻¹ * (-Complex.I) : ℂ) • (z - s z)
      rw [hz, e, add_sub_sub_cancel, ← two_smul ℂ (Complex.I • b), smul_smul, smul_smul,
        show (2⁻¹ * (-Complex.I) * 2 * Complex.I : ℂ) = 1 by
          linear_combination (-1 : ℂ) * Complex.I_mul_I, one_smul]

/-- **Property.** The inner product of two real vectors is symmetric, so `H_R` is a real inner
product space. -/
theorem inner_comm_of_mem_realSubspace {x y : T.H circle} (hx : x ∈ T.realSubspace)
    (hy : y ∈ T.realSubspace) : inner ℂ x y = inner ℂ y x := by
  obtain ⟨-, -, -, -, hsymm, -, hform⟩ := T.circleSpace.2
  have h₁ := hform y x
  have h₂ := hform x y
  rw [show T.circleSpace.1.2.2 x = x from hx] at h₁
  rw [show T.circleSpace.1.2.2 y = y from hy] at h₂
  rw [← h₁, ← h₂, hsymm]

end UnitarySurfaceTheory

end BordismB

end
