import Canon.GroupCohomology.AbelianCocycle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Identities for abelian 3-cocycles

For an abelian 3-cocycle `(ω, c)` on an abelian group `G`:

* the double braiding scalar `c(g,h) c(h,g)` is a symmetric bicharacter;
* the twist scalar `c(g,g)` is a quadratic function whose polarisation is the double braiding
  scalar, and it takes the same value on `g` and `g⁻¹`;
* for `ω = 1` the pair is an abelian 3-cocycle exactly when `c` is a bicharacter.
-/

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

namespace IsAbelianMulCocycle₃

variable {ω : G → G → G → A} {c : G → G → A}

/-- The double braiding scalar `c(g,h) c(h,g)` is multiplicative in the first variable. -/
theorem pairing_mul_left (h : IsAbelianMulCocycle₃ ω c) (a b d : G) :
    c (a * b) d * c d (a * b) = (c a d * c d a) * (c b d * c d b) := by
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul (h.2.2 a b d)
  have h₂ := congrArg Additive.ofMul (h.2.1 d a b)
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₁ + h₂

/-- The double braiding scalar `c(g,h) c(h,g)` is multiplicative in the second variable. -/
theorem pairing_mul_right (h : IsAbelianMulCocycle₃ ω c) (a b d : G) :
    c a (b * d) * c (b * d) a = (c a b * c b a) * (c a d * c d a) := by
  rw [mul_comm (c a (b * d)), h.pairing_mul_left, mul_comm (c b a), mul_comm (c d a)]

/-- The double braiding scalar with the identity in the first place is trivial. -/
theorem pairing_one_left (h : IsAbelianMulCocycle₃ ω c) (a : G) : c 1 a * c a 1 = 1 := by
  have h₁ := h.pairing_mul_left 1 1 a
  rw [mul_one] at h₁
  exact mul_eq_left.mp h₁.symm

/-- The double braiding scalar with the identity in the second place is trivial. -/
theorem pairing_one_right (h : IsAbelianMulCocycle₃ ω c) (a : G) : c a 1 * c 1 a = 1 := by
  rw [mul_comm, h.pairing_one_left]

/-- The twist scalar `q(g) = c(g,g)` is a quadratic function:
`q(gh) = c(g,h) c(h,g) q(g) q(h)`. -/
theorem quad_mul (h : IsAbelianMulCocycle₃ ω c) (a b : G) :
    c (a * b) (a * b) = c a b * c b a * c a a * c b b := by
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul (h.2.2 a b (a * b))
  have h₂ := congrArg Additive.ofMul (h.2.1 a a b)
  have h₃ := congrArg Additive.ofMul (h.2.1 b a b)
  have h₄ := h.1 a b a b
  rw [mul_comm b a] at h₄
  have h₄ := congrArg Additive.ofMul h₄
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄

/-- The twist scalar of the identity is trivial. -/
theorem quad_one (h : IsAbelianMulCocycle₃ ω c) : c 1 1 = 1 := by
  have h₁ := h.quad_mul 1 1
  rw [mul_one] at h₁
  have h₂ := h.pairing_one_left 1
  rw [h₂, one_mul] at h₁
  exact mul_eq_left.mp h₁.symm

/-- The twist scalar takes the same value on an element and on its inverse. -/
theorem quad_inv (h : IsAbelianMulCocycle₃ ω c) (a : G) : c a⁻¹ a⁻¹ = c a a := by
  have h₁ := h.quad_mul a a⁻¹
  have h₂ := h.pairing_mul_right a a a⁻¹
  rw [mul_inv_cancel, h.quad_one] at h₁
  rw [mul_inv_cancel, h.pairing_one_right] at h₂
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  have h₂ := congrArg Additive.ofMul h₂
  simp only [ofMul_mul, ofMul_one] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₂ - h₁

/-- The associator scalar `ω(1,g,1)` of an abelian 3-cocycle is trivial. -/
theorem assoc_one_mid_one (h : IsAbelianMulCocycle₃ ω c) (a : G) : ω 1 a 1 = 1 := by
  have h₁ := h.1 1 a 1 1
  simp only [one_mul, mul_one] at h₁
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  simp only [ofMul_mul, ofMul_one] at h₁ ⊢
  linear_combination (norm := abel) - h₁

/-- The braiding scalar against the identity is the product of the two unitor scalars:
`c(g,1) = ω(g,1,1) ω(1,1,g)`. -/
theorem braid_one_right (h : IsAbelianMulCocycle₃ ω c) (a : G) :
    c a 1 = ω a 1 1 * ω 1 1 a := by
  have h₁ := h.2.1 a 1 1
  rw [mul_one, h.assoc_one_mid_one] at h₁
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  simp only [ofMul_mul, ofMul_one] at h₁ ⊢
  linear_combination (norm := abel) - h₁

/-- The scalar identity behind `dim δ_g = 1`:
`c(g,g) c(g,g⁻¹) = ω(g,g⁻¹,g) ω(g,1,1) ω(1,1,g)`. -/
theorem quad_mul_braid_inv (h : IsAbelianMulCocycle₃ ω c) (a : G) :
    c a a * c a a⁻¹ = ω a a⁻¹ a * (ω a 1 1 * ω 1 1 a) := by
  have h₁ := h.2.1 a a a⁻¹
  rw [mul_inv_cancel, h.braid_one_right] at h₁
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  simp only [ofMul_mul] at h₁ ⊢
  linear_combination (norm := abel) - h₁

/-- Abelian 3-cocycles pull back along group homomorphisms. -/
theorem comp {H : Type*} [CommGroup H] (h : IsAbelianMulCocycle₃ ω c) (f : H →* G) :
    IsAbelianMulCocycle₃ (fun x y z => ω (f x) (f y) (f z)) (fun x y => c (f x) (f y)) := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · simpa only [map_mul] using h.1 (f g₁) (f g₂) (f g₃) (f g₄)
  · simpa only [map_mul] using h.2.1 (f g₁) (f g₂) (f g₃)
  · simpa only [map_mul] using h.2.2 (f g₁) (f g₂) (f g₃)

end IsAbelianMulCocycle₃

/-- With trivial `ω`, the pair `(1, c)` is an abelian 3-cocycle exactly when `c` is a
bicharacter. -/
theorem isAbelianMulCocycle₃_one_left_iff (c : G → G → A) :
    IsAbelianMulCocycle₃ (1 : G → G → G → A) c ↔
      (∀ a b d : G, c (a * b) d = c a d * c b d) ∧ ∀ a b d : G, c a (b * d) = c a b * c a d := by
  constructor
  · rintro ⟨-, h₁, h₂⟩
    refine ⟨fun a b d => ?_, fun a b d => ?_⟩
    · simpa using h₂ a b d
    · simpa [mul_comm] using h₁ a b d
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun _ _ _ _ => by simp, fun a b d => ?_, fun a b d => ?_⟩
    · simp [h₂, mul_comm]
    · simp [h₁]

end groupCohomology
