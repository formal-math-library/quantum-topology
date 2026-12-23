import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Abelian 3-cocycles

An abelian 3-cocycle on an abelian group `G` with values in an abelian group `A` is a pair
`(ω, c)` of a 3-cocycle `ω : G → G → G → A` and a function `c : G → G → A` satisfying the two
hexagon equations.  Such pairs form a group under pointwise multiplication.  They are the
data of a braided monoidal structure on the category of `G`-graded vector spaces: `ω` gives
the associativity isomorphism and `c` the braiding.

## Main definitions

* `groupCohomology.IsAbelianMulCocycle₃ ω c`: the pair `(ω, c)` is an abelian 3-cocycle.
* `groupCohomology.mulAbelianCocycles₃ G A`: the group of abelian 3-cocycles.
-/

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- A pair `(ω, c)` of functions `ω : G → G → G → A` and `c : G → G → A` on an abelian group
`G`, with values in an abelian group `A` written multiplicatively, is an abelian 3-cocycle
when `ω` is a 3-cocycle and the two hexagon equations hold:
`ω(g₂,g₃,g₁) c(g₁,g₂g₃) ω(g₁,g₂,g₃) = c(g₁,g₃) ω(g₂,g₁,g₃) c(g₁,g₂)` and
`ω(g₃,g₁,g₂)⁻¹ c(g₁g₂,g₃) ω(g₁,g₂,g₃)⁻¹ = c(g₁,g₃) ω(g₁,g₃,g₂)⁻¹ c(g₂,g₃)`.

See more: egno-tensor-categories p.221 -/
def IsAbelianMulCocycle₃ (ω : G → G → G → A) (c : G → G → A) : Prop :=
  IsMulCocycle₃B ω ∧
    (∀ g₁ g₂ g₃ : G,
      ω g₂ g₃ g₁ * c g₁ (g₂ * g₃) * ω g₁ g₂ g₃ = c g₁ g₃ * ω g₂ g₁ g₃ * c g₁ g₂) ∧
    ∀ g₁ g₂ g₃ : G,
      (ω g₃ g₁ g₂)⁻¹ * c (g₁ * g₂) g₃ * (ω g₁ g₂ g₃)⁻¹ =
        c g₁ g₃ * (ω g₁ g₃ g₂)⁻¹ * c g₂ g₃

theorem isAbelianMulCocycle₃_one : IsAbelianMulCocycle₃ (1 : G → G → G → A) (1 : G → G → A) := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp

theorem IsAbelianMulCocycle₃.mul {ω ω' : G → G → G → A} {c c' : G → G → A}
    (h : IsAbelianMulCocycle₃ ω c) (h' : IsAbelianMulCocycle₃ ω' c') :
    IsAbelianMulCocycle₃ (ω * ω') (c * c') := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · have h₁ := h.1 g₁ g₂ g₃ g₄
    have h₂ := h'.1 g₁ g₂ g₃ g₄
    simp only [Pi.mul_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    have h₂ := congrArg Additive.ofMul h₂
    simp only [ofMul_mul] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ + h₂
  · have h₁ := h.2.1 g₁ g₂ g₃
    have h₂ := h'.2.1 g₁ g₂ g₃
    simp only [Pi.mul_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    have h₂ := congrArg Additive.ofMul h₂
    simp only [ofMul_mul] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ + h₂
  · have h₁ := h.2.2 g₁ g₂ g₃
    have h₂ := h'.2.2 g₁ g₂ g₃
    simp only [Pi.mul_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    have h₂ := congrArg Additive.ofMul h₂
    simp only [ofMul_mul, ofMul_inv] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ + h₂

theorem IsAbelianMulCocycle₃.inv {ω : G → G → G → A} {c : G → G → A}
    (h : IsAbelianMulCocycle₃ ω c) : IsAbelianMulCocycle₃ ω⁻¹ c⁻¹ := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · have h₁ := h.1 g₁ g₂ g₃ g₄
    simp only [Pi.inv_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    simp only [ofMul_mul, ofMul_inv] at h₁ ⊢
    linear_combination (norm := abel) - h₁
  · have h₁ := h.2.1 g₁ g₂ g₃
    simp only [Pi.inv_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    simp only [ofMul_mul, ofMul_inv] at h₁ ⊢
    linear_combination (norm := abel) - h₁
  · have h₁ := h.2.2 g₁ g₂ g₃
    simp only [Pi.inv_apply]
    apply Additive.ofMul.injective
    have h₁ := congrArg Additive.ofMul h₁
    simp only [ofMul_mul, ofMul_inv] at h₁ ⊢
    linear_combination (norm := abel) - h₁

variable (G A) in
/-- The group `Z³_ab(G, A)` of abelian 3-cocycles on the abelian group `G` with values in the
abelian group `A`: the pairs `(ω, c)` that are abelian 3-cocycles, a subgroup of all pairs of
functions under pointwise multiplication.

See more: egno-tensor-categories p.221 -/
def mulAbelianCocycles₃ : Subgroup ((G → G → G → A) × (G → G → A)) where
  carrier := {p | IsAbelianMulCocycle₃ p.1 p.2}
  mul_mem' := fun h h' => IsAbelianMulCocycle₃.mul h h'
  one_mem' := isAbelianMulCocycle₃_one
  inv_mem' := fun h => IsAbelianMulCocycle₃.inv h

end groupCohomology
