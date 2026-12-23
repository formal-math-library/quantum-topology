/-
The colours of a local modification along an edge with a projective colour.
-/
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledSigma

/-!
# Colours for a local modification

A local modification along an edge coloured by a projective module `P` puts on the edge two
coupons coloured by morphisms `f : P → V_α ⊗ W` and `g : V_α ⊗ W → P` with `g ∘ f = Id_P`, for a
complex number `α` which is not an integer.  For the zero class, the module `P` is homogeneous
of degree `0`, and then `W` is homogeneous of the degree opposite to the degree `α + r - 1` of
`V_α`.  This file gives such colours: `P = V_α ⊗ V_{-α}` and `W = V_{-α}`, with the identity
for `f` and `g`.

* `QuantumGroup.UnrolledSl2.projective_typicalModule_tensor`: `V_α ⊗ Z` is projective for every
  weight module `Z`, when `α` is not an integer or is an integer multiple of `r`.
* `QuantumGroup.UnrolledSl2.hasDegree_neg_typicalModule_neg`: `V_{-α}` is homogeneous of degree
  `-(α + r - 1)`.
* `QuantumGroup.UnrolledSl2.hasDegree_zero_typicalModule_tensor_neg`: `V_α ⊗ V_{-α}` is
  homogeneous of degree `0`.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- For `α` not an integer, or an integer multiple of `r`, the module `V_α ⊗ Z` is projective,
for every weight module `Z`: the projective weight modules form an ideal. -/
theorem projective_typicalModule_tensor {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) (Z : WeightModuleB r) :
    Projective (typicalModule r α ⊗ Z) := by
  have hproj : isProjective (WeightModuleB r) (typicalModule r α ⊗ Z) := by
    rw [WeightModuleB.isProjective_eq_rightIdealOf hα]
    exact ⟨Z, ⟨Retract.refl _⟩⟩
  exact hproj

/-- The module `V_{-α}` is homogeneous of degree `-(α + r - 1)`: its degree `-α + r - 1`
differs from it by the even integer `2 (r - 1)`. -/
theorem hasDegree_neg_typicalModule_neg (α : ℂ) :
    WeightModuleB.hasDegree r (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (typicalModule r (-α)) := by
  rw [hasDegree_typicalModule_iff, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(r : ℤ) - 1, ?_⟩
  simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  ring

/-- The module `V_α ⊗ V_{-α}` is homogeneous of degree `0`. -/
theorem hasDegree_zero_typicalModule_tensor_neg (α : ℂ) :
    WeightModuleB.hasDegree r 0 (typicalModule r α ⊗ typicalModule r (-α)) := by
  have h := WeightModuleB.hasDegree_tensor ((hasDegree_typicalModule_iff r α _).2 rfl)
    (hasDegree_neg_typicalModule_neg (r := r) α)
  rwa [add_neg_cancel] at h

end UnrolledSl2

end QuantumGroup
