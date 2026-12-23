import Canon.LanglandsSatake.Torus.TripleQuotient
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# Tests for the points of the threefold convolution Grassmannian of a torus
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.TripleQuotientTests

open LanglandsSatake.Torus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-! ### Tests -/

/-- Two triples have the same class exactly when their loops have the same classes in `Gr_T` and
their points agree. -/
theorem mk_eq_mk_iff (g₁ g₂ g₁' g₂' : Loop k M) (z z' : TorusGrassmannianPoints k M) :
    TriplePoints.mk g₁ g₂ z = TriplePoints.mk g₁' g₂' z' ↔
      loopClass g₁ = loopClass g₁' ∧ loopClass g₂ = loopClass g₂' ∧ z = z' := by
  constructor
  · intro e
    obtain ⟨h₁, hh₁, h₂, hh₂, e₁, e₂, e₃⟩ := Quotient.exact e
    have e₂' : g₂' = g₂ * (h₁⁻¹ * h₂) := e₂.trans (by rw [mul_comm h₁⁻¹ g₂, mul_assoc])
    exact ⟨((congrArg loopClass e₁).trans (loopClass_mul_of_mem hh₁ g₁)).symm,
      ((congrArg loopClass e₂').trans
        (loopClass_mul_of_mem (mul_mem (inv_mem hh₁) hh₂) g₂)).symm,
      (e₃.trans (translate_of_mem (inv_mem hh₂) z)).symm⟩
  · rintro ⟨hg₁, hg₂, rfl⟩
    have hh₁ : g₁⁻¹ * g₁' ∈ arcs k M := QuotientGroup.eq.1 (congrArg Additive.toMul hg₁)
    have hh₂ : g₂⁻¹ * g₂' ∈ arcs k M := QuotientGroup.eq.1 (congrArg Additive.toMul hg₂)
    refine Quotient.sound ⟨g₁⁻¹ * g₁', hh₁, (g₁⁻¹ * g₁') * (g₂⁻¹ * g₂'), mul_mem hh₁ hh₂,
      (mul_inv_cancel_left g₁ g₁').symm, ?_,
      (translate_of_mem (inv_mem (mul_mem hh₁ hh₂)) z).symm⟩
    change g₂' = (g₁⁻¹ * g₁')⁻¹ * g₂ * (g₁⁻¹ * g₁' * (g₂⁻¹ * g₂'))
    rw [mul_comm _ g₂, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

/-- An arc moves from the first loop to the second. -/
theorem mk_mul_arc_eq (a : ArcGroup k (AddMonoidAlgebra k M) k) (g₁ g₂ : Loop k M)
    (z : TorusGrassmannianPoints k M) :
    TriplePoints.mk (g₁ * ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a) g₂ z =
      TriplePoints.mk g₁ (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a * g₂) z :=
  (Quotient.sound (s := tripleSetoid k M)
    (a := (g₁, ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a * g₂, z))
    (b := (g₁ * ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k a, g₂, z))
    ⟨_, ⟨a, rfl⟩, 1, one_mem _, rfl, by rw [mul_one, inv_mul_cancel_left],
      (translate_of_mem (by rw [inv_one]; exact one_mem _) _).symm⟩).symm

/-- Different points in the third place stay different. -/
theorem mk_ne_mk (g₁ g₂ : Loop k M) {z z' : TorusGrassmannianPoints k M} (h : z ≠ z') :
    TriplePoints.mk g₁ g₂ z ≠ TriplePoints.mk g₁ g₂ z' := fun e =>
  h ((mk_eq_mk_iff g₁ g₂ g₁ g₂ z z').1 e).2.2

/-- Loops `t^λ` and `t^μ` of different cocharacters in the middle give different classes. -/
theorem mk_tPow_ne [Module.Free ℤ M] [Module.Finite ℤ M] {lam mu : M →+ ℤ} (h : lam ≠ mu)
    (g : Loop k M) (z : TorusGrassmannianPoints k M) :
    TriplePoints.mk g (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra.mapDomainBialgHom k lam)) z ≠
      TriplePoints.mk g (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra.mapDomainBialgHom k mu)) z := fun e =>
  h ((cocharacterPoint_bijective k).1 ((mk_eq_mk_iff g _ g _ z z).1 e).2.1)

end LanglandsSatake.TripleQuotientTests

end
