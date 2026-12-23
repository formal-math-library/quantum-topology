import Canon.AlgebraicTopology.Spectrum.Equivariant.RepresentationRing
import Canon.RepresentationTheory.RepresentationRing.Sanity
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex
import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle

open Complex

namespace FDRep.realRepresentationRing

/-- The character at `k ∈ ZMod 4`, `x ↦ χ_x(k)`, as a ring homomorphism on RO(C₄). -/
noncomputable def chiC4 (k : ZMod 4) :
    FDRep.realRepresentationRing (Multiplicative (ZMod 4)) →+* ℝ :=
  (FDRep.charHom (Multiplicative.ofAdd k)).comp (Subring.subtype _)

/-- The character of the class of a concrete representation is the trace of the action. -/
theorem chiC4_ofRep {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : Representation ℝ (Multiplicative (ZMod 4)) W) (hρ : ∀ w, Continuous fun g => ρ g w)
    (k : ZMod 4) :
    chiC4 k (ofRep ρ hρ) = LinearMap.trace ℝ W (ρ (Multiplicative.ofAdd k)) :=
  FDRep.charHom_of _ (FDRep.of ρ)

/-- σ₄ has dimension 1 (character 1 at the identity), its generator acts by -1, and the element
of order 2 acts trivially: the character of σ₄ is (1, -1, 1, …). -/
theorem chiC4_sigmaC4_values :
    chiC4 0 sigmaC4 = 1 ∧ chiC4 1 sigmaC4 = -1 ∧ chiC4 2 sigmaC4 = 1 := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have hs : ∀ k : ZMod 4, chiC4 k sigmaC4 = (-1) ^ k.val := fun k => by
    rw [sigmaC4, chiC4_ofRep]
    change LinearMap.trace ℝ ℝ (((-1 : ℝ) ^ k.val) • 1) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs]
  · rw [ZMod.val_zero, pow_zero]
  · rw [h1, pow_one]
  · rw [h2]
    norm_num

/-- λ has dimension 2, trace 0 at the generator (rotation by 90°) and trace -2 at the element of
order 2 (rotation by 180°): the character of λ is (2, 0, -2, …). -/
theorem chiC4_lambdaC4_values :
    chiC4 0 lambdaC4 = 2 ∧ chiC4 1 lambdaC4 = 0 ∧ chiC4 2 lambdaC4 = -2 := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have hl : ∀ k : ZMod 4, chiC4 k lambdaC4 = 2 * (I ^ k.val).re := fun k => by
    rw [lambdaC4, chiC4_ofRep]
    exact Algebra.trace_complex_apply (I ^ k.val)
  refine ⟨?_, ?_, ?_⟩ <;> rw [hl]
  · rw [ZMod.val_zero, pow_zero, one_re, mul_one]
  · rw [h1, pow_one, I_re, mul_zero]
  · rw [h2, I_sq, neg_re, one_re]
    norm_num

/-- Non-instance: σ₄ is not the trivial class 1 (their characters differ at the generator). -/
theorem sigmaC4_ne_one : sigmaC4 ≠ 1 := by
  have hs : ∀ k : ZMod 4, chiC4 k sigmaC4 = (-1) ^ k.val := fun k => by
    rw [sigmaC4, chiC4_ofRep]
    change LinearMap.trace ℝ ℝ (((-1 : ℝ) ^ k.val) • 1) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  intro h
  have e := congrArg (chiC4 1) h
  have h1 : (1 : ZMod 4).val = 1 := rfl
  rw [hs, h1, pow_one, map_one] at e
  norm_num at e

/-- Non-instance: λ is not 1 + σ₄ (the reflection representation of C₄ on ℝ², which has the same
dimension and the same trace at the generator, but trace 2, not -2, at the element of order 2). -/
theorem lambdaC4_ne_one_add_sigmaC4 : lambdaC4 ≠ 1 + sigmaC4 := by
  have hs : ∀ k : ZMod 4, chiC4 k sigmaC4 = (-1) ^ k.val := fun k => by
    rw [sigmaC4, chiC4_ofRep]
    change LinearMap.trace ℝ ℝ (((-1 : ℝ) ^ k.val) • 1) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hl : ∀ k : ZMod 4, chiC4 k lambdaC4 = 2 * (I ^ k.val).re := fun k => by
    rw [lambdaC4, chiC4_ofRep]
    exact Algebra.trace_complex_apply (I ^ k.val)
  intro h
  have e := congrArg (chiC4 2) h
  have h2 : (2 : ZMod 4).val = 2 := rfl
  rw [hl, map_add, map_one, hs, h2, I_sq, neg_re, one_re] at e
  norm_num at e

/-- Characterisation, independence half: 1, σ₄, λ are ℤ-linearly independent in RO(C₄). -/
theorem linearIndependent_one_sigmaC4_lambdaC4 :
    LinearIndependent ℤ
      ![(1 : FDRep.realRepresentationRing (Multiplicative (ZMod 4))), sigmaC4, lambdaC4] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • 1 + c 1 • sigmaC4 + c 2 • lambdaC4 = 0 at hc
  have hs : ∀ k : ZMod 4, chiC4 k sigmaC4 = (-1) ^ k.val := fun k => by
    rw [sigmaC4, chiC4_ofRep]
    change LinearMap.trace ℝ ℝ (((-1 : ℝ) ^ k.val) • 1) = _
    rw [map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hl : ∀ k : ZMod 4, chiC4 k lambdaC4 = 2 * (I ^ k.val).re := fun k => by
    rw [lambdaC4, chiC4_ofRep]
    exact Algebra.trace_complex_apply (I ^ k.val)
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have l0 := hl 0
  have l1 := hl 1
  have l2 := hl 2
  rw [ZMod.val_zero, pow_zero] at s0
  rw [v1, pow_one] at s1
  rw [v2, neg_one_sq] at s2
  rw [ZMod.val_zero, pow_zero, one_re, mul_one] at l0
  rw [v1, pow_one, I_re, mul_zero] at l1
  rw [v2, I_sq, neg_re, one_re] at l2
  have e0 := congrArg (chiC4 0) hc
  have e1 := congrArg (chiC4 1) hc
  have e2 := congrArg (chiC4 2) hc
  simp only [map_add, map_zsmul, map_zero, map_one, s0, s1, s2, l0, l1, l2] at e0 e1 e2
  simp only [zsmul_eq_mul] at e0 e1 e2
  have h0 : c 0 = 0 := by exact_mod_cast (by linarith : (c 0 : ℝ) = 0)
  have h1 : c 1 = 0 := by exact_mod_cast (by linarith : (c 1 : ℝ) = 0)
  have h2 : c 2 = 0 := by exact_mod_cast (by linarith : (c 2 : ℝ) = 0)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The complex representation ring R(G) is in the library: `RepresentationRing G` of
`Canon.AlgebraicTopology.KTheory.Equivariant.Bundle`, a commutative ring. This definition pins it at the
module's group C₄ = `Multiplicative (ZMod 4)` (discrete): its unit is the class of the trivial
representation `𝟙_ (ContinuousFDRep C₄)`, and the product of two classes `[V]`, `[W]` is the class
`[V ⊗ W]` of the tensor product of continuous complex representations.
Catalogue: ht-def-representation-ring-2. -/
theorem complexRepresentationRingC4_unit_and_tensor :
    (1 : RepresentationRing (Multiplicative (ZMod 4))) =
        QuotientAddGroup.mk (FreeAbelianGroup.of
          (CategoryTheory.MonoidalCategory.tensorUnit
            (ContinuousFDRep (Multiplicative (ZMod 4))))) ∧
      ∀ V W : ContinuousFDRep (Multiplicative (ZMod 4)),
        (QuotientAddGroup.mk (FreeAbelianGroup.of V) :
            RepresentationRing (Multiplicative (ZMod 4))) *
              QuotientAddGroup.mk (FreeAbelianGroup.of W) =
          QuotientAddGroup.mk
            (FreeAbelianGroup.of (CategoryTheory.MonoidalCategory.tensorObj V W)) :=
  ⟨rfl, fun V W => by
    show RepresentationRing.mul _ _ = _
    simp only [RepresentationRing.mul, RepresentationRing.mulLeft, QuotientAddGroup.lift_mk,
      FreeAbelianGroup.lift_apply_of]⟩

end FDRep.realRepresentationRing
