import Canon.Lemmas.InvariantTheory.InvariantFunctions
import Canon.Skein.SLnWeb.CharacterRing
import Mathlib.Tactic.LinearCombination

/-!
# The trace functions on a character variety

The functions `χ_g` generate the coordinate ring of the `SL_n`-character variety.  For `n = 3` they
satisfy the identity that says that the polarised determinant of three matrices does not change when
all three are multiplied by the same matrix of determinant `1`.

* `Checks.TraceFunctions.adjoin_traceFun`: the functions `χ_g` generate the ring.
* `Checks.TraceFunctions.traceFun_identity`: the trace identity for `n = 3`.
-/

open Skein.SLnWeb Matrix

namespace Checks.TraceFunctions

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} {G : Type*} [Group G]
  [Group.FG G]

/-- **The functions `χ_g` generate the coordinate ring** of the character variety. -/
theorem adjoin_traceFun [NeZero n] :
    Algebra.adjoin K (Set.range (traceFun K n (G := G))) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have h : f.1 ∈ (Algebra.adjoin K (Set.range (traceFun K n (G := G)))).map
      (characterRing K n G).val := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact InvariantTheory.mem_adjoin_trace_of_invariant_function f.2.1 f.2.2
  obtain ⟨x, hx, hxf⟩ := h
  rwa [← show x = f from Subtype.ext hxf]

section Polarisation

variable {R : Type*} [CommRing R]

/-- The polarisation of the determinant of a matrix of size `3`. -/
def polarDet (A B C : Matrix (Fin 3) (Fin 3) R) : R :=
  (A + B + C).det - (A + B).det - (A + C).det - (B + C).det + A.det + B.det + C.det

/-- The polarised determinant in terms of traces. -/
theorem polarDet_eq (A B C : Matrix (Fin 3) (Fin 3) R) :
    polarDet A B C = A.trace * B.trace * C.trace - A.trace * (B * C).trace -
      B.trace * (A * C).trace - C.trace * (A * B).trace + (A * B * C).trace +
      (A * C * B).trace := by
  simp only [polarDet, det_fin_three, trace_fin_three, mul_apply, Fin.sum_univ_three,
    Matrix.add_apply]
  ring

/-- The polarised determinant of the products with a matrix. -/
theorem polarDet_mul (A B C M : Matrix (Fin 3) (Fin 3) R) :
    polarDet (A * M) (B * M) (C * M) = polarDet A B C * M.det := by
  simp only [polarDet, ← add_mul, det_mul]
  ring

end Polarisation

/-- **The trace identity for `n = 3`.** -/
theorem traceFun_identity (g₀ g₁ g₂ g₃ : G) :
    traceFun K 3 g₁ * traceFun K 3 g₂ * traceFun K 3 g₃ - traceFun K 3 g₁ * traceFun K 3 (g₂ * g₃) -
        traceFun K 3 g₂ * traceFun K 3 (g₁ * g₃) - traceFun K 3 g₃ * traceFun K 3 (g₁ * g₂) +
        traceFun K 3 (g₁ * g₂ * g₃) + traceFun K 3 (g₁ * g₃ * g₂) -
      traceFun K 3 (g₁ * g₀) * traceFun K 3 (g₂ * g₀) * traceFun K 3 (g₃ * g₀) +
      traceFun K 3 (g₁ * g₀) * traceFun K 3 (g₂ * g₀ * g₃ * g₀) +
      traceFun K 3 (g₂ * g₀) * traceFun K 3 (g₁ * g₀ * g₃ * g₀) +
      traceFun K 3 (g₃ * g₀) * traceFun K 3 (g₁ * g₀ * g₂ * g₀) -
      traceFun K 3 (g₁ * g₀ * g₂ * g₀ * g₃ * g₀) - traceFun K 3 (g₁ * g₀ * g₃ * g₀ * g₂ * g₀) =
      0 := by
  refine Subtype.ext (funext fun ρ => ?_)
  have h := polarDet_mul (ρ g₁).1 (ρ g₂).1 (ρ g₃).1 (ρ g₀).1
  rw [(ρ g₀).2, mul_one, polarDet_eq, polarDet_eq] at h
  have key : ∀ g, (traceFun K 3 g).1 ρ = (ρ g).1.trace := fun _ => rfl
  change (traceFun K 3 g₁).1 ρ * (traceFun K 3 g₂).1 ρ * (traceFun K 3 g₃).1 ρ -
        (traceFun K 3 g₁).1 ρ * (traceFun K 3 (g₂ * g₃)).1 ρ -
        (traceFun K 3 g₂).1 ρ * (traceFun K 3 (g₁ * g₃)).1 ρ -
        (traceFun K 3 g₃).1 ρ * (traceFun K 3 (g₁ * g₂)).1 ρ +
        (traceFun K 3 (g₁ * g₂ * g₃)).1 ρ + (traceFun K 3 (g₁ * g₃ * g₂)).1 ρ -
      (traceFun K 3 (g₁ * g₀)).1 ρ * (traceFun K 3 (g₂ * g₀)).1 ρ *
        (traceFun K 3 (g₃ * g₀)).1 ρ +
      (traceFun K 3 (g₁ * g₀)).1 ρ * (traceFun K 3 (g₂ * g₀ * g₃ * g₀)).1 ρ +
      (traceFun K 3 (g₂ * g₀)).1 ρ * (traceFun K 3 (g₁ * g₀ * g₃ * g₀)).1 ρ +
      (traceFun K 3 (g₃ * g₀)).1 ρ * (traceFun K 3 (g₁ * g₀ * g₂ * g₀)).1 ρ -
      (traceFun K 3 (g₁ * g₀ * g₂ * g₀ * g₃ * g₀)).1 ρ -
      (traceFun K 3 (g₁ * g₀ * g₃ * g₀ * g₂ * g₀)).1 ρ = 0
  simp only [key, map_mul, SpecialLinearGroup.coe_mul]
  simp only [mul_assoc] at h ⊢
  linear_combination -h

end Checks.TraceFunctions
