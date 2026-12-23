/-
The unit ball of the Alexander norm and the dual of the Newton polytope.
-/
import Canon.Lemmas.Checks.AlexanderNorm
import Mathlib.Analysis.LocallyConvex.Polar

/-!
# The unit ball of the Alexander norm

Dunfield (*Alexander and Thurston norms*, Section 1) describes the Alexander norm by a ball that is
a multiple of a dual polytope.  When the Newton polytope of the Alexander polynomial has a centre of
symmetry, its dual with respect to this centre is the polytope meant, and the factor is `1 / 2`.

* `Checks.AlexanderNorm.setOf_alexanderNorm_le_one`: the unit ball as a polar.
-/

open Manifold3 Set
open scoped Pointwise

namespace Checks.AlexanderNorm

/-- **The unit ball of the Alexander norm.** When the Newton polytope of the Alexander polynomial is
symmetric about the point `c`, the unit ball of the Alexander norm is the polar of the polytope
moved by `-c` and scaled by `2`. -/
theorem setOf_alexanderNorm_le_one {X : Type*} [TopologicalSpace X] {x₀ : X}
    {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)} (hΔ : IsAlexanderPolynomial x₀ Δ)
    (h0 : Δ ≠ 0) {c : RealFirstHomology X x₀}
    (hc : ∀ x ∈ newtonPolytope Δ, c + (c - x) ∈ newtonPolytope Δ) :
    {φ | alexanderNorm hΔ φ ≤ 1} =
      (kroneckerPairing (x₀ := x₀)).flip.polar ((2 : ℝ) • (newtonPolytope Δ - {c})) := by
  ext φ
  rw [mem_ofPred_eq, alexanderNorm_le_one_iff hΔ h0, LinearMap.polar_mem_iff]
  constructor
  · rintro h _ ⟨_, ⟨x, hx, _, rfl, rfl⟩, rfl⟩
    have h1 := h x hx _ (hc x hx)
    have h2 := h _ (hc x hx) x hx
    rw [LinearMap.flip_apply, Real.norm_eq_abs, abs_le]
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2 ⊢
    constructor <;> linarith
  · intro h x hx y hy
    have key (z) (hz : z ∈ newtonPolytope Δ) : |2 * kroneckerPairing φ (z - c)| ≤ 1 := by
      simpa using h _ (smul_mem_smul_set (sub_mem_sub hz (mem_singleton c)))
    have h1 := (abs_le.1 (key x hx)).2
    have h2 := (abs_le.1 (key y hy)).1
    rw [map_sub] at h1 h2 ⊢
    linarith

end Checks.AlexanderNorm
