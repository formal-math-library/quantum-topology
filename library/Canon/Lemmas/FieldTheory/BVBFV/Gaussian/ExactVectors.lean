/-
Boundaries of the residual differential against closed fields.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExpansion

/-!
# Boundaries against closed fields

Let a solution `S` have residual part `i/ħ Q` and let `D` be the differential of `Q`.  Then the
derivative of `S` along a boundary `D x` vanishes on closed boundary fields.

## Main results

* `BVBFV.IsSolution.apply_differential_closed`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- A formal functional vanishes on lists with a zero entry. -/
theorem apply_zero_entry {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : f ∈ formalFunctionals W ℂ) (pre post : List W.Point) {z : W.Point} (hz : z.2 = 0) :
    f (pre ++ z :: post) = 0 := by
  obtain ⟨i, v⟩ := z
  obtain rfl : v = 0 := hz
  simpa using hf.2.1 pre post i 0 (0 : W.space i)

/-- **Boundaries of the residual differential vanish on closed fields.** -/
theorem IsSolution.apply_differential_closed (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S) {Q : ∀ g k, V g → V k → ℝ} {D : ∀ g k, V g →ₗ[ℝ] V k}
    (hres : ∀ g k (x : V g) (y : V k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) y] =
        Complex.I / ħ * (Q g k x y : ℂ))
    (hD : IsFormDifferential b Q D) {g k : ℤ} (x : V g)
    {y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point}
    (hy : ∀ z ∈ (boundaryDerivative P).apply y, z.2 = 0) :
    S [leftPoint (boundaryFields P) (D g k x), y] = 0 := by
  by_cases hk : k = g - 1
  swap
  · rw [hD.1 g k hk]
    exact apply_zero_entry h.mem [] [y] rfl
  subst hk
  have hsum := h.sum_derivative_eq hb hħ (x := x) (u := D g (g - 1) x) (fun j v => by
    rw [hres, hb.2.2.2.1 j (g - 1) v (D g (g - 1) x), hD.2]) y
  rw [List.sum_eq_zero fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact apply_zero_entry h.mem [leftPoint (boundaryFields P) x] [] (hy z hz)] at hsum
  exact (mul_eq_zero.1 hsum.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

end BVBFV
