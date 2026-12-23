/-
A bounded element carrying one cusp translate to another.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.BoundedIsometry
import Canon.Diagram.MoveBound.Proofs.Tower.OrbitBounds

/-!
# A bounded element between translates of a cusp

If the coordinate of a cusp is bounded in a frame and so is the coordinate of its translate by an
element, then some element with the same translate, that is, the element times one of the lattice,
moves the base point of the frame boundedly.

## Main results

* `LowDimensionalTopology.Tower.exists_dist_mul_lattice_le`
-/

open Canon (IsCuspData)
open Canon.UpperHalfSpace3 (toIsometryEquiv)
open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {m l : Fin k → otherGroup S.Γ} {τ : Fin k → ℂ}

/-- **A bounded element between translates of a cusp.** -/
theorem exists_dist_mul_lattice_le (hD : IsCuspData (otherGroup S.Γ) g h m l τ) {Z : ℕ}
    (a : SL(2, ℂ)) (i : Fin k) (d : S.Γ) {w w' : ℂ} (hτ : ‖τ i‖ ≤ Z)
    (hw : ∀ x y, ‖(a⁻¹ * g i * Canon.UpperHalfSpace3.translationMatrix w) x y‖ ≤ Z)
    {β : SL(2, ℂ)}
    (hβ : toIsometryEquiv (a * β) = (otherGroupEquiv S.Γ d).1 *
      toIsometryEquiv (g i * Canon.UpperHalfSpace3.translationMatrix w'))
    (hβZ : ∀ x y, ‖β x y‖ ≤ Z) :
    ∃ p q : ℤ, dist
      ((d * (otherGroupEquiv S.Γ).symm (m i ^ p * l i ^ q)).1 (a • basePoint)) (a • basePoint) ≤
        ((Z : ℝ) + 3) ^ 12 := by
  set T := fun v => Canon.UpperHalfSpace3.translationMatrix v with hT
  obtain ⟨p, q, hv⟩ := exists_norm_sub_lattice_le (hD.tau_im_ne_zero i) (w' - w)
  refine ⟨p, q, ?_⟩
  set Λ : S.Γ := (otherGroupEquiv S.Γ).symm (m i ^ p * l i ^ q)
  have hΛ : moebius (g i * T (p + q * τ i) * (g i)⁻¹) = Λ.1 := by
    refine moebius_eq_of_toIsometryEquiv_eq (S := S) ?_
    rw [hT, toIsometryEquiv_conj_translation hD]
    simp [Λ]
  have hd : ∀ x, a • β • x = d.1 (g i • T w' • x) := fun x => by
    have h1 : moebius (a * β) = d.1 * moebius (g i * T w') := by
      refine isometryGroupEquiv.injective ?_
      rw [map_mul isometryGroupEquiv, isometryGroupEquiv_moebius, isometryGroupEquiv_moebius, hβ]
      rfl
    have h2 := DFunLike.congr_fun h1 x
    rw [IsometryEquiv.mul_apply, map_mul, map_mul] at h2
    exact h2
  -- three bounded steps
  have h1 : dist (g i • T w • basePoint) (a • basePoint) ≤ 4 * (Z : ℝ) ^ 2 := by
    rw [← mul_smul, show g i * T w = a * (a⁻¹ * g i * T w) by group, mul_smul, dist_smul]
    exact dist_smul_basePoint_le hw
  have h2 : dist (a • β • basePoint) (a • basePoint) ≤ 4 * (Z : ℝ) ^ 2 := by
    rw [dist_smul]
    exact dist_smul_basePoint_le hβZ
  have h3 : dist (T (p + q * τ i) • T w • basePoint) (T w' • basePoint) ≤
      4 * ((Z + 3 : ℕ) : ℝ) ^ 2 := by
    rw [hT]
    simp only
    rw [← mul_smul, ← Canon.UpperHalfSpace3.translationMatrix_add,
      show (p : ℂ) + q * τ i + w = w' + -(w' - w - (p + q * τ i)) by ring,
      Canon.UpperHalfSpace3.translationMatrix_add, mul_smul, dist_smul]
    refine dist_smul_basePoint_le fun x y => norm_translationMatrix_apply_le ?_ x y
    rw [norm_neg]
    push_cast
    linarith [hv]
  set q₀ := a • basePoint
  set e : UpperHalfSpace := g i • T w • basePoint
  have he : (d * Λ).1 e = d.1 (g i • T (p + q * τ i) • T w • basePoint) := by
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, ← hΛ]
    show d.1 ((g i * T (p + q * τ i) * (g i)⁻¹) • g i • T w • basePoint) = _
    rw [mul_smul, mul_smul, inv_smul_smul]
  have h4 : dist ((d * Λ).1 e) (a • β • basePoint) ≤ 4 * ((Z + 3 : ℕ) : ℝ) ^ 2 := by
    rw [he, hd, IsometryEquiv.dist_eq, dist_smul]
    exact h3
  calc dist ((d * Λ).1 q₀) q₀
      ≤ dist ((d * Λ).1 q₀) ((d * Λ).1 e) + dist ((d * Λ).1 e) (a • β • basePoint) +
        dist (a • β • basePoint) q₀ := dist_triangle4 _ _ _ _
    _ ≤ 4 * (Z : ℝ) ^ 2 + 4 * ((Z + 3 : ℕ) : ℝ) ^ 2 + 4 * (Z : ℝ) ^ 2 := by
      gcongr
      rw [IsometryEquiv.dist_eq, dist_comm]
      exact h1
    _ ≤ ((Z : ℝ) + 3) ^ 12 := by
      push_cast
      have hz : (3 : ℝ) ≤ (Z : ℝ) + 3 := le_add_of_nonneg_left (Nat.cast_nonneg Z)
      have hpow : ((Z : ℝ) + 3) ^ 5 ≤ ((Z : ℝ) + 3) ^ 12 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg ((Z : ℝ) + 3), mul_le_mul hz hz (by norm_num) (by linarith),
        pow_le_pow_left₀ (by norm_num) hz 3, Nat.cast_nonneg (α := ℝ) Z]

end LowDimensionalTopology.Tower

end
