/-
Isometries of a standard form that keep a total part of the cone.
-/
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# Isometries that keep a total part of the cone

An isometry of a standard form that commutes with the representation and carries a total set of
cone vectors into the cone is the identity.

## Main results

* `FieldTheoryResults.ConformalNets.eq_self_of_commute_of_mem_cone`: the statement.
-/

open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **An isometry that commutes with the representation and keeps a total part of the cone is the
identity.** -/
theorem eq_self_of_commute_of_mem_cone {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {M : VonNeumannAlgebra L} (S : StandardForm M)
    (z : S.space →ₗᵢ[ℂ] S.space) (hz : ∀ x v, z (S.rep x v) = S.rep x (z v)) {P : Set S.space}
    (hP : ∀ ξ ∈ P, ξ ∈ S.cone ∧ z ξ ∈ S.cone) (hd : Dense (Submodule.span ℂ P : Set S.space))
    (v : S.space) : z v = v := by
  obtain ⟨y, hy⟩ := (S.mem_commutant
      z.toContinuousLinearMap).1 fun g hg => by
    obtain ⟨x, rfl⟩ := hg
    exact ContinuousLinearMap.ext fun v => (hz x v).symm
  have hy' : ∀ v, z v = S.J (S.rep (star y) (S.J v)) := fun v => by
    rw [← S.right_apply, hy]
    rfl
  -- `z` commutes with the conjugation
  have hJ : ∀ v, S.rep (star y) v = z v := fun v => by
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := S.rep (star y))
      (g := z.toContinuousLinearMap) hd fun ξ hξ => ?_) v
    obtain ⟨h, h'⟩ := hP ξ hξ
    have e := congrArg S.J (hy' ξ)
    rw [S.J_J, S.J_of_mem_cone ξ h, S.J_of_mem_cone _ h'] at e
    exact e.symm
  have hzJ : ∀ w, S.J (z w) = z (S.J w) := fun w => by
    conv_lhs => rw [hy', S.J_J, hJ]
  have hy'' : ∀ w, S.rep y w = z w := fun w => by
    have hc : ((star y : M.toStarSubalgebra) : L →L[ℂ] L) ∈ M.commutant :=
      S.mem_commutant_of_rep (mem_commutant_iff.2 fun g hg => by
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
        refine ContinuousLinearMap.ext fun v => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hJ, hJ]
        exact (hz x v).symm)
    have e := DFunLike.congr_fun (S.right_of_mem_center (star y) hc) (S.J w)
    rw [S.right_apply, star_star, hJ, S.J_J, ← hzJ] at e
    exact S.J.injective e
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_on
    (f := z.toContinuousLinearMap)
    (g := ContinuousLinearMap.id ℂ S.space) hd fun ξ hξ => ?_) v
  obtain ⟨h, h'⟩ := hP ξ hξ
  show z ξ = ξ
  -- the vector `(1 - z) J (1 - z) J ξ = (1 - z) (1 - z) ξ` lies in the cone
  have hw := S.mul_right_mem_cone (1 - y) ξ h
  have hsa : ∀ u w, ⟪z u, w⟫_ℂ = ⟪u, z w⟫_ℂ := fun u w => by
    rw [← hy'' u, ← hJ w, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, map_star]
  have hzz : z (z ξ) = ξ := ext_inner_right ℂ fun w => by rw [hsa, z.inner_map_map]
  have e : S.rep (1 - y) ((S.right (star (1 - y))).unop ξ) = ξ - z ξ - (z ξ - ξ) := by
    have e₁ : ∀ w, S.rep (1 - y) w = w - z w := fun w => by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self, hy'']
    rw [S.right_apply, star_star, S.J_of_mem_cone ξ h, e₁, e₁, map_sub, S.J_of_mem_cone ξ h,
      S.J_of_mem_cone _ h', map_sub, hzz]
  rw [e, S.cone_eq] at hw
  have h₀ := (Complex.le_def.1 (hw (z ξ) h')).1
  simp only [inner_sub_left, inner_self_eq_norm_sq_to_K, z.norm_map, Complex.zero_re,
    Complex.sub_re] at h₀
  have hn := @norm_sub_sq ℂ _ _ _ _ (z ξ) ξ
  rw [z.norm_map, ← inner_re_symm] at hn
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm ?_ (sq_nonneg _))))
  rw [hn]
  norm_cast at h₀
  simp only [RCLike.re_to_complex] at h₀ ⊢
  rw [show ((RCLike.ofReal (‖ξ‖ ^ 2) : ℂ)).re = ‖ξ‖ ^ 2 from RCLike.ofReal_re (K := ℂ) _] at h₀
  linarith

end FieldTheoryResults.ConformalNets
