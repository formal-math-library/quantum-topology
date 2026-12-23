/-
Tests of quasi-Fuchsian groups.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Hyperbolic.LimitSet.Sanity
import Canon.Hyperbolic.QuasiFuchsian
import Canon.Lemmas.Hyperbolic.BentSurfaceGroup
import Canon.Lemmas.Hyperbolic.QuasiFuchsianExamples
import Canon.Lemmas.Hyperbolic.QuasiFuchsianSurface
import Canon.Lemmas.Hyperbolic.SphereAction

/-!
# Quasi-Fuchsian groups: tests

Closed surface groups of every genus and the modular group are quasi-Fuchsian, and so is a bent
surface group, whose limit curve is no geometric circle.  A group is not quasi-Fuchsian when it
is finite, when its limit set is one point, when it exchanges the sides of its limit circle, when
it reverses orientation, or when it is not discrete.  Conjugation by a Möbius transformation
carries quasi-Fuchsian groups to quasi-Fuchsian groups.
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups OnePoint

namespace Hyperbolic.QuasiFuchsianSanity

open QuasiFuchsianExamples

/-- The modular group is quasi-Fuchsian: its limit set is the extended real line and it keeps
both half-planes. -/
theorem isQuasiFuchsian_modularGroup : IsQuasiFuchsian modularGroup := by
  refine ⟨map_le_orientationPreserving _, finite_of_le_picard modularMatrices_le_picard,
    limitSet_modularGroup ▸ isSimpleClosedCurve_realCircle, fun g hg p hp => ?_⟩
  rw [limitSet_modularGroup] at hp ⊢
  exact component_eq_of_real (im_eq_zero_of_moebius_mem hg) hp

/-- Purcell's Example 12.11: for every genus at least two some quasi-Fuchsian group is a closed
surface group, with limit set a geometric circle. -/
theorem exists_isQuasiFuchsian_surfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Nonempty (H ≃* SurfaceGroup g) ∧ IsSurfaceGroup H ∧ IsQuasiFuchsian H ∧
        limitSet H = realCircle :=
  QuasiFuchsianExamples.exists_surfaceGroup_isQuasiFuchsian hg

/-- A finite group is not quasi-Fuchsian: its limit set is empty. -/
theorem not_isQuasiFuchsian_of_finite (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    [Finite Γ] : ¬ IsQuasiFuchsian Γ := by
  intro h
  obtain ⟨γ, -, hγ⟩ := h.isSimpleClosedCurve_limitSet
  rw [LimitSetSanity.limitSet_eq_empty_of_finite] at hγ
  exact Set.range_nonempty γ |>.ne_empty hγ

/-- The integer translations are not quasi-Fuchsian: their limit set is one point. -/
theorem not_isQuasiFuchsian_translationGroup : ¬ IsQuasiFuchsian translationGroup := by
  intro h
  obtain ⟨γ, hγ, hr⟩ := h.isSimpleClosedCurve_limitSet
  rw [limitSet_translationGroup] at hr
  have key : ∀ q, γ q = ∞ := fun q => (hr.le (Set.mem_range_self q) :)
  have h2 : (1 : Circle) = Circle.exp Real.pi := hγ.injective (by rw [key, key])
  have h3 := congrArg Complex.re (congrArg Subtype.val h2)
  simp [Circle.coe_exp] at h3
  linarith

/-- A group with a half turn exchanging the two sides of its limit circle is not quasi-Fuchsian,
although it is discrete and its limit set is a Jordan curve. -/
theorem not_isQuasiFuchsian_swappingGroup : ¬ IsQuasiFuchsian swappingGroup := by
  intro h
  obtain ⟨g, hg, p, hp, hne⟩ := exists_component_ne_swappingGroup
  rw [← limitSet_swappingGroup] at hp hne
  exact hne (h.connectedComponentIn_moebiusAtInfinity g hg p hp)

/-- The reflected modular group is not quasi-Fuchsian: it reverses orientation, although it is
discrete, its limit set is a Jordan curve and its Möbius elements keep both sides. -/
theorem not_isQuasiFuchsian_reflectedGroup : ¬ IsQuasiFuchsian reflectedGroup := by
  intro h
  obtain ⟨g, hg⟩ := h.le_orientationPreserving (x := QuasiFuchsianExamples.reflection)
    (Or.inr (by rw [reflection_mul_self]; exact one_mem _))
  exact moebius_ne_reflection g hg

/-- The real affine group is not quasi-Fuchsian: it is not discrete, although only its identity
has a fixed point. -/
theorem not_isQuasiFuchsian_affineGroup : ¬ IsQuasiFuchsian affineGroup := fun h =>
  infinite_affineGroup (h.properlyDiscontinuous _ _)

/-- A conjugate of a quasi-Fuchsian group by a Möbius transformation is quasi-Fuchsian. -/
theorem isQuasiFuchsian_map_conj {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : IsQuasiFuchsian Γ) (a : SL(2, ℂ)) :
    IsQuasiFuchsian (Γ.map (MulAut.conj (moebius a)).toMonoidHom) := by
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toEquiv := MulAction.toPerm (Matrix.SpecialLinearGroup.toGL a)
      continuous_toFun := OnePoint.continuous_gl_smul _
      continuous_invFun := OnePoint.continuous_gl_smul _ }
  have he : ∀ p, moebiusAtInfinity a p = e p := fun p => rfl
  have hL : limitSet (Γ.map (MulAut.conj (moebius a)).toMonoidHom) = e '' limitSet Γ :=
    LimitSetSanity.limitSet_map_conj a
  refine ⟨?_, fun c r => ?_, ?_, fun g hg q hq => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨b, rfl⟩ := h.le_orientationPreserving hf
    exact ⟨a * b * a⁻¹, by simp⟩
  · refine ((h.properlyDiscontinuous ((moebius a).symm c) r).image
      (MulAut.conj (moebius a)).toMonoidHom).subset ?_
    rintro _ ⟨⟨f, hf, rfl⟩, y, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨f, ⟨hf, f ((moebius a).symm x), ⟨(moebius a).symm x, ?_, rfl⟩, ?_⟩, rfl⟩
    · rwa [Metric.mem_closedBall, (moebius a).symm.dist_eq]
    · rw [Metric.mem_closedBall, ← (moebius a).dist_eq, (moebius a).apply_symm_apply]
      exact hy
  · obtain ⟨γ, hγ, hr⟩ := h.isSimpleClosedCurve_limitSet
    exact ⟨e ∘ γ, e.isEmbedding.comp hγ, by rw [Set.range_comp, hr, hL]⟩
  · rw [hL, ← e.image_compl] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨f, hf, hfg⟩ := hg
    obtain ⟨b, rfl⟩ := h.le_orientationPreserving hf
    have hconj : moebius g = moebius (a * b * a⁻¹) := by simpa using hfg.symm
    have hb : moebiusAtInfinity g (e p) = e (moebiusAtInfinity b p) := by
      have hneg : ∀ (k : SL(2, ℂ)) (x : OnePoint ℂ),
          moebiusAtInfinity (-k) x = moebiusAtInfinity k x := by
        intro k x
        induction x using OnePoint.rec with
        | infty =>
          simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
          split_ifs <;> simp_all
        | coe z =>
          have e2 : ∀ c d : ℂ, -c * z + -d = -(c * z + d) := fun c d => by ring
          simp only [moebiusAtInfinity, OnePoint.smul_some_eq_ite,
            Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_neg,
            Matrix.neg_apply, e2, neg_eq_zero, neg_div_neg_eq]
          split_ifs <;> simp_all
      have key : moebiusAtInfinity g (e p) = moebiusAtInfinity (a * b * a⁻¹) (e p) := by
        rcases eq_or_eq_neg hconj with rfl | rfl
        · rfl
        · exact hneg _ _
      rw [key, ← he, ← he]
      simp only [moebiusAtInfinity, ← mul_smul, ← map_mul, inv_mul_cancel_right]
    rw [hb]
    have hbp : moebiusAtInfinity b p ∈ (limitSet Γ)ᶜ := fun hm => hp (by
      obtain ⟨p', hp', hpe⟩ := (LimitSetSanity.moebiusAtInfinity_image_limitSet hf).symm ▸ hm
      rwa [← MulAction.injective (Matrix.SpecialLinearGroup.toGL b) hpe])
    rw [← e.image_connectedComponentIn hbp, ← e.image_connectedComponentIn hp,
      h.connectedComponentIn_moebiusAtInfinity b hf p hp]

/-- Purcell's Example 12.11, second half: a bent closed surface group is quasi-Fuchsian, although
its limit set is no geometric circle, the image of the extended real line under no Möbius
transformation. -/
theorem exists_isQuasiFuchsian_not_circle :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), IsQuasiFuchsian H ∧ IsSurfaceGroup H ∧
      ∀ a : SL(2, ℂ), limitSet H ≠ moebiusAtInfinity a '' realCircle := by
  obtain ⟨H, hq, hs, A, hA, him⟩ := BentSurface.exists_isQuasiFuchsian_nonreal
  refine ⟨H, hq, hs, fun a ha => him ?_⟩
  have hback : ∀ p, moebiusAtInfinity a⁻¹ (moebiusAtInfinity a p) = p := fun p => by
    simp [moebiusAtInfinity, ← mul_smul]
  have h := BentSurface.im_trace_sq_eq_zero (a⁻¹ * A * a) fun p hp => by
    obtain ⟨q, hq, hqe⟩ : moebiusAtInfinity A (moebiusAtInfinity a p) ∈
        moebiusAtInfinity a '' realCircle := by
      rw [← ha, ← LimitSetSanity.moebiusAtInfinity_image_limitSet hA, ha]
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [show moebiusAtInfinity (a⁻¹ * A * a) p =
      moebiusAtInfinity a⁻¹ (moebiusAtInfinity A (moebiusAtInfinity a p)) by
        simp [moebiusAtInfinity, map_mul, mul_smul], ← hqe, hback]
    exact hq
  have htr : ((a⁻¹ * A * a : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  rw [← Matrix.trace_fin_two, ← htr, Matrix.trace_fin_two]
  exact h

end Hyperbolic.QuasiFuchsianSanity

end
