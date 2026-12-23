import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Slice
import Canon.Lemmas.ComplementaryLemmas.Slice.CircleFlip
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Tests for slices and the Wirthmüller map
-/

namespace ComplementaryLemmas.SliceSanity

open Subgroup SliceExample Gauge.HalfTwistTorus Set Filter
open scoped Manifold ContDiff Topology

/-- The slice `l ↦ exp(i l)` of the trivial subgroup of the circle. -/
noncomputable def circleSlice : Slice circleTangent where
  s := arc 1
  contMDiffOn_s := (contMDiff_arc 1).contMDiffOn
  s_zero := arc_zero 1
  proj_mfderiv l := (imaginaryPart_mfderiv_arc 1 l).trans (one_mul (M := ℝ) l)
  s_conj h l _ := by
    rw [Subgroup.mem_bot.1 h.2, one_mul, inv_one, mul_one]
    rfl
  s_neg l _ := arc_neg 1 l
  injective l l' h h' hl hl' e := by
    rw [Subsingleton.elim h' h] at e
    exact ⟨arc_injective abs_one hl hl' (mul_right_cancel e), Subsingleton.elim h h'⟩
  immersion l hl v v' e := mul_left_cancel₀ (M₀ := ℝ) one_ne_zero
    (((imaginaryPart_mfderivWithin_arc (c := 1) hl v).symm.trans e).trans
      (imaginaryPart_mfderivWithin_arc hl v'))
  isOpen_tube := isOpen_arc_tube abs_one

/-- A slice of the circle runs through the upper half circle. So the mirror image `exp(-i l)` is
no slice, although it embeds the disc in the same way. -/
theorem im_pos : ∀ (S : Slice circleTangent) (l : ℝ), 0 < l → l ≤ 1 → 0 < (S.s l : ℂ).im := by
  intro S l hl hl'
  have hne : ∀ x, 0 < x → x ≤ 1 → (S.s x : ℂ).im ≠ 0 := fun x hx hx' h => by
    have hn : ‖x‖ ≤ 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx]
    have e : S.s x = S.s (-x) := by
      rw [S.s_neg x hn]
      refine Circle.ext ?_
      rw [Circle.coe_inv_eq_conj, Complex.conj_eq_iff_im.2 h]
    have := (S.injective x (-x) 1 1 hn ((norm_neg x).trans_le hn) (congrArg (· * 1) e)).1
    linarith
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) S.s 0 :=
    (S.contMDiffOn_s.contMDiffAt (Metric.closedBall_mem_nhds 0 one_pos)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun y => (S.s y : ℂ).im) 1 0 :=
    ((hasFDerivAt_im S.s_zero hs).hasDerivAt).congr_deriv (S.proj_mfderiv (1 : ℝ))
  obtain ⟨x, hx, hxl, hx0⟩ : ∃ x, 0 < x ∧ x < l ∧ 0 < (S.s x : ℂ).im := by
    have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.symm ▸ one_pos)
      (by rw [S.s_zero]; rfl)
    obtain ⟨x, hx⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hl)).exists
    refine ⟨x, hx.2.1, hx.2.2, ?_⟩
    have := hx.1
    rwa [sub_zero, sign_pos hx.2.1, sign_eq_one_iff] at this
  by_contra hneg
  have hc : ContinuousOn (fun y => (S.s y : ℂ).im) (Icc x l) :=
    (Complex.continuous_im.comp contMDiff_coe_circle.continuous).comp_continuousOn
      (S.contMDiffOn_s.continuousOn.mono fun y hy => by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos (hx.trans_le hy.1)]
        exact hy.2.trans hl')
  obtain ⟨y, hy, h0⟩ := intermediate_value_Icc' hxl.le hc ⟨not_lt.1 hneg, hx0.le⟩
  exact hne y (hx.trans_le hy.1) (hy.2.trans hl') h0

/-- A slice of the circle is symmetric about the real axis. -/
theorem re_neg (S : Slice circleTangent) {l : ℝ} (hl : ‖l‖ ≤ 1) :
    (S.s (-l) : ℂ).re = (S.s l : ℂ).re := by
  rw [S.s_neg l hl, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- The slice `l ↦` rotation by `l / 4` of a full turn, of a subgroup `H` of reflections and the
identity in the isometry group of the circle. -/
noncomputable def flipSlice {H : Subgroup CircleFlip} (hH : ∀ h ∈ H, h.turn = 0) :
    Slice (discreteTangent hH) where
  s := turnBy
  contMDiffOn_s := contMDiff_turnBy.contMDiffOn
  s_zero := turnBy_zero
  proj_mfderiv := coordinate_mfderiv_turnBy 0
  s_conj h l _ := turnBy_conj (hH h h.2) l
  s_neg l _ := turnBy_neg l
  injective _ _ h h' hl hl' e :=
    (turnBy_mul_injective (hH h h.2) (hH h' h'.2) hl hl' e).imp id Subtype.ext
  immersion l hl v v' e := ((mfderivWithin_turnBy_inv_mul l hl v).symm.trans e).trans
    (mfderivWithin_turnBy_inv_mul l hl v')
  isOpen_tube := isOpen_turnBy_tube H

/-- The slice of a subgroup of index two: the tangent representation is zero. -/
noncomputable def rotationsSlice : Slice rotationsTangent where
  s _ := 1
  contMDiffOn_s := contMDiffOn_const
  s_zero := rfl
  proj_mfderiv _ := Subsingleton.elim _ _
  s_conj h _ _ := by simp
  s_neg _ _ := inv_one.symm
  injective l l' h h' _ _ e := ⟨Subsingleton.elim _ _, Subtype.ext (by simpa using e)⟩
  immersion _ _ _ _ _ := Subsingleton.elim (α := E₀) _ _
  isOpen_tube := by
    convert (isOpen_discrete {(1 : ℤˣ)}).preimage continuous_sign using 1
    ext g
    exact ⟨fun ⟨q, _, e⟩ => by rw [e, one_mul]; exact q.2.2,
      fun hg => ⟨(0, ⟨g, hg⟩), by simp, (one_mul g).symm⟩⟩

section Wirthmuller

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace M G]
  [LieGroup I ∞ G] {H : Subgroup G} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {ρL : H →* (L ≃ₗᵢ[ℝ] L)} {T : TangentRepresentation I ρL} {A : Type} [TopologicalSpace A]
  [MulAction H A] {a₀ : A}

/-- The value of the Wirthmüller map on the tube. -/
theorem wirthmuller_tube (S : Slice T) (ha : ∀ h : H, h • a₀ = a₀) {l : L} (hl : ‖l‖ < 1) (h : H)
    (a : A) : S.wirthmuller ha (Quot.mk _ (S.s l * h, a)) =
      Quotient.mk _ (h • a, (((1 - ‖l‖)⁻¹ • l : L) : OnePoint L)) := by
  classical
  have hp : ∃ q : L × H, ‖q.1‖ < 1 ∧ S.s l * h = S.s q.1 * q.2 := ⟨(l, h), hl, rfl⟩
  obtain ⟨e₁, e₂⟩ := S.injective _ _ _ _ hp.choose_spec.1.le hl.le hp.choose_spec.2.symm
  refine (dif_pos hp).trans ?_
  rw [e₁, e₂]

/-- Outside the tube the value of the Wirthmüller map is the base point. -/
theorem wirthmuller_not_tube (S : Slice T) (ha : ∀ h : H, h • a₀ = a₀) {g : G}
    (hg : ¬∃ q : L × H, ‖q.1‖ < 1 ∧ g = S.s q.1 * q.2) (a : A) :
    S.wirthmuller ha (Quot.mk _ (g, a)) = Quotient.mk _ (a₀, .infty) := by
  classical
  exact dif_neg hg

/-- On the summand of the coset `eH` the Wirthmüller map is the inclusion at the origin. -/
theorem wirthmuller_coe (S : Slice T) (ha : ∀ h : H, h • a₀ = a₀) (h : H) (a : A) :
    S.wirthmuller ha (Quot.mk _ ((h : G), a)) = Quotient.mk _ (h • a, ((0 : L) : OnePoint L)) := by
  have := wirthmuller_tube S ha (l := 0) (by simp) h a
  rwa [S.s_zero, one_mul, smul_zero] at this

/-- The Wirthmüller map is a map of `H`-spaces, for the diagonal action on `A ∧ S^L`. -/
theorem wirthmuller_mul_left (S : Slice T) (ha : ∀ h : H, h • a₀ = a₀) {l : L} (hl : ‖l‖ < 1)
    (k h : H) (a : A) : S.wirthmuller ha (Quot.mk _ (k * (S.s l * h), a)) =
      Quotient.mk _ (k • h • a, ((ρL k ((1 - ‖l‖)⁻¹ • l) : L) : OnePoint L)) := by
  have e : (k : G) * (S.s l * h) = S.s (ρL k l) * (k * h : H) := by
    rw [S.s_conj k l hl.le, Subgroup.coe_mul]
    group
  rw [e, wirthmuller_tube S ha ((ρL k).norm_map l ▸ hl), LinearIsometryEquiv.norm_map, mul_smul,
    map_smul]

/-- If the tangent representation is zero, the Wirthmüller map is the projection of `G ⋉_H A` onto
the summand of the coset `eH`. -/
theorem wirthmuller_of_subsingleton [Subsingleton L] (S : Slice T) (ha : ∀ h : H, h • a₀ = a₀)
    {g : G} (hg : g ∉ H) (a : A) :
    S.wirthmuller ha (Quot.mk _ (g, a)) = Quotient.mk _ (a₀, .infty) := by
  refine wirthmuller_not_tube S ha ?_ a
  rintro ⟨q, -, rfl⟩
  rw [Subsingleton.elim q.1 0, S.s_zero, one_mul] at hg
  exact hg q.2.2

end Wirthmuller

/-- For the trivial subgroup of the isometries of the circle, `[1, a]` goes to `a ∧ 0`. -/
theorem wirthmuller_flip_one :
    ∀ (S : Slice (discreteTangent turn_eq_zero_of_mem_bot)) (a : CircleFlip),
      S.wirthmuller bot_smul_one (Quot.mk _ (1, a)) = Quotient.mk _ (a, ((0 : ℝ) : OnePoint ℝ)) :=
  fun S a => (wirthmuller_coe S bot_smul_one 1 a).trans (by rw [one_smul])

/-- On the circle, `[exp(i/2), a]` goes to `a ∧ 1`. -/
theorem wirthmuller_circle {A : Type} [TopologicalSpace A] [MulAction (⊥ : Subgroup Circle) A]
    {a₀ : A} (ha : ∀ h : (⊥ : Subgroup Circle), h • a₀ = a₀) (a : A) :
    circleSlice.wirthmuller ha (Quot.mk _ (Circle.exp (1 / 2), a)) =
      Quotient.mk _ (a, ((1 : ℝ) : OnePoint ℝ)) := by
  have h := wirthmuller_tube circleSlice ha (l := 1 / 2) (by norm_num) 1 a
  have e : circleSlice.s (1 / 2) * ((1 : (⊥ : Subgroup Circle)) : Circle) = Circle.exp (1 / 2) := by
    rw [OneMemClass.coe_one, mul_one]
    exact congrArg Circle.exp (one_mul _)
  rw [e, one_smul] at h
  rw [h, Real.norm_of_nonneg (by norm_num)]
  norm_num

end ComplementaryLemmas.SliceSanity
