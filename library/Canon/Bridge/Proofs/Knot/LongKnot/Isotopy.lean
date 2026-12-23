/-
Isotopy of long knots, and the long knots of one knot in two charts.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tie.Invariance

/-!
# Isotopy of long knots

Two long knots are isotopic when a smooth family of long knots of one radius joins them. Ties of
isotopic long knots have one type, and a family of long knots in the unit ball may be chosen as
soon as both ends are in it. The long knots of one knot in two charts at one parameter are isotopic.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.Tie

/-- A family of long knots of radius `R` from `ℓ` to `ℓ'`. -/
def IsLongIsotopicWithin (R : ℝ) (ℓ ℓ' : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ ∞ (uncurry L) ∧ (∀ u, IsLongKnot R (L u)) ∧ L 0 = ℓ ∧ L 1 = ℓ'

/-- Long knots joined by a family of long knots of some radius. -/
def IsLongIsotopic (ℓ ℓ' : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ R, IsLongIsotopicWithin R ℓ ℓ'

variable {R R' r : ℝ} {ℓ ℓ' ℓ'' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A long knot is one of every larger radius. -/
lemma IsLongKnot.mono (h : IsLongKnot R ℓ) (hR : R ≤ R') : IsLongKnot R' ℓ where
  smooth := h.smooth
  deriv_ne_zero := h.deriv_ne_zero
  injective := h.injective
  radius_pos := h.radius_pos.trans_le hR
  eq_axis s hs := h.eq_axis s (hR.trans hs)
  norm_lt s hs := by
    rcases lt_or_ge |s| R with h' | h'
    · exact (h.norm_lt s h').trans_le hR
    · rwa [h.eq_axis s h', norm_axis]

/-- A long knot scaled about the origin is a long knot of the scaled radius. -/
lemma IsLongKnot.scale (h : IsLongKnot R ℓ) (hr : 0 < r) :
    IsLongKnot (r * R) fun s => r • ℓ (s / r) where
  smooth := (h.smooth.comp (contDiff_id.div_const r)).const_smul r
  deriv_ne_zero s := by
    have h1 : HasDerivAt (fun s => ℓ (s / r)) ((1 / r) • deriv ℓ (s / r)) s := by
      simpa [Function.comp_def] using (h.smooth.differentiable (by simp) (s / r)).hasDerivAt.scomp
        s ((hasDerivAt_id' s).div_const r)
    rw [(h1.fun_const_smul r).deriv, smul_smul, mul_one_div_cancel hr.ne', one_smul]
    exact h.deriv_ne_zero _
  injective a b e := by
    have := h.injective (smul_right_injective _ hr.ne' e)
    field_simp at this
    exact this
  radius_pos := mul_pos hr h.radius_pos
  eq_axis s hs := by
    rw [h.eq_axis _ (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith), smul_axis,
      mul_div_cancel₀ _ hr.ne']
  norm_lt s hs := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left
      (h.norm_lt _ (by rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]; linarith)) hr

namespace IsLongIsotopicWithin

/-- A long knot is isotopic to itself. -/
theorem refl (h : IsLongKnot R ℓ) : IsLongIsotopicWithin R ℓ ℓ :=
  ⟨fun _ => ℓ, h.smooth.comp contDiff_snd, fun _ => h, rfl, rfl⟩

/-- The family run backwards. -/
theorem symm (h : IsLongIsotopicWithin R ℓ ℓ') : IsLongIsotopicWithin R ℓ' ℓ := by
  obtain ⟨L, hL, hlong, h0, h1⟩ := h
  exact ⟨fun u => L (1 - u),
    hL.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd),
    fun u => hlong _, by simp [h1], by simp [h0]⟩

/-- Two families run one after the other. -/
theorem trans (h : IsLongIsotopicWithin R ℓ ℓ') (h' : IsLongIsotopicWithin R ℓ' ℓ'') :
    IsLongIsotopicWithin R ℓ ℓ'' := by
  obtain ⟨A, hA, hAl, hA0, hA1⟩ := h
  obtain ⟨B, hB, hBl, hB0, hB1⟩ := h'
  set L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    if u < 1 / 2 then A (smoothTransition (3 * u)) else B (smoothTransition (3 * u - 2)) with hL
  refine ⟨L, contDiff_iff_contDiffAt.2 fun p => ?_, fun u => ?_, ?_, ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · have hev : uncurry L =ᶠ[𝓝 p] fun q => A (smoothTransition (3 * q.1)) q.2 := by
        filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds hp)] with q hq
        have hq : q.1 < 2 / 3 := hq
        simp only [uncurry, hL]
        split_ifs with h2
        · rfl
        · rw [smoothTransition.one_of_one_le (x := 3 * q.1) (by linarith), hA1, ← hB0,
            smoothTransition.zero_of_nonpos (x := 3 * q.1 - 2) (by linarith)]
      exact (hA.comp ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
        contDiff_snd)).contDiffAt.congr_of_eventuallyEq hev
    · have hev : uncurry L =ᶠ[𝓝 p] fun q => B (smoothTransition (3 * q.1 - 2)) q.2 := by
        filter_upwards [continuous_fst.continuousAt
          (Ioi_mem_nhds (show (1 / 2 : ℝ) < p.1 by linarith))] with q hq
        have hq : (1 / 2 : ℝ) < q.1 := hq
        simp only [uncurry, hL, if_neg hq.not_gt]
      exact (hB.comp ((smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          contDiff_snd)).contDiffAt.congr_of_eventuallyEq hev
  · simp only [hL]
    split_ifs
    exacts [hAl _, hBl _]
  · simp [hL, hA0]
  · norm_num [hL, hB1]

/-- A family of one radius is one of every larger radius. -/
theorem mono (h : IsLongIsotopicWithin R ℓ ℓ') (hR : R ≤ R') :
    IsLongIsotopicWithin R' ℓ ℓ' :=
  let ⟨L, hL, hlong, h0, h1⟩ := h
  ⟨L, hL, fun u => (hlong u).mono hR, h0, h1⟩

/-- The scaled family. -/
theorem scale (h : IsLongIsotopicWithin R ℓ ℓ') (hr : 0 < r) :
    IsLongIsotopicWithin (r * R) (fun s => r • ℓ (s / r)) fun s => r • ℓ' (s / r) := by
  obtain ⟨L, hL, hlong, rfl, rfl⟩ := h
  exact ⟨fun u s => r • L u (s / r),
    (hL.comp (contDiff_fst.prodMk (contDiff_snd.div_const r))).const_smul r,
    fun u => (hlong u).scale hr, rfl, rfl⟩

end IsLongIsotopicWithin

/-- A long knot is isotopic inside its radius to each of its contractions. -/
theorem IsLongKnot.isLongIsotopicWithin_scale (h : IsLongKnot R ℓ) (hr : 0 < r) (hr1 : r ≤ 1) :
    IsLongIsotopicWithin R ℓ fun s => r • ℓ (s / r) := by
  set σ : ℝ → ℝ := fun u => 1 + smoothTransition u * (r - 1) with hσ
  have hσr : ∀ u, r ≤ σ u ∧ σ u ≤ 1 := fun u => by
    have h0 := smoothTransition.nonneg u
    have h1 := smoothTransition.le_one u
    constructor <;> simp only [hσ] <;> nlinarith
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)
  refine ⟨fun u s => σ u • ℓ (s / σ u), (hσs.comp contDiff_fst).smul (h.smooth.comp
    (contDiff_snd.div (hσs.comp contDiff_fst) fun p => (hr.trans_le (hσr p.1).1).ne')),
    fun u => (h.scale (hr.trans_le (hσr u).1)).mono
      (mul_le_of_le_one_left h.radius_pos.le (hσr u).2), ?_, ?_⟩
  · simp [hσ, smoothTransition.zero]
  · simp [hσ, smoothTransition.one]

namespace IsLongIsotopic

/-- A long knot is isotopic to itself. -/
theorem refl (h : IsLongKnot R ℓ) : IsLongIsotopic ℓ ℓ := ⟨R, .refl h⟩

/-- The relation is symmetric. -/
theorem symm (h : IsLongIsotopic ℓ ℓ') : IsLongIsotopic ℓ' ℓ :=
  let ⟨R, hR⟩ := h
  ⟨R, hR.symm⟩

/-- The relation is transitive. -/
theorem trans (h : IsLongIsotopic ℓ ℓ') (h' : IsLongIsotopic ℓ' ℓ'') : IsLongIsotopic ℓ ℓ'' :=
  let ⟨R₁, h₁⟩ := h
  let ⟨R₂, h₂⟩ := h'
  ⟨max R₁ R₂, (h₁.mono (le_max_left _ _)).trans (h₂.mono (le_max_right _ _))⟩

/-- A smooth family of regular injective curves that are the axis outside a window gives an
isotopy of long knots. -/
theorem of_family {L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hL : ContDiff ℝ ∞ (uncurry L)) {R₀ : ℝ}
    (heq : ∀ u s, R₀ ≤ |s| → L u s = axis s)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (L u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (L u)) : IsLongIsotopic (L 0) (L 1) := by
  obtain ⟨R, -, hR⟩ := exists_radius hL heq hd hinj
  refine ⟨R, fun u => L (smoothTransition u), hL.comp
    ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun u => hR _ ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩, ?_, ?_⟩
  · simp [smoothTransition.zero]
  · simp [smoothTransition.one]

/-- The ends are long knots. -/
theorem exists_isLongKnot (h : IsLongIsotopic ℓ ℓ') :
    ∃ R, IsLongKnot R ℓ ∧ IsLongKnot R ℓ' :=
  let ⟨R, _, _, hlong, h0, h1⟩ := h
  ⟨R, h0 ▸ hlong 0, h1 ▸ hlong 1⟩

/-- If both ends have a radius, then so has a whole family joining them. -/
theorem within {ρ : ℝ} (h : IsLongIsotopic ℓ ℓ') (h₀ : IsLongKnot ρ ℓ) (h₁ : IsLongKnot ρ ℓ') :
    IsLongIsotopicWithin ρ ℓ ℓ' := by
  obtain ⟨R, L, hL, hlong, hL0, hL1⟩ := id h
  have hR := (hlong 0).radius_pos
  set r := min 1 (ρ / R) with hr_def
  have hr : 0 < r := lt_min one_pos (div_pos h₀.radius_pos hR)
  have hrR : r * R ≤ ρ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans_eq (div_mul_cancel₀ _ hR.ne')
  have hs : IsLongIsotopicWithin R ℓ ℓ' := ⟨L, hL, hlong, hL0, hL1⟩
  exact ((h₀.isLongIsotopicWithin_scale hr (min_le_left _ _)).trans
    ((hs.scale hr).mono hrR)).trans (h₁.isLongIsotopicWithin_scale hr (min_le_left _ _)).symm

/-- Ties of isotopic long knots have one type. -/
theorem type_eq {K M M' : Knot} {χ : AmbientIsotopy} {t₀ : ℝ} (h : IsLongIsotopic ℓ ℓ')
    (hM : IsTie K χ t₀ ℓ M) (hM' : IsTie K χ t₀ ℓ' M') : M.type = M'.type := by
  obtain ⟨R, L, hL, hlong, rfl, rfl⟩ := h
  exact type_eq_of_longKnot_family hL (fun u => (hlong u).eq_axis) (fun u _ => hlong u) hM hM'

end IsLongIsotopic

/-- A family of diffeomorphisms fixing the origin and a segment of the axis moves an inverted
curve through long knots. -/
theorem isLongIsotopic_of_inversion_family {Φ Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (hΨ : ∀ u, Differentiable ℝ (Ψ u))
    (hinv : ∀ u x, Ψ u (Φ u x) = x) (hzero : ∀ u, Φ u 0 = 0) {W : ℝ} (hW : 0 < W)
    (hfix : ∀ u, ∀ s, |s| ≤ W → Φ u (axis s) = axis s) (hℓ : IsLongKnot R ℓ)
    (h0 : ∀ s, ℓ s ≠ 0) :
    IsLongIsotopic (fun s => inversion (Φ 0 (inversion (ℓ s))))
      fun s => inversion (Φ 1 (inversion (ℓ s))) := by
  have hne : ∀ u s, Φ u (inversion (ℓ s)) ≠ 0 := fun u s e => inversion_ne_zero (h0 s) <| by
    have h := hinv u 0
    rw [hzero] at h
    rw [← hinv u (inversion (ℓ s)), e, h]
  have hz : ContDiff ℝ ∞ fun s => inversion (ℓ s) := contDiff_iff_contDiffAt.2 fun s =>
    (contDiffAt_inversion (h0 s)).comp s hℓ.smooth.contDiffAt
  refine IsLongIsotopic.of_family (R₀ := max R W⁻¹)
    (L := fun u s => inversion (Φ u (inversion (ℓ s)))) (contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp (g := inversion) (f := fun p : ℝ × ℝ => Φ p.1 (inversion (ℓ p.2))) p
        (contDiffAt_inversion (hne _ _))
        (hΦ.comp (contDiff_fst.prodMk (hz.comp contDiff_snd))).contDiffAt)
    (fun u s hs => ?_) (fun u _ s => ?_) (fun u _ a b e => ?_)
  · have hsW : |-s⁻¹| ≤ W := by
      rw [abs_neg, abs_inv]
      exact inv_le_of_inv_le₀ hW ((le_max_right _ _).trans hs)
    rw [hℓ.eq_axis s ((le_max_left _ _).trans hs), inversion_axis, hfix u _ hsW, inversion_axis,
      inv_neg, inv_inv, neg_neg]
  · have hΦu : ContDiff ℝ ∞ (Φ u) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    exact deriv_inversion_comp_ne_zero
      ((hΦu.differentiable (by simp) _).comp s (hz.differentiable (by simp) s)) (hne u s)
      (deriv_comp_ne_zero (hz.differentiable (by simp) s) (hΦu.differentiable (by simp) _)
        (hΨ u _) (Eventually.of_forall fun y => hinv u _)
        (deriv_inversion_comp_ne_zero (hℓ.smooth.differentiable (by simp) s) (h0 s)
          (hℓ.deriv_ne_zero s)))
  · have h1 := congrArg inversion e
    simp only [inversion_inversion] at h1
    have h2 := congrArg (Ψ u) h1
    rw [hinv, hinv] at h2
    exact hℓ.injective (by simpa [inversion_inversion] using congrArg inversion h2)

/-- The long knots of one knot in two charts at one parameter are isotopic. -/
theorem isLongIsotopic_longFun_of_chart {K : Knot} {χ χ' : AmbientIsotopy} {t₀ W W' : ℝ}
    {φ : ℝ → ℝ} (hc : IsClear K χ t₀ W) (hc' : IsClear K χ' t₀ W') (hφ : IsTurn R φ) :
    IsLongIsotopic (longFun K χ t₀ φ) (longFun K χ' t₀ φ) := by
  have hV : 0 < min W W' := lt_min hc.pos hc'.pos
  obtain ⟨Θ, Θ', A, hΘ, hΘ', hinv, hΘ0, hfix, hsm, hzero, hdet, hA1⟩ :=
    exists_overlap (hc.mono hV (min_le_left _ _)) (hc'.mono hV (min_le_right _ _))
  obtain ⟨γ, hγ, hγu, hγfix, hγ0, hγ1⟩ := exists_path_fixing_axis hdet hA1
  obtain ⟨R', hlong⟩ := exists_isLongKnot_longFun hc hφ
  have h0 : ∀ s, longFun K χ t₀ φ s ≠ 0 := fun s => inversion_ne_zero (pullback_ne_zero hc hφ s)
  have hγi : ∀ u (y : EuclideanSpace ℝ (Fin 3)),
      (Ring.inverse (γ u) : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) (γ u y) = y := fun u y => by
    simpa using congrArg
      (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => f y)
      (Ring.inverse_mul_cancel _ (hγu u))
  have h₁ := isLongIsotopic_of_inversion_family (Φ := fun u x => γ u x)
    ((hγ.comp contDiff_fst).clm_apply contDiff_snd) (fun u => (Ring.inverse (γ u)).differentiable)
    hγi (fun u => map_zero _) hV (fun u s _ => hγfix u s) hlong h0
  have h₂ := isLongIsotopic_of_inversion_family (Φ := fun u => Θ (smoothTransition u))
    (Ψ := fun u => Θ' (smoothTransition u))
    (hΘ.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    (fun u => (hΘ'.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (fun u x => hinv _ x) (fun u => hΘ0 _) hV (fun u s hs => hfix _ _ <| by
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg u)]
      exact (mul_le_of_le_one_left (abs_nonneg s) (smoothTransition.le_one u)).trans hs) hlong h0
  have e₀ : (fun s => inversion (γ 0 (inversion (longFun K χ t₀ φ s)))) = longFun K χ t₀ φ :=
    funext fun s => by simp [hγ0, inversion_inversion]
  have e₁ : (fun s => inversion (Θ (smoothTransition 0) (inversion (longFun K χ t₀ φ s)))) =
      fun s => inversion (γ 1 (inversion (longFun K χ t₀ φ s))) :=
    funext fun s => by simp [smoothTransition.zero, hzero, hγ1]
  have e₂ : (fun s => inversion (Θ (smoothTransition 1) (inversion (longFun K χ t₀ φ s)))) =
      longFun K χ' t₀ φ := funext fun s => by
    simp only [smoothTransition.one, longFun, inversion_inversion]
    have := hsm 1 (χ.invFun 1 (K.curve (t₀ + φ s)))
    simp only [one_smul, χ.right_inv] at this
    rw [this]
  rw [e₀] at h₁
  rw [e₁, e₂] at h₂
  exact h₁.trans h₂

end Canon.Tie
