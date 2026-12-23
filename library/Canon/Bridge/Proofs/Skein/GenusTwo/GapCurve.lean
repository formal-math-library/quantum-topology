/-
The curve between neighbouring holes of the standard surface and its meridian disc.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.OvalDisc

/-!
# The curve between two neighbouring holes

The vertical plane through the centres of the holes cuts the standard surface, between two
neighbouring holes, in a closed curve. The plane is a plane of symmetry, so the normal lines of
the collar at its points stay in it, and the part of the handlebody in it between the holes is a
meridian disc of the curve.

## Main definitions

* `Canon.StandardSurface.gapSet`: the points of the curve.

## Main results

* `Canon.StandardSurface.exists_gapCurve`: the curve and its meridian disc;
* `Canon.StandardSurface.exists_gapStretch`: the profile over the gap, by the cosine.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Closure (cn sn)

variable {g k : ℕ}

variable (g) in
/-- The points of the surface over the axis between two neighbouring holes. -/
def gapSet (k : ℕ) : Set (Surface g) :=
  {p | incl p 1 = 0 ∧ incl p 0 ∈ Icc (holeAbscissa k + 1) (holeAbscissa k + 2)}

/-- The abscissa over the gap by the cosine. -/
private def gapX (k : ℕ) (a : ℝ) : ℝ := holeAbscissa k + 3 / 2 + a / 2

/-- The squared stretch of the height over the gap. -/
private def gapSq (k : ℕ) (a : ℝ) : ℝ :=
  collarRatio ((gapX k a - holeAbscissa k) ^ 2 - 1) *
    collarRatio ((gapX k a - (holeAbscissa k + 3)) ^ 2 - 1) *
      ((gapX k a - holeAbscissa k + 1) * (holeAbscissa k + 4 - gapX k a)) / (4 * edge)

/-- The stretch of the height over the gap. -/
private def gapStretch (k : ℕ) (a : ℝ) : ℝ := √(gapSq k a)

private theorem gapSq_pos {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : 0 < gapSq k a := by
  obtain ⟨-, hK, -⟩ := collarRatio_spec
  have h1 : 0 < gapX k a - holeAbscissa k + 1 := by simp only [gapX]; linarith [ha.1]
  have h2 : 0 < holeAbscissa k + 4 - gapX k a := by simp only [gapX]; linarith [ha.2]
  unfold gapSq
  exact div_pos (mul_pos (mul_pos (hK _) (hK _)) (mul_pos h1 h2)) (by linarith [edge_pos])

private theorem contDiffAt_gapStretch {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (gapStretch k) a := by
  obtain ⟨hK, -, -⟩ := collarRatio_spec
  have hx : ContDiff ℝ ∞ (gapX k) := contDiff_const.add (contDiff_id.div_const 2)
  refine ContDiffAt.sqrt ?_ (gapSq_pos ha).ne'
  exact ((((hK.comp (((hx.sub contDiff_const).pow 2).sub contDiff_const)).mul
    (hK.comp (((hx.sub contDiff_const).pow 2).sub contDiff_const))).mul
      (((hx.sub contDiff_const).add contDiff_const).mul
        (contDiff_const.sub hx))).div_const _).contDiffAt

/-- The profile over the gap. -/
private theorem profile_gap (hk : k + 1 < g) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    profile g !₂[gapX k a, 0, 0] = (1 - a ^ 2) * gapStretch k a ^ 2 := by
  set x := gapX k a with hx
  set q : Space := !₂[x, 0, 0]
  set f₁ := (x - holeAbscissa k) ^ 2 - 1 with hf₁
  set f₂ := (x - (holeAbscissa k + 3)) ^ 2 - 1 with hf₂
  have hx1 : holeAbscissa k + 1 ≤ x := by simp only [hx, gapX]; linarith [ha.1]
  have hx2 : x ≤ holeAbscissa k + 2 := by simp only [hx, gapX]; linarith [ha.2]
  have e1 : factor g (some ⟨k, k.lt_succ_self.trans hk⟩) q = f₁ := by
    simp [factor, q, hf₁, holeAbscissa]
  have e2 : factor g (some ⟨k + 1, hk⟩) q = f₂ := by
    simp [factor, q, hf₂, holeAbscissa]; ring
  have hfar : ∀ l : Option (Fin g), l ≠ some ⟨k, k.lt_succ_self.trans hk⟩ →
      l ≠ some ⟨k + 1, hk⟩ → 1 / 2 ≤ factor g l q := fun l h1 h2 => by
    match l with
    | none =>
      have hk' : (k : ℝ) + 2 ≤ g := by exact_mod_cast hk
      simp only [holeAbscissa] at hx1 hx2
      simp [factor, q]
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    | some ⟨l, hl⟩ =>
      have hne1 : l ≠ k := fun e => h1 (by simp [e])
      have hne2 : l ≠ k + 1 := fun e => h2 (by simp [e])
      simp only [holeAbscissa] at hx1 hx2
      simp [factor, q]
      rcases Nat.lt_or_ge l k with h | h
      · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
        nlinarith
      · have : (k : ℝ) + 2 ≤ l := by exact_mod_cast (by omega : k + 2 ≤ l)
        nlinarith
  have hmul : profile g q = (edge - bump (1 - 2 * f₁)) * (edge - bump (1 - 2 * f₂)) / edge := by
    have hne := edge_pos.ne'
    rcases lt_or_ge f₁ (1 / 2) with h | h
    · rw [profile_eq_of_factor_lt (e1 ▸ h), e1, bump_of_nonpos (t := 1 - 2 * f₂) (by
        linarith [e2 ▸ half_le_factor (l := some ⟨k + 1, hk⟩) (e1 ▸ h) (by simp)])]
      field_simp
      ring
    · rw [bump_of_nonpos (t := 1 - 2 * f₁) (by linarith)]
      rcases lt_or_ge f₂ (1 / 2) with h' | h'
      · rw [profile_eq_of_factor_lt (e2 ▸ h'), e2]
        field_simp
        ring
      · rw [profile_eq_edge fun l => ?_, bump_of_nonpos (t := 1 - 2 * f₂) (by linarith)]
        · field_simp
          ring
        · rcases eq_or_ne l (some ⟨k, k.lt_succ_self.trans hk⟩) with rfl | h1
          · rw [e1]; exact h
          rcases eq_or_ne l (some ⟨k + 1, hk⟩) with rfl | h2
          · rw [e2]; exact h'
          exact hfar l h1 h2
  obtain ⟨-, -, hKt⟩ := collarRatio_spec
  rw [hmul, gapStretch, Real.sq_sqrt (gapSq_pos ha).le, ← hKt f₁, ← hKt f₂, gapSq, ← hx, ← hf₁,
    ← hf₂]
  have := edge_pos.ne'
  field_simp
  simp only [hf₁, hf₂, hx, gapX]
  ring

/-- Over the gap the square root of the profile is the sine times a positive stretch. -/
theorem exists_gapStretch (hk : k + 1 < g) : ∃ Φ : ℝ → ℝ,
    (∀ a ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ Φ a ∧ 0 < Φ a) ∧
      ∀ a ∈ Icc (-1 : ℝ) 1,
        profile g !₂[holeAbscissa k + 3 / 2 + a / 2, 0, 0] = (1 - a ^ 2) * Φ a ^ 2 :=
  ⟨gapStretch k, fun _ ha => ⟨contDiffAt_gapStretch ha, Real.sqrt_pos.2 (gapSq_pos ha)⟩,
    fun _ ha => profile_gap hk ha⟩

/-- The point of the gap over a point of the closed disc. -/
private def gapFill (k : ℕ) (v : UprightPlane) : Space :=
  !₂[gapX k (v 0), 0, v 1 * gapStretch k (v 0)]

private theorem rounded_gapFill (hk : k + 1 < g) {v : UprightPlane} (hv : ‖v‖ ≤ 1) :
    rounded g (gapFill k v) = (1 - ‖v‖ ^ 2) * gapStretch k (v 0) ^ 2 := by
  have ha : v 0 ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 (abs_le.1 ((abs_apply_le_norm v 0).trans hv))
  rw [rounded, profile_congr (q' := !₂[gapX k (v 0), 0, 0]) (by simp [gapFill])
    (by simp [gapFill]), profile_gap hk ha, norm_sq_plane]
  simp [gapFill]
  ring

/-- A point of the plane in the closed rounded region over the gap is a filled point. -/
private theorem exists_gapFill_eq (hk : k + 1 < g) {q : Space} (hy : q 1 = 0)
    (hx : q 0 ∈ Icc (holeAbscissa k + 1) (holeAbscissa k + 2)) (hq : 0 ≤ rounded g q) :
    ∃ v : UprightPlane, ‖v‖ ≤ 1 ∧ gapFill k v = q := by
  set a := 2 * (q 0 - holeAbscissa k - 3 / 2) with ha
  have hax : gapX k a = q 0 := by simp only [gapX, ha]; ring
  have ha1 : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hS : 0 < gapStretch k a := Real.sqrt_pos.2 (gapSq_pos ha1)
  refine ⟨!₂[a, q 2 / gapStretch k a], ?_, ?_⟩
  · refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_sq_plane]
    rw [rounded, profile_congr (q' := !₂[gapX k a, 0, 0]) (by simp [hax]) (by simp [hy]),
      profile_gap hk ha1] at hq
    simp [div_pow]
    rw [← le_sub_iff_add_le', div_le_iff₀ (pow_pos hS 2)]
    linarith
  · ext i
    fin_cases i <;> simp [gapFill, hax, hy, hS.ne']

/-- The reflection in the plane of the axis. -/
private def reflect : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

private theorem reflect_apply (x : Space) : reflect x = !₂[x 0, -x 1, x 2] := by
  ext i; fin_cases i <;> simp [reflect, two_mul]

/-- The reflection keeps the rounded profile. -/
private theorem rounded_reflect (g : ℕ) (q : Space) :
    rounded g (reflect q) = rounded g q := by
  simp only [rounded, profile, reflect_apply]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  cases l <;> simp [factor]

/-- The gradient commutes with the reflection. -/
private theorem gradient_reflect (q : Space) :
    StandardCollar.gradient g (reflect q) = reflect (StandardCollar.gradient g q) := by
  have hd := fderiv_comp q ((contDiff_rounded g).differentiable (by simp) (reflect q))
    reflect.differentiableAt
  rw [show rounded g ∘ reflect = rounded g from funext (rounded_reflect g), reflect.fderiv] at hd
  have key : ∀ l : Fin 3, fderiv ℝ (rounded g) q (reflect (EuclideanSpace.single l 1)) =
      fderiv ℝ (rounded g) (reflect q) (EuclideanSpace.single l 1) := fun l => by
    rw [hd, ContinuousLinearMap.comp_apply]
    congr 1
    rw [reflect_apply, reflect_apply]
    ext i; fin_cases i <;> simp
  have hs : ∀ l : Fin 3, reflect (EuclideanSpace.single l 1) =
      (if l = 1 then -1 else 1 : ℝ) • EuclideanSpace.single l 1 := fun l => by
    rw [reflect_apply]
    ext i; fin_cases l <;> fin_cases i <;> simp
  ext l
  have := key l
  rw [hs, map_smul, smul_eq_mul] at this
  rw [reflect_apply (StandardCollar.gradient g q)]
  fin_cases l <;> simp [StandardCollar.gradient] at this ⊢ <;> linarith

/-- On the plane of the axis the gradient is in the plane. -/
theorem gradient_one_of_axis {q : Space} (hq : q 1 = 0) :
    StandardCollar.gradient g q 1 = 0 := by
  have h := congrArg (· 1) (gradient_reflect (g := g) q)
  rw [show reflect q = q by rw [reflect_apply]; ext i; fin_cases i <;> simp [hq],
    reflect_apply] at h
  simp at h
  linarith

/-- A normal line meets the plane of the axis only where its foot does. -/
private theorem normalMap_axis_iff {a : Surface g} {w : ℝ}
    (hw : (a, w) ∈ StandardCollar.band g) :
    StandardCollar.normalMap g (a, w) 1 = 0 ↔ incl a 1 = 0 := by
  constructor
  · intro h
    let a' : Surface g := ⟨reflect (incl a), (rounded_reflect g _).trans (toFun_incl a)⟩
    have heq : StandardCollar.normalMap g (a', w) = StandardCollar.normalMap g (a, w) := by
      have h' : (incl a + w • StandardCollar.gradient g (incl a)) 1 = 0 := h
      simp only [StandardCollar.normalMap, show incl a' = reflect (incl a) from rfl,
        gradient_reflect, ← map_smul, ← map_add]
      rw [reflect_apply]
      ext l
      fin_cases l <;> simp at h' ⊢
      linarith
    have := congrArg (fun y : Surface g × ℝ => incl y.1 1)
      ((StandardCollar.width_spec g).2.1 (show (a', w) ∈ StandardCollar.band g from
        ⟨mem_univ _, hw.2⟩) hw heq)
    simp only [show incl a' = reflect (incl a) from rfl, reflect_apply] at this
    simp at this
    linarith
  · intro h
    simp [StandardCollar.normalMap, h, gradient_one_of_axis h]

/-- **The curve between two neighbouring holes** lies over the axis between them and bounds a
meridian disc of the standard collar. -/
theorem exists_gapCurve (hk : k + 1 < g) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), γ.range = gapSet g k ∧
      ∃ d, IsMeridianDisc (StandardCollar.isBoundaryCollar g) γ d := by
  have hfd : ∀ v : UprightPlane, ‖v‖ ≤ 1 → ContDiffAt ℝ ∞ (gapFill k) v := fun v hv => by
    have ha : v 0 ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 (abs_le.1 ((abs_apply_le_norm v 0).trans hv))
    have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun v : UprightPlane => v i) v := fun i =>
      (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt
    refine contDiffAt_piLp _ |>.2 fun i => ?_
    fin_cases i
    · simpa [gapFill, gapX] using contDiffAt_const.add ((hc 0).div_const 2)
    · simpa [gapFill] using contDiffAt_const
    · simpa [gapFill, Function.comp_def] using
        (hc 1).mul ((contDiffAt_gapStretch ha).comp v (hc 0))
  have hinj : InjOn (gapFill k) (closedBall 0 1) := fun v hv w hw e => by
    have h0 := congrArg (· 0) e
    have h2 := congrArg (· 2) e
    simp [gapFill, gapX] at h0 h2
    rw [h0] at h2
    have ha : w 0 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 (abs_le.1 ((abs_apply_le_norm w 0).trans (mem_closedBall_zero_iff.1 hw)))
    ext i
    fin_cases i
    · exact h0
    · exact mul_right_cancel₀ (Real.sqrt_pos.2 (gapSq_pos ha)).ne' h2
  have himm : ∀ v : UprightPlane, ‖v‖ ≤ 1 → Injective (fderiv ℝ (gapFill k) v) := fun v hv => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have ha : v 0 ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 (abs_le.1 ((abs_apply_le_norm v 0).trans hv))
    have hd := ((hfd v hv).differentiableAt (by simp)).hasFDerivAt
    have hc : ∀ i : Fin 2, HasFDerivAt (fun v : UprightPlane => v i)
        (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ) v :=
      fun i => (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).hasFDerivAt
    have hp := fun i : Fin 3 => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp v hd
    have hx : HasDerivAt (gapX k) (1 / 2 : ℝ) (v 0) :=
      ((hasDerivAt_id (v 0)).div_const 2).const_add _
    have e0 := ((hp 0).congr_of_eventuallyEq
      (f₁ := fun v : UprightPlane => gapX k (v 0)) (.of_forall fun x => by simp [gapFill])).unique
      (hx.comp_hasFDerivAt (f := fun v : UprightPlane => v 0) v (hc 0))
    have e2 := ((hp 2).congr_of_eventuallyEq
      (f₁ := fun v : UprightPlane => v 1 * gapStretch k (v 0))
        (.of_forall fun x => by simp [gapFill])).unique
      ((hc 1).mul (((contDiffAt_gapStretch ha).differentiableAt
        (by simp)).hasDerivAt.comp_hasFDerivAt (f := fun v : UprightPlane => v 0) v (hc 0)))
    have h0 := DFunLike.congr_fun e0 w
    have h2 := DFunLike.congr_fun e2 w
    simp [hw] at h0 h2
    ext i
    fin_cases i
    · simpa using h0
    · simp [h0, (Real.sqrt_pos.2 (gapSq_pos ha)).ne', gapStretch] at h2
      simpa using h2
  have hpos : ∀ v : UprightPlane, ‖v‖ < 1 → 0 < rounded g (gapFill k v) := fun v hv => by
    have ha : v 0 ∈ Icc (-1 : ℝ) 1 :=
      mem_Icc.2 (abs_le.1 ((abs_apply_le_norm v 0).trans hv.le))
    rw [rounded_gapFill hk hv.le]
    exact mul_pos (by nlinarith [norm_nonneg v])
      (pow_pos (Real.sqrt_pos.2 (gapSq_pos ha)) 2)
  have hzero : ∀ v : UprightPlane, ‖v‖ = 1 → rounded g (gapFill k v) = 0 := fun v hv => by
    rw [rounded_gapFill hk hv.le, hv]; ring
  -- the curve
  have hc : ContDiff ℝ ∞ fun t => (!₂[cn t, sn t] : UprightPlane) := contDiff_piLp' 2 fun i => by
    fin_cases i
    · simp [cn]; fun_prop
    · simp [sn]; fun_prop
  obtain ⟨γ, hγ⟩ := exists_simpleClosedCurve_of_incl (g := g)
    (c := fun t => gapFill k !₂[cn t, sn t])
    (contDiff_iff_contDiffAt.2 fun t =>
      ContDiffAt.comp (g := gapFill k) t (hfd _ (norm_circlePoint t).le) hc.contDiffAt)
    (fun t => hzero _ (norm_circlePoint t)) (fun t => by
      show gapFill k _ = gapFill k _
      congr 1
      ext i
      fin_cases i <;> simp [cn, sn, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun s t e => by
      have h := hinj (mem_closedBall_zero_iff.2 (norm_circlePoint s).le)
        (mem_closedBall_zero_iff.2 (norm_circlePoint t).le) e
      have h0 := congrArg (· 0) h
      have h1 := congrArg (· 1) h
      simp [cn, sn] at h0 h1
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj h0 h1)
      exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩)
    (fun t ht => by
      have hd := (hc.differentiable (by simp) t).hasDerivAt
      have h := ((hfd _ (norm_circlePoint t).le).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (!₂[cn t, sn t] : UprightPlane)) t hd
      have h0 : deriv (fun t => (!₂[cn t, sn t] : UprightPlane)) t = 0 :=
        himm _ (norm_circlePoint t).le ((h.deriv.symm.trans ht).trans (map_zero _).symm)
      rw [h0] at hd
      have e0 := ((EuclideanSpace.proj (0 : Fin 2) : UprightPlane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t hd).congr_of_eventuallyEq (f₁ := cn) (.of_forall fun u => by simp)
      have e1 := ((EuclideanSpace.proj (1 : Fin 2) : UprightPlane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t hd).congr_of_eventuallyEq (f₁ := sn) (.of_forall fun u => by simp)
      have f0 := e0.unique (Skein.Closure.hasDerivAt_cn t)
      have f1 := e1.unique (Skein.Closure.hasDerivAt_sn t)
      simp [Real.pi_ne_zero] at f0 f1
      simpa [f0, f1] using Skein.Closure.sn_sq_add_cn_sq t)
  have hrange : γ.range = gapSet g k := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      simp only [gapSet, mem_ofPred_eq, hγ]
      have h0 := cn_mem t
      refine ⟨by simp [gapFill], ?_, ?_⟩ <;> simp [gapFill, gapX] <;> linarith [h0.1, h0.2]
    · rintro ⟨hy, hx⟩
      obtain ⟨v, hv, e⟩ := exists_gapFill_eq hk hy hx (toFun_incl p).ge
      have hv1 : ‖v‖ = 1 := hv.eq_or_lt.resolve_right fun h =>
        (hpos v h).ne' (by rw [e]; exact toFun_incl p)
      obtain ⟨t, ht⟩ := exists_smul_circlePoint (v := v) (by
        rw [← norm_ne_zero_iff, hv1]; norm_num)
      rw [hv1, one_smul] at ht
      exact ⟨t, isEmbedding_incl.injective (by rw [hγ t, ← ht, e])⟩
  -- the disc
  obtain ⟨d, hd, hdi, hde, hdx⟩ :=
    exists_squeezedDisc hfd hinj (fun v hv => himm v hv.le) hpos hzero
  refine ⟨γ, hrange, d, hd, hdi, hde, ?_⟩
  have hw := (StandardCollar.width_spec g).1
  -- a height of the collar under which the normal lines drift less than one half
  obtain ⟨G, hG⟩ := (isCompact_univ (X := Surface g)).bddAbove_image
    (f := fun a : Surface g => |StandardCollar.gradient g (incl a) 0|)
    (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
      ((StandardCollar.contDiff_gradient g).continuous.comp
        isEmbedding_incl.continuous))).continuousOn
  set ε := min (StandardCollar.width g) (1 / (2 * (max G 0 + 1))) with hε
  have hε0 : 0 < ε := lt_min hw (by positivity)
  have hεw : ε ≤ StandardCollar.width g := min_le_left _ _
  have hband : ∀ a : Surface g, (a, ε) ∈ StandardCollar.band g := fun a =>
    ⟨mem_univ _, by linarith, by linarith⟩
  obtain ⟨m, hm, hmle⟩ := (isCompact_univ (X := Surface g)).exists_forall_le' (a := 0)
    (f := fun a => rounded g (StandardCollar.normalMap g (a, ε)))
    (((contDiff_rounded g).continuous.comp ((StandardCollar.contMDiff_normalMap g).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn)
    fun a _ => (StandardCollar.rounded_normalMap_pos_iff g (hband a)).2 hε0
  have hL := (StandardCollar.level_spec g).1
  refine ⟨⟨max (1 / 2) (1 - m / StandardCollar.level g), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith [div_pos hm hL])⟩, ?_⟩
  have hnear : ∀ (a : Surface g) (u : openUnitInterval),
      max (1 / 2) (1 - m / StandardCollar.level g) < u → ∃ w, (a, w) ∈ StandardCollar.band g ∧
        0 < rounded g (StandardCollar.normalMap g (a, w)) ∧
        |StandardCollar.normalMap g (a, w) 0 - incl a 0| < 1 / 2 ∧
        unsqueeze g (StandardCollar.collar g (a, u)).1 = StandardCollar.normalMap g (a, w) := by
    intro a u hu
    have hlow : StandardCollar.level g * (1 - u) < m := by
      have h := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hu) hL
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hL.ne'] at h
      linarith
    have hy := StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (a, u))
    have hr := StandardCollar.rounded_pos g (a, u)
    have hv := StandardCollar.rounded_normalMap_sink g (a, u)
    have he : unsqueeze g (StandardCollar.collar g (a, u)).1 = StandardCollar.normalMap g
        (StandardCollar.sink g (StandardCollar.levelPoint g (a, u))) := unsqueeze_squeeze hr
    set y := StandardCollar.sink g (StandardCollar.levelPoint g (a, u))
    obtain ⟨b, w⟩ := y
    obtain rfl : b = a := congrArg Prod.fst hy.2
    refine ⟨w, hy.1, hr, ?_, he⟩
    have hw0 : 0 < w := (StandardCollar.rounded_normalMap_pos_iff g hy.1).1 hr
    have hwε : w < ε := ((StandardCollar.strictMonoOn_rounded_normalMap g b).lt_iff_lt hy.1.2
      (hband b).2).1 (by rw [hv]; exact hlow.trans_le (hmle b (mem_univ _)))
    have hb : |StandardCollar.gradient g (incl b) 0| ≤ max G 0 :=
      (hG ⟨b, mem_univ _, rfl⟩).trans (le_max_left _ _)
    have h2 : (max G 0 + 1) * (1 / (2 * (max G 0 + 1))) = 1 / 2 := by field_simp
    simp [StandardCollar.normalMap, abs_mul, abs_of_pos hw0]
    calc w * |StandardCollar.gradient g (incl b) 0| ≤ ε * max G 0 := by gcongr
      _ < ε * (max G 0 + 1) := by gcongr; linarith
      _ ≤ 1 / (2 * (max G 0 + 1)) * (max G 0 + 1) := by gcongr; exact min_le_right _ _
      _ = 2⁻¹ := by rw [mul_comm, h2]; norm_num
  have hgap : ∀ {q : Space}, q 1 = 0 → 0 ≤ rounded g q →
      q 0 ∈ Ioo (holeAbscissa k + 1 / 2) (holeAbscissa k + 5 / 2) →
      q 0 ∈ Icc (holeAbscissa k + 1) (holeAbscissa k + 2) := by
    intro q hy hq hx
    have hp : 0 ≤ profile g q := by
      have := sq_nonneg (q 2); rw [rounded] at hq; linarith
    have hf : ∀ l, 0 ≤ factor g l q := by
      intro l
      by_contra h
      rw [profile_eq_of_factor_lt (k := l) (by linarith [not_le.1 h]), sub_nonneg] at hp
      exact absurd hp (not_le.2 (strictMonoOn_bump (mem_Ici.2 zero_le_one)
        (mem_Ici.2 (by linarith [not_le.1 h])) (by linarith [not_le.1 h])))
    have h1 := hf (some ⟨k, k.lt_succ_self.trans hk⟩)
    have h2 := hf (some ⟨k + 1, hk⟩)
    simp [factor, hy] at h1 h2
    simp only [holeAbscissa] at hx ⊢
    constructor
    · rcases le_abs.1 h1 with h | h <;> linarith [hx.1]
    · rcases le_abs.1 h2 with h | h <;> linarith [hx.2]
  ext p
  constructor
  · rintro ⟨⟨v, rfl⟩, ⟨a, u⟩, ⟨-, hu⟩, e⟩
    obtain ⟨w, hb, hr, hdrift, hn⟩ := hnear a u hu
    have hP : StandardCollar.normalMap g (a, w) = gapFill k v.1 := by
      rw [← hn, e, (hdx v).2]
    have hy : incl a 1 = 0 := (normalMap_axis_iff hb).1 (by rw [hP]; simp [gapFill])
    have ha := abs_le.1 ((abs_apply_le_norm v.1 0).trans (mem_ball_zero_iff.1 v.2).le)
    have hx : StandardCollar.normalMap g (a, w) 0 = gapX k (v.1 0) := by
      rw [hP]; simp [gapFill]
    refine ⟨(a, u), ⟨hrange ▸ ⟨hy, hgap hy (toFun_incl a).ge ?_⟩, hu⟩, e⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hdrift
    simp only [hx, gapX] at h1 h2
    constructor <;> linarith [ha.1, ha.2]
  · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
    obtain ⟨hy, hxa⟩ : a ∈ gapSet g k := hrange ▸ ha
    obtain ⟨w, hb, hr, hdrift, hn⟩ := hnear a u hu
    refine ⟨?_, ⟨(a, u), ⟨mem_univ _, hu⟩, rfl⟩⟩
    have hy' := (normalMap_axis_iff hb).2 hy
    obtain ⟨h1, h2⟩ := abs_lt.1 hdrift
    obtain ⟨v, hv, e⟩ := exists_gapFill_eq hk hy'
      (hgap hy' hr.le ⟨by linarith [hxa.1], by linarith [hxa.2]⟩) hr.le
    have hv1 : ‖v‖ < 1 := hv.lt_of_ne fun h => hr.ne' (by rw [← e, hzero v h])
    refine ⟨⟨v, mem_ball_zero_iff.2 hv1⟩, Subtype.ext ?_⟩
    rw [(hdx _).1, e, ← hn]
    exact squeeze_unsqueeze (StandardCollar.collar g (a, u)).2

end Canon.StandardSurface

end
