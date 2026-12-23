/-
Coordinates of the Klein disc in which one element of the free group is a translation.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Axis
import Canon.Lemmas.BorderedFloer.CurvePosition.Developing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Disc charts

For every non-trivial element `W` of the free group of the punctured torus the disc of the Klein
model is diffeomorphic, preserving orientation, to the plane by a map that turns `W` into the
translation by `(1, 0)`: coordinates along and across the axis if `W` has one, horocyclic
coordinates if it fixes a corner of a translate of the square.

## Main definitions

* `BorderedFloer.CurveFloer.DiscChart`: such a diffeomorphism.

## Main results

* `BorderedFloer.CurveFloer.nonempty_discChart`: they exist for all non-trivial elements.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

open CurvePosition

/-- An orientation preserving diffeomorphism of the disc with the plane that turns `W` into the
translation by `(1, 0)`. -/
structure DiscChart (W : FreeGroup (Fin 2)) where
  /-- The map of the disc to the plane. -/
  toFun : ℝ × ℝ → ℝ × ℝ
  /-- The map of the plane to the disc. -/
  invFun : ℝ × ℝ → ℝ × ℝ
  contDiffAt_toFun : ∀ z ∈ disc, ContDiffAt ℝ ∞ toFun z
  contDiff_invFun : ContDiff ℝ ∞ invFun
  invFun_mem : ∀ p, invFun p ∈ disc
  left_inv : ∀ z ∈ disc, invFun (toFun z) = z
  right_inv : ∀ p, toFun (invFun p) = p
  cross_pos : ∀ p, 0 < cross (fderiv ℝ invFun p (1, 0)) (fderiv ℝ invFun p (0, 1))
  shift : ∀ z ∈ disc, toFun (act W z) = toFun z + (1, 0)

/-- The Jacobian of a composite. -/
theorem cross_fderiv_comp {f g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p) :
    cross (fderiv ℝ (g ∘ f) p (1, 0)) (fderiv ℝ (g ∘ f) p (0, 1)) =
      cross (fderiv ℝ g (f p) (1, 0)) (fderiv ℝ g (f p) (0, 1)) *
        cross (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1)) := by
  rw [fderiv_comp p hg hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    cross_map]

/-- The Jacobians of two maps inverse to each other near a point are inverse numbers. -/
theorem cross_fderiv_mul_of_inverse {f g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p) (h : g ∘ f =ᶠ[𝓝 p] id) :
    cross (fderiv ℝ g (f p) (1, 0)) (fderiv ℝ g (f p) (0, 1)) *
      cross (fderiv ℝ f p (1, 0)) (fderiv ℝ f p (0, 1)) = 1 := by
  rw [← cross_fderiv_comp hg hf, h.fderiv_eq]
  simp [cross]

namespace DiscChart

variable {W : FreeGroup (Fin 2)} (Φ : DiscChart W)

/-- The Jacobian of the map to the plane is positive. -/
theorem cross_pos_toFun {z : ℝ × ℝ} (hz : z ∈ disc) :
    0 < cross (fderiv ℝ Φ.toFun z (1, 0)) (fderiv ℝ Φ.toFun z (0, 1)) := by
  have h := cross_fderiv_mul_of_inverse (f := Φ.toFun) (g := Φ.invFun)
    (Φ.contDiff_invFun.differentiable (by simp) _)
    ((Φ.contDiffAt_toFun z hz).differentiableAt (by simp))
    ((isOpen_disc.eventually_mem hz).mono fun y hy => Φ.left_inv y hy)
  nlinarith [Φ.cross_pos (Φ.toFun z)]

/-- In the other direction the translation is `W`. -/
theorem act_invFun (p : ℝ × ℝ) : act W (Φ.invFun p) = Φ.invFun (p + (1, 0)) := by
  rw [← Φ.left_inv _ (act_mem_disc W (Φ.invFun_mem p)), Φ.shift _ (Φ.invFun_mem p), Φ.right_inv]

/-- The map to the plane is injective on the disc. -/
theorem injOn_toFun : InjOn Φ.toFun disc := fun z hz z' hz' h => by
  rw [← Φ.left_inv z hz, h, Φ.left_inv z' hz']

/-- A power of `W` translates by its exponent. -/
theorem shift_zpow (m : ℤ) {z : ℝ × ℝ} (hz : z ∈ disc) :
    Φ.toFun (act (W ^ m) z) = Φ.toFun z + ((m : ℝ), 0) := by
  induction m with
  | zero => simp [← Prod.zero_eq_mk]
  | succ m ih =>
    rw [zpow_add_one, ← (Commute.self_zpow W _).eq, act_mul _ _ hz,
      Φ.shift _ (act_mem_disc _ hz), ih]
    push_cast
    simp [add_assoc]
  | pred m ih =>
    have h1 : act (W ^ (-(m : ℤ))) z = act W (act (W ^ (-(m : ℤ) - 1)) z) := by
      rw [← act_mul _ _ hz]
      congr 1
      rw [zpow_sub_one, ← mul_assoc, (Commute.self_zpow W _).eq, mul_inv_cancel_right]
    rw [h1, Φ.shift _ (act_mem_disc _ hz)] at ih
    push_cast at ih ⊢
    rw [← eq_sub_iff_add_eq] at ih
    rw [ih]
    ext <;> simp; ring

end DiscChart

/-- Smooth maps inverse to each other between disc and plane, the first turning `W` into the
translation, give a chart: if need be after a reflection in the horizontal axis. -/
theorem exists_discChart_of_inverse {W : FreeGroup (Fin 2)} (F G : ℝ × ℝ → ℝ × ℝ)
    (hF : ∀ z ∈ disc, ContDiffAt ℝ ∞ F z) (hG : ContDiff ℝ ∞ G) (hGd : ∀ p, G p ∈ disc)
    (hGF : ∀ z ∈ disc, G (F z) = z) (hFG : ∀ p, F (G p) = p)
    (hshift : ∀ z ∈ disc, F (act W z) = F z + (1, 0)) :
    ∃ Φ : DiscChart W, ∃ ε : ℝ, ε * ε = 1 ∧ ∀ z, Φ.toFun z = ((F z).1, ε * (F z).2) := by
  set J : ℝ × ℝ → ℝ := fun p => cross (fderiv ℝ G p (1, 0)) (fderiv ℝ G p (0, 1))
  have hne : ∀ p, J p ≠ 0 := fun p h0 => by
    have h := cross_fderiv_mul_of_inverse (f := G) (g := F)
      ((hF _ (hGd p)).differentiableAt (by simp)) (hG.differentiable (by simp) p)
      (Eventually.of_forall hFG)
    rw [show cross (fderiv ℝ G p (1, 0)) (fderiv ℝ G p (0, 1)) = 0 from h0, mul_zero] at h
    exact zero_ne_one h
  have hJ : Continuous J := by
    have hd := hG.continuous_fderiv (by simp)
    simp only [J, cross]
    fun_prop
  rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
  · have hall : ∀ p, J p < 0 := fun p => by
      by_contra hc
      obtain ⟨q, hq⟩ := intermediate_value_univ 0 p hJ ⟨hneg.le, not_lt.1 hc⟩
      exact hne q hq
    set C : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hCC : ∀ p, C (C p) = p := fun p => by simp [C]
    refine ⟨⟨fun z => C (F z), fun p => G (C p),
      fun z hz => C.contDiff.contDiffAt.comp z (hF z hz), hG.comp C.contDiff, fun p => hGd _,
      fun z hz => by rw [hCC, hGF z hz], fun p => by rw [hFG, hCC], fun p => ?_,
      fun z hz => by rw [hshift z hz, map_add]; simp [C]⟩, -1, by norm_num, fun z => by simp [C]⟩
    rw [show (fun p => G (C p)) = G ∘ C from rfl,
      cross_fderiv_comp (hG.differentiable (by simp) _) C.differentiableAt, C.fderiv]
    exact mul_pos_of_neg_of_neg (hall _) (by simp [C, cross])
  · have hall : ∀ p, 0 < J p := fun p => by
      by_contra hc
      obtain ⟨q, hq⟩ := intermediate_value_univ p 0 hJ ⟨not_lt.1 hc, hpos.le⟩
      exact hne q hq
    exact ⟨⟨F, G, hF, hG, hGd, hGF, hFG, hall, hshift⟩, 1, one_mul 1, fun z => by simp⟩

/-- In particular such maps show that a chart exists. -/
theorem nonempty_discChart_of_inverse {W : FreeGroup (Fin 2)} (F G : ℝ × ℝ → ℝ × ℝ)
    (hF : ∀ z ∈ disc, ContDiffAt ℝ ∞ F z) (hG : ContDiff ℝ ∞ G) (hGd : ∀ p, G p ∈ disc)
    (hGF : ∀ z ∈ disc, G (F z) = z) (hFG : ∀ p, F (G p) = p)
    (hshift : ∀ z ∈ disc, F (act W z) = F z + (1, 0)) : Nonempty (DiscChart W) :=
  let ⟨Φ, _⟩ := exists_discChart_of_inverse F G hF hG hGd hGF hFG hshift
  ⟨Φ⟩

/-- Charts pass to conjugates. -/
theorem nonempty_discChart_conj {W : FreeGroup (Fin 2)} (h : Nonempty (DiscChart W))
    (g : FreeGroup (Fin 2)) : Nonempty (DiscChart (g * W * g⁻¹)) := by
  obtain ⟨Φ⟩ := h
  refine nonempty_discChart_of_inverse (fun z => Φ.toFun (act g⁻¹ z))
    (fun p => act g (Φ.invFun p))
    (fun z hz => (Φ.contDiffAt_toFun _ (act_mem_disc _ hz)).comp z
      (exists_hasFDerivAt_act g⁻¹ hz).1)
    (contDiff_iff_contDiffAt.2 fun p =>
      (exists_hasFDerivAt_act g (Φ.invFun_mem p)).1.comp p Φ.contDiff_invFun.contDiffAt)
    (fun p => act_mem_disc _ (Φ.invFun_mem p)) (fun z hz => ?_) (fun p => ?_) (fun z hz => ?_)
  · rw [Φ.left_inv _ (act_mem_disc _ hz), ← act_mul _ _ hz, mul_inv_cancel, act_one]
  · rw [← act_mul _ _ (Φ.invFun_mem p), inv_mul_cancel, act_one, Φ.right_inv]
  · rw [← act_mul _ _ hz, show g⁻¹ * (g * W * g⁻¹) = W * g⁻¹ by group, act_mul _ _ hz,
      Φ.shift _ (act_mem_disc _ hz)]

/-- Charts pass to non-trivial powers. -/
theorem nonempty_discChart_zpow {W : FreeGroup (Fin 2)} (h : Nonempty (DiscChart W)) {n : ℤ}
    (hn : n ≠ 0) : Nonempty (DiscChart (W ^ n)) := by
  obtain ⟨Φ⟩ := h
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  refine nonempty_discChart_of_inverse (fun z => ((Φ.toFun z).1 / n, (Φ.toFun z).2))
    (fun p => Φ.invFun ((n : ℝ) * p.1, p.2))
    (fun z hz => ((Φ.contDiffAt_toFun z hz).fst.div_const _).prodMk (Φ.contDiffAt_toFun z hz).snd)
    (Φ.contDiff_invFun.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    (fun p => Φ.invFun_mem _) (fun z hz => ?_) (fun p => ?_) (fun z hz => ?_)
  · simp only
    rw [mul_div_cancel₀ _ hn', Prod.mk.eta, Φ.left_inv z hz]
  · rw [Φ.right_inv, mul_div_cancel_left₀ _ hn']
  · rw [Φ.shift_zpow n hz]
    ext <;> simp [add_div, hn']

/-- The vector of a point of the Klein model depends smoothly on it. -/
theorem contDiff_vector : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((1 : ℝ), z) :=
  contDiff_const.prodMk contDiff_id

/-- A linear form given by the form is smooth. -/
theorem contDiff_form_left (v : Space) : ContDiff ℝ ∞ fun z : ℝ × ℝ => form (1, z) v := by
  unfold form
  fun_prop

/-- The square of the form of the vector of a point is smooth. -/
theorem contDiff_form_self : ContDiff ℝ ∞ fun z : ℝ × ℝ => form (1, z) (1, z) := by
  unfold form
  fun_prop

/-- A timelike and a non-zero causal future vector have a positive product. -/
theorem form_pos_of_timelike {x y : Space} (hx : Timelike x) (hy : Causal y) : 0 < form x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  simp only [form] at hx1 hy1 ⊢
  have hcs : (x.2.1 * y.2.1 + x.2.2 * y.2.2) ^ 2 < (2 * x.1 * y.1) ^ 2 := by
    nlinarith [sq_nonneg (x.2.1 * y.2.2 - x.2.2 * y.2.1),
      mul_pos hy0 hy0, mul_nonneg hx1.le hy1]
  nlinarith [abs_lt_of_sq_lt_sq hcs (by positivity),
    le_abs_self (x.2.1 * y.2.1 + x.2.2 * y.2.2)]

/-- The projection of vectors with positive time is smooth along smooth families. -/
theorem contDiff_pr_comp {V : ℝ × ℝ → Space} (hV : ContDiff ℝ ∞ V) (h : ∀ p, 0 < (V p).1) :
    ContDiff ℝ ∞ fun p => pr (V p) :=
  (hV.fst.inv fun p => (h p).ne').smul hV.snd

/-- An element with an axis has a chart. -/
theorem nonempty_discChart_of_axis {W : FreeGroup (Fin 2)} (A : Axis W) :
    Nonempty (DiscChart W) := by
  set K : Space → ℝ × ℝ := fun x =>
    (log ((form x A.f - form x A.h) / (form x A.f + form x A.h)) / (2 * A.ℓ),
      -form x A.e / √(form x x))
  set V : ℝ × ℝ → Space := fun p => √(1 + p.2 ^ 2) • A.pt p.1 + p.2 • A.e
  have hgram : ∀ x : Space,
      form x x = form x A.f ^ 2 - form x A.h ^ 2 - form x A.e ^ 2 := fun x => by
    conv_lhs => rw [A.decompose x]
    simp only [form_sub_left, form_sub_right, form_smul_left,
      form_smul_right, A.form_ff, A.form_hh, A.form_ee, A.form_fh, A.form_ef, A.form_eh,
      form_comm A.h A.f, form_comm A.f A.e, form_comm A.h A.e]
    ring
  have hpos : ∀ x, Timelike x → 0 < form x A.f ∧ 0 < form x A.f - form x A.h ∧
      0 < form x A.f + form x A.h := fun x hx => by
    have ha : 0 < form x A.f := form_pos_of_timelike hx ⟨A.timelike_f.1, A.timelike_f.2.le⟩
    have hq := hgram x
    have := hx.2
    exact ⟨ha, by nlinarith [sq_nonneg (form x A.e)], by nlinarith [sq_nonneg (form x A.e)]⟩
  have hKsmul : ∀ (s : ℝ) (x : Space), 0 < s → K (s • x) = K x := fun s x hs => by
    simp only [K, form_smul_left, form_smul_right, ← mul_sub, ← mul_add]
    rw [mul_div_mul_left _ _ hs.ne',
      show √(s * (s * form x x)) = s * √(form x x) by
        rw [← mul_assoc, sqrt_mul (mul_self_nonneg s), sqrt_mul_self hs.le],
      ← mul_neg, mul_div_mul_left _ _ hs.ne']
  have hVform : ∀ p : ℝ × ℝ, form (V p) (V p) = 1 ∧ form (V p) A.e = -p.2 ∧
      form (V p) A.f = √(1 + p.2 ^ 2) * cosh (A.ℓ * p.1) ∧
      form (V p) A.h = -(√(1 + p.2 ^ 2) * sinh (A.ℓ * p.1)) := fun p => by
    have h1 := A.form_pt_pt p.1
    have h2 := A.form_pt_e p.1
    have hs : √(1 + p.2 ^ 2) ^ 2 = 1 + p.2 ^ 2 := sq_sqrt (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V, form_add_left, form_add_right, form_smul_left, form_smul_right, h1, h2,
        form_comm A.e (A.pt p.1), A.form_ee]
      linear_combination hs
    all_goals simp [V, Axis.pt, form_add_left, form_smul_left, A.form_ff, A.form_hh, A.form_ee,
      A.form_fh, A.form_ef, A.form_eh, form_comm A.h A.f, form_comm A.f A.e, form_comm A.h A.e]
  have hVt : ∀ p, Timelike (V p) := fun p => by
    refine ⟨?_, by rw [(hVform p).1]; exact one_pos⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h | h
    · have hneg : Timelike (-V p) := by
        refine ⟨by simpa using h, ?_⟩
        have := (hVform p).1
        simp [form] at this ⊢
        linarith
      have h1 := (hpos _ hneg).1
      rw [← neg_one_smul ℝ (V p), form_smul_left, (hVform p).2.2.1] at h1
      nlinarith [mul_pos (sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + p.2 ^ 2))
        (cosh_pos (A.ℓ * p.1))]
    · have := (hVform p).1
      simp only [form, h] at this
      nlinarith [sq_nonneg (V p).2.1, sq_nonneg (V p).2.2]
  refine nonempty_discChart_of_inverse (fun z => K (1, z)) (fun p => pr (V p))
    (fun z hz => ?_) (contDiff_pr_comp ?_ fun p => (hVt p).1) (fun p => pr_mem_disc (hVt p))
    (fun z hz => ?_) (fun p => ?_) (fun z hz => ?_)
  · obtain ⟨-, h1, h2⟩ := hpos _ (mem_disc_iff.1 hz)
    have hu : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (form (1, z) A.f - form (1, z) A.h) /
        (form (1, z) A.f + form (1, z) A.h)) z :=
      ((contDiff_form_left A.f).sub (contDiff_form_left A.h)).contDiffAt.div
        ((contDiff_form_left A.f).add (contDiff_form_left A.h)).contDiffAt h2.ne'
    refine ((hu.log (div_pos h1 h2).ne').div_const (2 * A.ℓ)).prodMk ?_
    exact (contDiff_form_left A.e).neg.contDiffAt.div
        (contDiff_form_self.contDiffAt.sqrt (mem_disc_iff.1 hz).2.ne')
        (sqrt_pos.2 (mem_disc_iff.1 hz).2).ne'
  · refine ((contDiff_const.add (contDiff_snd.pow 2)).sqrt fun p => by positivity).smul ?_ |>.add
      (contDiff_snd.smul contDiff_const)
    unfold Axis.pt
    fun_prop
  · obtain ⟨ha, h1, h2⟩ := hpos _ (mem_disc_iff.1 hz)
    have hQ := (mem_disc_iff.1 hz).2
    have hg := hgram (1, z)
    set x : Space := (1, z)
    set a := form x A.f
    set b := form x A.h
    set c := form x A.e
    set τ := log ((a - b) / (a + b)) / (2 * A.ℓ)
    set d := √(a ^ 2 - b ^ 2)
    have hd : 0 < d := sqrt_pos.2 (by nlinarith)
    have hd2 : d ^ 2 = a ^ 2 - b ^ 2 := sq_sqrt (by nlinarith)
    have hℓτ : A.ℓ * τ = log ((a - b) / d) := by
      have h3 : log ((a - b) / (a + b)) = 2 * log ((a - b) / d) := by
        rw [← Nat.cast_two, ← log_pow]
        congr 1
        rw [div_pow, hd2, div_eq_div_iff h2.ne' (by nlinarith)]
        ring
      simp only [τ]
      rw [h3]
      field_simp [A.ℓ_ne]
    have he : exp (A.ℓ * τ) = (a - b) / d := by rw [hℓτ, exp_log (div_pos h1 hd)]
    have he' : exp (-(A.ℓ * τ)) = (a + b) / d := by
      rw [exp_neg, he, inv_div, div_eq_div_iff h1.ne' hd.ne']
      nlinarith
    have hq : 0 < √(form x x) := sqrt_pos.2 hQ
    have hr : √(1 + (-c / √(form x x)) ^ 2) = d / √(form x x) := by
      rw [div_pow, neg_sq, sq_sqrt hQ.le,
        show 1 + c ^ 2 / form x x = (a ^ 2 - b ^ 2) / form x x by
          field_simp
          linarith,
        sqrt_div (by nlinarith)]
    have hX : V (τ, -c / √(form x x)) = (√(form x x))⁻¹ • x := by
      have hcosh : cosh (A.ℓ * τ) = a / d := by
        rw [cosh_eq, he, he']
        ring
      have hsinh : sinh (A.ℓ * τ) = -(b / d) := by
        rw [sinh_eq, he, he']
        ring
      have hdec : x = a • A.f - b • A.h - c • A.e := A.decompose x
      conv_rhs => arg 2; rw [hdec]
      simp only [V, Axis.pt, hr, hcosh, hsinh, smul_add, smul_sub, smul_smul]
      match_scalars <;> field_simp
    show pr (V (τ, -c / √(form x x))) = z
    rw [hX, pr_smul (inv_ne_zero hq.ne')]
    simp [pr, x]
  · obtain ⟨h1, h2, h3, h4⟩ := hVform p
    have hs : 0 < √(1 + p.2 ^ 2) := sqrt_pos.2 (by positivity)
    show K (1, pr (V p)) = p
    rw [← hKsmul (V p).1 _ (hVt p).1, smul_pr (hVt p).1.ne']
    refine Prod.ext ?_ (by simp [K, h1, h2])
    show log ((form (V p) A.f - form (V p) A.h) / (form (V p) A.f + form (V p) A.h)) /
      (2 * A.ℓ) = p.1
    rw [h3, h4, sub_neg_eq_add, ← sub_eq_add_neg, ← mul_add, ← mul_sub,
      mul_div_mul_left _ _ hs.ne', cosh_add_sinh, cosh_sub_sinh, ← exp_sub, log_exp]
    field_simp [A.ℓ_ne]
    ring
  · have hx := mem_disc_iff.1 hz
    have hxt := timelike_boost W hx
    show K (1, pr (boost W (1, z))) = K (1, z) + (1, 0)
    rw [← hKsmul (boost W (1, z)).1 _ hxt.1, smul_pr hxt.1.ne']
    obtain ⟨-, h1, h2⟩ := hpos _ hx
    have e1 := form_boost W (1, z) A.f
    have e2 := form_boost W (1, z) A.h
    rw [A.boost_f] at e1
    rw [A.boost_h] at e2
    simp only [form_add_right, form_smul_right] at e1 e2
    have e3 : form (boost W (1, z)) A.e = form (1, z) A.e := by
      conv_lhs => rw [← A.boost_e, form_boost]
    set a := form (1, z) A.f
    set b := form (1, z) A.h
    have hz' := cosh_sq_sub_sinh_sq A.ℓ
    have ea : form (boost W (1, z)) A.f - form (boost W (1, z)) A.h = exp A.ℓ * (a - b) := by
      rw [← cosh_add_sinh, ← e1, ← e2]
      linear_combination (-(form (boost W (1, z)) A.f) + form (boost W (1, z)) A.h) * hz'
    have eb : form (boost W (1, z)) A.f + form (boost W (1, z)) A.h = exp (-A.ℓ) * (a + b) := by
      rw [← cosh_sub_sinh, ← e1, ← e2]
      linear_combination (-(form (boost W (1, z)) A.f) - form (boost W (1, z)) A.h) * hz'
    refine Prod.ext ?_ (by simp [K, e3, form_boost])
    simp only [K, Prod.fst_add, ea, eb]
    rw [mul_div_mul_comm, ← exp_sub, log_mul (exp_pos _).ne' (div_pos h1 h2).ne', log_exp]
    field_simp [A.ℓ_ne]
    ring

/-- The loop round the puncture has a chart. -/
theorem nonempty_discChart_commutator : Nonempty (DiscChart commutator₀) := by
  have hc : Causal corner₀ := by norm_num [Causal, corner₀, form]
  set K : Space → ℝ × ℝ := fun x => ((x.2.1 - x.2.2) / (8 * form x corner₀),
    log (4 * form x x / form x corner₀ ^ 2))
  set V : ℝ × ℝ → Space := fun p =>
    ((exp p.2 + 128 * p.1 ^ 2) / 4 + 1 / 2,
      (exp p.2 + 128 * p.1 ^ 2) / 4 - 1 / 2 + 8 * p.1,
      (exp p.2 + 128 * p.1 ^ 2) / 4 - 1 / 2 - 8 * p.1)
  have hb : ∀ x : Space, boost commutator₀ x =
      (x.1 + 16 * form x corner₀ + 4 * (x.2.1 - x.2.2),
        x.2.1 + 20 * form x corner₀ + 4 * (x.2.1 - x.2.2),
        x.2.2 + 12 * form x corner₀ + 4 * (x.2.1 - x.2.2)) := fun x => by
    simp only [commutator₀, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
    simp [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply,
      corner₀, form]
    constructorm* _ ∧ _ <;> ring
  have hV : ∀ p, Timelike (V p) ∧ form (V p) (V p) = exp p.2 ∧ form (V p) corner₀ = 2 ∧
      (V p).2.1 - (V p).2.2 = 16 * p.1 := fun p => by
    have he := exp_pos p.2
    have h1 : form (V p) (V p) = exp p.2 := by simp [V, form]; ring
    exact ⟨⟨by simp only [V]; positivity, h1 ▸ he⟩, h1, by simp [V, form, corner₀]; ring,
      by simp [V]; ring⟩
  have hKsmul : ∀ (s : ℝ) (x : Space), 0 < s → K (s • x) = K x := fun s x hs => by
    simp only [K, form_smul_left, form_smul_right, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ← mul_sub]
    refine Prod.ext ?_ ?_
    · simp only
      rw [show 8 * (s * form x corner₀) = s * (8 * form x corner₀) by ring,
        mul_div_mul_left _ _ hs.ne']
    · simp only
      congr 1
      rw [show 4 * (s * (s * form x x)) = s ^ 2 * (4 * form x x) by ring, mul_pow,
        mul_div_mul_left _ _ (pow_pos hs 2).ne']
  refine nonempty_discChart_of_inverse (fun z => K (1, z)) (fun p => pr (V p))
    (fun z hz => ?_) (contDiff_pr_comp (by simp only [V]; fun_prop) fun p => (hV p).1.1)
    (fun p => pr_mem_disc (hV p).1) (fun z hz => ?_) (fun p => ?_) (fun z hz => ?_)
  · have hb0 := form_pos_of_timelike (mem_disc_iff.1 hz) hc
    refine ContDiffAt.prodMk ?_ (ContDiffAt.log ?_
      (div_pos (mul_pos (by norm_num) (mem_disc_iff.1 hz).2) (pow_pos hb0 2)).ne')
    · exact (contDiff_fst.sub contDiff_snd).contDiffAt.div
        (contDiff_const.mul (contDiff_form_left corner₀)).contDiffAt
        (mul_ne_zero (by norm_num) hb0.ne')
    · exact (contDiff_const.mul contDiff_form_self).contDiffAt.div
        ((contDiff_form_left corner₀).pow 2).contDiffAt (pow_pos hb0 2).ne'
  · have hQ := (mem_disc_iff.1 hz).2
    have hb0 := form_pos_of_timelike (mem_disc_iff.1 hz) hc
    have e : exp (log (4 * form (1, z) (1, z) / form (1, z) corner₀ ^ 2)) =
        4 * form (1, z) (1, z) / form (1, z) corner₀ ^ 2 :=
      exp_log (div_pos (mul_pos (by norm_num) hQ) (pow_pos hb0 2))
    have hX : V (K (1, z)) = (2 / form (1, z) corner₀) • ((1, z) : Space) := by
      simp only [V, K, e, Prod.smul_mk, smul_eq_mul]
      obtain ⟨u, v⟩ := z
      have e₁ : form (1, u, v) corner₀ = 2 - u - v := by simp [form, corner₀]
      have e₂ : form (1, u, v) (1, u, v) = 2 - u ^ 2 - v ^ 2 := by simp [form]; ring
      rw [e₁] at hb0
      have hb1 := hb0.ne'
      simp only [e₁, e₂, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring
    show pr (V (K (1, z))) = z
    rw [hX, pr_smul (div_ne_zero two_ne_zero hb0.ne')]
    simp [pr]
  · obtain ⟨ht, h1, h2, h3⟩ := hV p
    show K (1, pr (V p)) = p
    rw [← hKsmul (V p).1 _ ht.1, smul_pr ht.1.ne']
    simp only [K, h1, h2, h3]
    refine Prod.ext ?_ ?_ <;> norm_num
  · have hx := mem_disc_iff.1 hz
    have hxt := timelike_boost commutator₀ hx
    have hb0 := form_pos_of_timelike hx hc
    show K (1, pr (boost commutator₀ (1, z))) = K (1, z) + (1, 0)
    rw [← hKsmul (boost commutator₀ (1, z)).1 _ hxt.1, smul_pr hxt.1.ne']
    have h1 : form (boost commutator₀ (1, z)) corner₀ = form (1, z) corner₀ := by
      rw [hb]
      simp [form, corner₀]
      ring
    refine Prod.ext ?_ (by simp [K, h1, form_boost])
    simp only [K, h1, Prod.fst_add]
    rw [hb, div_add_one (mul_ne_zero (by norm_num) hb0.ne')]
    ring

/-- **Disc charts exist for every non-trivial element.** -/
theorem nonempty_discChart {W : FreeGroup (Fin 2)} (hW : W ≠ 1) : Nonempty (DiscChart W) := by
  obtain ⟨N, hN0, hN, hfix⟩ := exists_integral_fix hW
  obtain ⟨M, hM, hfixM, hM0, hM1⟩ : ∃ M, IsIntegral M ∧ boost W M = M ∧ M ≠ 0 ∧ 0 ≤ M.1 := by
    rcases le_total 0 N.1 with h | h
    · exact ⟨N, hN, hfix, hN0, h⟩
    · obtain ⟨a, b, c, hc⟩ := hN
      exact ⟨-N, ⟨-a, -b, -c, by simp [hc]⟩, by rw [map_neg, hfix], neg_ne_zero.2 hN0,
        by simpa using h⟩
  rcases lt_trichotomy (form M M) 0 with h | h | h
  · obtain ⟨A⟩ := nonempty_axis_of_spacelike hW hM hfixM h
    exact nonempty_discChart_of_axis A
  · have hpos : 0 < M.1 := by
      refine lt_of_le_of_ne hM1 fun h1 => hM0 ?_
      simp only [form, ← h1] at h
      exact Prod.ext h1.symm (Prod.ext (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg M.2.2]))
        (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg M.2.1])))
    obtain ⟨g, r, hr, hMg⟩ := exists_boost_corner hM hpos h
    obtain ⟨n, hn⟩ := eq_zpow_of_fix_corner (g⁻¹ * W * g) (by
      rw [boost_mul_apply, boost_mul_apply]
      refine smul_right_injective Space hr.ne' ?_
      simp only
      rw [← map_smul, ← map_smul, ← hMg, hfixM, hMg, map_smul, boost_inv_boost])
    have e : W = g * commutator₀ ^ n * g⁻¹ := by rw [← hn]; group
    rw [e]
    refine nonempty_discChart_conj (nonempty_discChart_zpow nonempty_discChart_commutator ?_) g
    rintro rfl
    exact hW (by simpa using e)
  · rcases hM1.lt_or_eq with h1 | h1
    · exact absurd ⟨h1, h⟩ (not_timelike_of_fix hW hfixM)
    · simp only [form, ← h1] at h
      nlinarith

end BorderedFloer.CurveFloer
