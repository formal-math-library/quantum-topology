/-
Coordinates of the disc in which an element of the free group is a translation.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Developing
import Canon.Lemmas.BorderedFloer.CurvePosition.Axis
import Canon.BorderedFloer.IntersectionFloer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Strips

An element with an axis shifts the coordinates “time along the axis, signed distance from it” of
the disc, the loop round the puncture those along and across the horocycles at its fixed point.  A
graph in such coordinates over a periodic function projects to an immersed closed curve with that
element as holonomy.

## Main definitions

* `BorderedFloer.CurvePosition.Strip`: coordinates in which `W` is the shift by one.
* `BorderedFloer.CurvePosition.Strip.line`: graphs.
* `BorderedFloer.CurvePosition.Axis.strip`, `BorderedFloer.CurvePosition.cuspStrip`: examples.

## Main results

* `BorderedFloer.CurvePosition.Strip.isImmersedCurve_proj_line`: graphs project to immersed
  curves.
* `BorderedFloer.CurvePosition.cross_deriv_proj_comp_ne_zero`: transversality from a function.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- Coordinates on the disc in which `W` is the shift of the first by one. -/
structure Strip (W : FreeGroup (Fin 2)) where
  /-- The point with given coordinates. -/
  toFun : ℝ × ℝ → ℝ × ℝ
  /-- The coordinates of a point. -/
  coord : ℝ × ℝ → ℝ × ℝ
  mem_disc : ∀ x, toFun x ∈ disc
  coord_toFun : ∀ x, coord (toFun x) = x
  toFun_coord : ∀ z ∈ disc, toFun (coord z) = z
  contDiff_toFun : ContDiff ℝ ∞ toFun
  contDiffAt_coord : ∀ z ∈ disc, ContDiffAt ℝ ∞ coord z
  act_toFun : ∀ t y, act W (toFun (t, y)) = toFun (t + 1, y)

namespace Strip

variable {W : FreeGroup (Fin 2)} (S : Strip W)

/-- The graph of a function in the coordinates. -/
def line (σ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  S.toFun (t, σ t)

/-- In the coordinates `W` shifts the first. -/
theorem coord_act {z : ℝ × ℝ} (hz : z ∈ disc) :
    S.coord (act W z) = ((S.coord z).1 + 1, (S.coord z).2) := by
  conv_lhs => rw [← S.toFun_coord z hz, ← Prod.eta (S.coord z), S.act_toFun, S.coord_toFun]

/-- A graph over a periodic function is shifted by `W`. -/
theorem isEquivariantCurve_line {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hp : Function.Periodic σ 1) : IsEquivariantCurve W (S.line σ) :=
  ⟨S.contDiff_toFun.continuous.comp (continuous_id.prodMk hσ), fun _ => S.mem_disc _,
    fun t => by rw [line, hp t, line, S.act_toFun]⟩

/-- The first coordinate of a point of a graph is its time. -/
theorem coord_line (σ : ℝ → ℝ) (t : ℝ) : S.coord (S.line σ t) = (t, σ t) :=
  S.coord_toFun _

/-- A graph meets itself nowhere. -/
theorem line_injective (σ : ℝ → ℝ) : Function.Injective (S.line σ) := fun s t e => by
  have := congrArg (fun z => (S.coord z).1) e
  simpa [S.coord_line] using this

/-- A smooth graph is smooth. -/
theorem contDiff_line {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (S.line σ) :=
  S.contDiff_toFun.comp (contDiff_id.prodMk hσ)

/-- A smooth graph has nowhere zero velocity. -/
theorem deriv_line_ne_zero {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (t : ℝ) :
    deriv (S.line σ) t ≠ 0 := by
  intro h
  have hc := ((S.contDiffAt_coord _ (S.mem_disc (t, σ t))).differentiableAt (by simp)).hasFDerivAt
  have hL := ((S.contDiff_line hσ).differentiable (by simp) t).hasDerivAt
  rw [h] at hL
  have h1 := (hc.comp_hasDerivAt t hL).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (S.coord_line σ s).symm)
  have h2 := h1.unique (HasDerivAt.prodMk (hasDerivAt_id' t)
    ((hσ.differentiable (by simp) t).hasDerivAt))
  rw [map_zero] at h2
  exact one_ne_zero (congrArg Prod.fst h2).symm

/-- The same coordinates for the inverse, time reversed. -/
def reverse : Strip W⁻¹ where
  toFun x := S.toFun (-x.1, x.2)
  coord z := (-(S.coord z).1, (S.coord z).2)
  mem_disc _ := S.mem_disc _
  coord_toFun x := by simp [S.coord_toFun]
  toFun_coord z hz := by simp [S.toFun_coord z hz]
  contDiff_toFun := S.contDiff_toFun.comp (contDiff_fst.neg.prodMk contDiff_snd)
  contDiffAt_coord z hz := (S.contDiffAt_coord z hz).fst.neg.prodMk (S.contDiffAt_coord z hz).snd
  act_toFun t y := by
    simp only
    rw [show -t = -(t + 1) + 1 by ring, ← S.act_toFun, ← act_mul _ _ (S.mem_disc _),
      inv_mul_cancel, act_one]

/-- The coordinates moved by an element, for the conjugate. -/
def conj (g : FreeGroup (Fin 2)) : Strip (g * W * g⁻¹) where
  toFun x := act g (S.toFun x)
  coord z := S.coord (act g⁻¹ z)
  mem_disc x := act_mem_disc g (S.mem_disc x)
  coord_toFun x := by rw [← act_mul _ _ (S.mem_disc x), inv_mul_cancel, act_one, S.coord_toFun]
  toFun_coord z hz := by
    rw [S.toFun_coord _ (act_mem_disc _ hz), ← act_mul _ _ hz, mul_inv_cancel, act_one]
  contDiff_toFun := contDiff_iff_contDiffAt.2 fun x =>
    (exists_hasFDerivAt_act g (S.mem_disc x)).1.comp x S.contDiff_toFun.contDiffAt
  contDiffAt_coord z hz := (S.contDiffAt_coord _ (act_mem_disc _ hz)).comp z
    (exists_hasFDerivAt_act g⁻¹ hz).1
  act_toFun t y := by
    rw [← act_mul _ _ (S.mem_disc _), inv_mul_cancel_right, act_mul _ _ (S.mem_disc _),
      S.act_toFun]

end Strip

/-- The projection carries a nonzero velocity in the disc to a nonzero velocity. -/
theorem deriv_proj_comp {L : ℝ → ℝ × ℝ} {t : ℝ} (hd : DifferentiableAt ℝ L t) (h : L t ∈ disc) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, Function.Injective D ∧ HasFDerivAt proj D (L t) ∧
      0 < cross (D (1, 0)) (D (0, 1)) ∧ deriv (fun s => proj (L s)) t = D (deriv L t) := by
  obtain ⟨-, D, hD, hpos⟩ := exists_hasFDerivAt_proj h
  obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
  exact ⟨D, hE ▸ E.injective, hD, hpos, (hD.comp_hasDerivAt t hd.hasDerivAt).deriv⟩

/-- A smooth graph over a periodic function projects to an immersed curve of holonomy `W`. -/
theorem Strip.isImmersedCurve_proj_line {W : FreeGroup (Fin 2)} (S : Strip W) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hp : Function.Periodic σ 1) :
    IsImmersedCurve (fun t => proj (S.line σ t)) ∧
      holonomy (fun t => proj (S.line σ t)) = ConjClasses.mk W := by
  obtain ⟨h1, h2⟩ := exists_isSheet_proj_comp (S.isEquivariantCurve_line hσ.continuous hp)
  refine ⟨⟨h1, contDiff_iff_contDiffAt.2 fun t =>
    (exists_hasFDerivAt_proj (S.mem_disc (t, σ t))).1.comp (f := S.line σ) t
      (S.contDiff_line hσ).contDiffAt, fun t => ?_⟩,
    h2⟩
  obtain ⟨D, hinj, -, -, hD⟩ :=
    deriv_proj_comp ((S.contDiff_line hσ).differentiable (by simp) t) (S.mem_disc _)
  rw [hD]
  exact fun e => S.deriv_line_ne_zero hσ t (hinj (e.trans (map_zero D).symm))

/-- Two curves through one point of the disc cross transversely, also after projection, if a
function is stationary on one of them and not on the other. -/
theorem cross_deriv_proj_comp_ne_zero {L M : ℝ → ℝ × ℝ} {s t : ℝ} (hL : DifferentiableAt ℝ L s)
    (hM : DifferentiableAt ℝ M t) (h : L s ∈ disc) (hz : L s = M t) (hM0 : deriv M t ≠ 0)
    {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (L s)) (hFL : deriv (fun u => F (L u)) s ≠ 0)
    (hFM : deriv (fun u => F (M u)) t = 0) :
    cross (deriv (fun u => proj (L u)) s) (deriv (fun u => proj (M u)) t) ≠ 0 := by
  obtain ⟨D, -, hD, hpos, hDL⟩ := deriv_proj_comp hL h
  obtain ⟨D', -, hD', -, hDM⟩ := deriv_proj_comp hM (hz ▸ h)
  rw [hz] at hD
  rw [← hD.unique hD'] at hDM
  rw [hDL, hDM, cross_map]
  refine mul_ne_zero hpos.ne' fun hc => hFL ?_
  set v := deriv L s
  set w := deriv M t
  obtain ⟨k, hk⟩ : ∃ k : ℝ, v = k • w := by
    simp only [cross] at hc
    by_cases h1 : w.1 = 0
    · have h2 : w.2 ≠ 0 := fun h2 => hM0 (Prod.ext h1 h2)
      have h3 : v.1 = 0 := by
        rw [h1, mul_zero, sub_zero] at hc
        exact (mul_eq_zero.1 hc).resolve_right h2
      exact ⟨v.2 / w.2, Prod.ext (by simp [h1, h3]) (by simp [h2])⟩
    · refine ⟨v.1 / w.1, Prod.ext (by simp [h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  have eL := (hF.hasFDerivAt.comp_hasDerivAt s hL.hasDerivAt).deriv
  have hF' : DifferentiableAt ℝ F (M t) := hz ▸ hF
  have eM := (hF'.hasFDerivAt.comp_hasDerivAt t hM.hasDerivAt).deriv
  simp only [Function.comp_def] at eL eM
  rw [eM] at hFM
  rw [eL, show deriv L s = k • w from hk, map_smul, hz, hFM, smul_zero]

/-! ### The projection to the disc -/

/-- The projection of vectors is smooth off time zero. -/
theorem contDiffAt_pr {x : Space} (hx : x.1 ≠ 0) : ContDiffAt ℝ ∞ pr x :=
  (contDiffAt_fst.inv hx).smul contDiffAt_snd

/-- A vector of positive square and positive product with a timelike one is future timelike. -/
theorem timelike_of_form_pos {x v : Space} (hv : Timelike v) (hx : 0 < form x x)
    (h : 0 < form x v) : Timelike x := by
  refine ⟨?_, hx⟩
  rcases lt_trichotomy x.1 0 with h0 | h0 | h0
  · exfalso
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hv
    have h1 := hle (-x) ⟨by simpa using h0, by
      rw [show form (-x) (-x) = form x x by simp [form]]; exact hx.le⟩
    rw [show form (-x) v = -form x v by simp [form]; ring, Prod.fst_neg] at h1
    nlinarith
  · simp only [form, h0] at hx
    nlinarith
  · exact h0

/-- The form is smooth. -/
theorem contDiff_form : ContDiff ℝ ∞ fun p : Space × Space => form p.1 p.2 := by
  unfold form
  fun_prop

/-- The form with a fixed vector of a point of the disc is smooth. -/
theorem contDiff_form_one (v : Space) : ContDiff ℝ ∞ fun z : ℝ × ℝ => form (1, z) v :=
  contDiff_form.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)

/-- The square of a point of the disc is smooth. -/
theorem contDiff_form_self : ContDiff ℝ ∞ fun z : ℝ × ℝ => form (1, z) (1, z) :=
  contDiff_form.comp
    ((contDiff_const.prodMk contDiff_id).prodMk (contDiff_const.prodMk contDiff_id))

/-! ### The strip of an axis -/

namespace Axis

variable {W : FreeGroup (Fin 2)} (A : Axis W)

/-- The unit vector at the time `t` and signed distance `y` from the axis. -/
def point (x : ℝ × ℝ) : Space :=
  √(1 + x.2 ^ 2) • A.pt x.1 + x.2 • A.e

/-- The points are unit vectors. -/
theorem form_point_point (x : ℝ × ℝ) : form (A.point x) (A.point x) = 1 := by
  simp [point, form_add_left, form_add_right, form_smul_left, form_smul_right, A.form_pt_pt,
    A.form_ee, A.form_pt_e, form_comm A.e (A.pt x.1)]
  nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 1 + x.2 ^ 2 by positivity)]

/-- The coordinates of the points. -/
theorem form_point (x : ℝ × ℝ) : form (A.point x) A.e = -x.2 ∧
    form (A.point x) A.f = √(1 + x.2 ^ 2) * cosh (A.ℓ * x.1) ∧
    form (A.point x) A.h = -(√(1 + x.2 ^ 2) * sinh (A.ℓ * x.1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [point, pt, form_add_left, form_smul_left, A.form_ee, A.form_ef, A.form_eh, A.form_ff,
      A.form_hh, A.form_fh, form_comm A.f A.e, form_comm A.h A.e, form_comm A.h A.f]

/-- The points are timelike. -/
theorem timelike_point (x : ℝ × ℝ) : Timelike (A.point x) :=
  timelike_of_form_pos A.timelike_f (by rw [A.form_point_point]; exact one_pos)
    (by rw [(A.form_point x).2.1]; exact mul_pos (sqrt_pos.2 (by positivity)) (cosh_pos _))

/-- `W` shifts the time. -/
theorem boost_point (x : ℝ × ℝ) : boost W (A.point x) = A.point (x.1 + 1, x.2) := by
  simp only [point, map_add, map_smul, A.boost_pt, A.boost_e]

/-- The strip of an axis. -/
def strip : Strip W where
  toFun x := pr (A.point x)
  coord z := (arsinh (-form (1, z) A.h / √(form (1, z) (1, z) + form (1, z) A.e ^ 2)) / A.ℓ,
    -form (1, z) A.e / √(form (1, z) (1, z)))
  mem_disc x := pr_mem_disc (A.timelike_point x)
  coord_toFun x := by
    have h0 := (A.timelike_point x).1
    obtain ⟨he, -, hh⟩ := A.form_point x
    have e : ((1 : ℝ), pr (A.point x)) = (A.point x).1⁻¹ • A.point x := by
      rw [Prod.ext_iff]; exact ⟨by simp [h0.ne'], rfl⟩
    set a := (A.point x).1⁻¹
    have ha : 0 < a := inv_pos.2 h0
    have hs : 0 < √(1 + x.2 ^ 2) := sqrt_pos.2 (by positivity)
    simp only [e, form_smul_left, form_smul_right, A.form_point_point, he, hh, mul_one]
    rw [show a * a + (a * -x.2) ^ 2 = (a * √(1 + x.2 ^ 2)) ^ 2 by
        rw [mul_pow a √(1 + x.2 ^ 2), sq_sqrt (by positivity)]; ring,
      sqrt_sq (by positivity), sqrt_mul_self ha.le,
      show -(a * -(√(1 + x.2 ^ 2) * sinh (A.ℓ * x.1))) / (a * √(1 + x.2 ^ 2)) = sinh (A.ℓ * x.1) by
        field_simp,
      arsinh_sinh, mul_div_cancel_left₀ _ A.ℓ_ne,
      show -(a * -x.2) / a = x.2 by field_simp]
  toFun_coord z hz := by
    have ht := mem_disc_iff.1 hz
    set x : Space := (1, z)
    set P := form x A.f
    set R := form x A.h
    set S := form x A.e
    set n := √(form x x)
    set d := √(form x x + S ^ 2)
    have hn : 0 < n := sqrt_pos.2 ht.2
    have hn2 : n ^ 2 = form x x := sq_sqrt ht.2.le
    have hd0 : 0 < form x x + S ^ 2 := add_pos_of_pos_of_nonneg ht.2 (sq_nonneg S)
    have hd : 0 < d := sqrt_pos.2 hd0
    have hd2 : d ^ 2 = form x x + S ^ 2 := sq_sqrt hd0.le
    have heq : form x x = P ^ 2 - R ^ 2 - S ^ 2 := by rw [A.form_eq x x]; ring
    have hP : 0 < P := by
      obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le A.timelike_f
      exact lt_of_lt_of_le (mul_pos hc ht.1) (hle x ⟨ht.1, ht.2.le⟩)
    have h1 : √(1 + (-S / n) ^ 2) = d / n := by
      rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, hd2, ← hn2]
      field_simp
    have h2 : cosh (arsinh (-R / d)) = P / d := by
      rw [cosh_arsinh, sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, hd2,
        heq, sub_add_cancel, neg_sq]
      have : P ^ 2 - R ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    have key : A.point (arsinh (-R / d) / A.ℓ, -S / n) = n⁻¹ • x := by
      conv_rhs => rw [A.decompose x]
      simp only [point, pt, mul_div_cancel₀ _ A.ℓ_ne, h1, h2, sinh_arsinh]
      match_scalars <;> field_simp <;> ring
    show pr (A.point (arsinh (-R / d) / A.ℓ, -S / n)) = z
    rw [key, pr_smul (inv_ne_zero hn.ne')]
    simp [pr, x]
  contDiff_toFun := by
    refine contDiff_iff_contDiffAt.2 fun x => (contDiffAt_pr (A.timelike_point x).1.ne').comp x ?_
    have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => √(1 + x.2 ^ 2) :=
      (contDiff_const.add (contDiff_snd.pow 2)).sqrt fun x => by positivity
    exact ((hs.smul (((contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).smul contDiff_const).add
      ((contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).smul contDiff_const))).add
      (contDiff_snd.smul contDiff_const)).contDiffAt
  contDiffAt_coord z hz := by
    have ht := (mem_disc_iff.1 hz).2
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => √(form (1, z) (1, z) + form (1, z) A.e ^ 2)) z :=
      ((contDiff_form_self.contDiffAt.add ((contDiff_form_one A.e).contDiffAt.pow 2))).sqrt
        (by positivity)
    exact ((contDiff_arsinh.contDiffAt.comp z
      ((contDiff_form_one A.h).contDiffAt.neg.div h1 (sqrt_ne_zero'.2 (by positivity)))).div_const
        _).prodMk ((contDiff_form_one A.e).contDiffAt.neg.div
          (contDiff_form_self.contDiffAt.sqrt ht.ne') (sqrt_ne_zero'.2 ht))
  act_toFun t y := by rw [act_pr (A.timelike_point _).1.ne', A.boost_point]

/-- The second coordinate measures the distance from the axis. -/
theorem strip_coord_snd (z : ℝ × ℝ) :
    (A.strip.coord z).2 = -form (1, z) A.e / √(form (1, z) (1, z)) := rfl

/-- The strip is the projection of the points. -/
theorem strip_toFun (x : ℝ × ℝ) : A.strip.toFun x = pr (A.point x) := rfl

end Axis

/-! ### The strip of the puncture -/

/-- The unit vector at the time `t` and height `exp y` in the horocyclic coordinates at the
vertex. -/
def cuspPoint (x : ℝ × ℝ) : Space :=
  (1 / (2 * exp x.2) + 16 * exp x.2 * x.1 ^ 2) • corner₀ + (4 * exp x.2 * x.1) • (0, 1, -1) +
    exp x.2 • (1 / 4, -(1 / 4), -(1 / 4))

/-- The horocyclic points: unit, timelike and at height `exp y`. -/
theorem cuspPoint_spec (x : ℝ × ℝ) : form (cuspPoint x) (cuspPoint x) = 1 ∧
    form (cuspPoint x) corner₀ = exp x.2 ∧ form (cuspPoint x) (0, 1, -1) = -(8 * exp x.2 * x.1) ∧
    Timelike (cuspPoint x) := by
  have h := exp_pos x.2
  have h1 : form (cuspPoint x) (cuspPoint x) = 1 := by
    simp [cuspPoint, corner₀, form]
    field_simp
    ring
  have h2 : form (cuspPoint x) corner₀ = exp x.2 := by
    simp [cuspPoint, corner₀, form]
    ring
  refine ⟨h1, h2, by simp [cuspPoint, corner₀, form]; ring, ?_, by rw [h1]; exact one_pos⟩
  simp [cuspPoint, corner₀]
  positivity

/-- The loop round the puncture shifts the horocyclic time. -/
theorem boost_cuspPoint (x : ℝ × ℝ) :
    boost commutator₀ (cuspPoint x) = cuspPoint (x.1 + 1, x.2) := by
  simp only [commutator₀, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
  simp [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply,
    cuspPoint, corner₀, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The strip of the loop round the puncture. -/
def cuspStrip : Strip commutator₀ where
  toFun x := pr (cuspPoint x)
  coord z := (-form (1, z) (0, 1, -1) / (8 * form (1, z) corner₀),
    log (form (1, z) corner₀ / √(form (1, z) (1, z))))
  mem_disc x := pr_mem_disc (cuspPoint_spec x).2.2.2
  coord_toFun x := by
    obtain ⟨h1, h2, h3, h4⟩ := cuspPoint_spec x
    have h0 := h4.1
    have e : ((1 : ℝ), pr (cuspPoint x)) = (cuspPoint x).1⁻¹ • cuspPoint x := by
      rw [Prod.ext_iff]; exact ⟨by simp [h0.ne'], rfl⟩
    set a := (cuspPoint x).1⁻¹
    have ha : 0 < a := inv_pos.2 h0
    have := exp_pos x.2
    simp only [e, form_smul_left, form_smul_right, h1, h2, h3, mul_one]
    rw [sqrt_mul_self ha.le, show a * exp x.2 / a = exp x.2 by field_simp, log_exp,
      show -(a * -(8 * exp x.2 * x.1)) / (8 * (a * exp x.2)) = x.1 by field_simp]
  toFun_coord z hz := by
    have ht := mem_disc_iff.1 hz
    set n := √(form (1, z) (1, z))
    set q := form (1, z) corner₀
    have hn : 0 < n := sqrt_pos.2 ht.2
    have hn2 : n ^ 2 = form (1, z) (1, z) := sq_sqrt ht.2.le
    have hq : 0 < q := by
      have hz' : z.1 ^ 2 + z.2 ^ 2 < 2 := hz
      simp only [q, form, corner₀]
      nlinarith [sq_nonneg (z.1 - z.2)]
    have key : cuspPoint (-form (1, z) (0, 1, -1) / (8 * q), log (q / n)) =
        n⁻¹ • ((1 : ℝ), z) := by
      simp only [cuspPoint, exp_log (div_pos hq hn)]
      simp only [form] at hn2
      have hqv : q = 2 - z.1 - z.2 := by simp [q, form, corner₀]
      simp [corner₀, form, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [hqv] <;> linear_combination (256 : ℝ) * hn2
    show pr (cuspPoint (-form (1, z) (0, 1, -1) / (8 * q), log (q / n))) = z
    rw [key, pr_smul (inv_ne_zero hn.ne')]
    simp [pr]
  contDiff_toFun := by
    refine contDiff_iff_contDiffAt.2 fun x => (contDiffAt_pr (cuspPoint_spec x).2.2.2.1.ne').comp x ?_
    have he : ContDiff ℝ ∞ fun x : ℝ × ℝ => exp x.2 := contDiff_exp.comp contDiff_snd
    exact (((((contDiff_const.div (contDiff_const.mul he) fun x => by positivity).add
      ((contDiff_const.mul he).mul (contDiff_fst.pow 2))).smul contDiff_const).add
      (((contDiff_const.mul he).mul contDiff_fst).smul contDiff_const)).add
      (he.smul contDiff_const)).contDiffAt
  contDiffAt_coord z hz := by
    have ht := (mem_disc_iff.1 hz).2
    have hq : 0 < form (1, z) corner₀ := by
      have hz' : z.1 ^ 2 + z.2 ^ 2 < 2 := hz
      simp only [form, corner₀]
      nlinarith [sq_nonneg (z.1 - z.2)]
    exact ((contDiff_form_one _).contDiffAt.neg.div
      (contDiffAt_const.mul (contDiff_form_one _).contDiffAt) (by positivity)).prodMk
      (((contDiff_form_one _).contDiffAt.div (contDiff_form_self.contDiffAt.sqrt ht.ne')
        (sqrt_ne_zero'.2 ht)).log (div_ne_zero hq.ne' (sqrt_ne_zero'.2 ht)))
  act_toFun t y := by rw [act_pr (cuspPoint_spec _).2.2.2.1.ne', boost_cuspPoint]

end BorderedFloer.CurvePosition
