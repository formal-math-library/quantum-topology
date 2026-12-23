/-
Horocycles at the puncture.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Crossings
import Canon.Lemmas.BorderedFloer.CurvePosition.Finiteness

/-!
# Horocycles at the puncture

Deep horocycles at a fixed point of a loop round the puncture are disjoint from their translates
and from the translates of any given periodic curve in the disc.  So they project to embedded
curves round the puncture, away from every other position.

## Main definitions

* `BorderedFloer.CurvePosition.height`: the logarithmic height over the vertex.
* `BorderedFloer.CurvePosition.Cusp`: horocyclic coordinates of a loop round the puncture.

## Main results

* `BorderedFloer.CurvePosition.boost_corner_of_height_lt`: deep horoballs are disjoint.
* `BorderedFloer.CurvePosition.exists_lt_height`: periodic curves avoid deep horoballs.
* `BorderedFloer.CurvePosition.Cusp.isTightLine`: deep graphs over horocycles are tight.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- The logarithm of the product of the unit vector over a point with the vertex. -/
def height (z : ℝ × ℝ) : ℝ :=
  log (form (1, z) corner₀ / √(form (1, z) (1, z)))

/-- A point of the disc lies under a unit vector. -/
theorem exists_unit {z : ℝ × ℝ} (hz : z ∈ disc) :
    ∃ x : Space, Timelike x ∧ form x x = 1 ∧ pr x = z ∧ x.1 = (√(form (1, z) (1, z)))⁻¹ := by
  have ht := mem_disc_iff.1 hz
  have hn := sqrt_pos.2 ht.2
  set x : Space := (√(form (1, z) (1, z)))⁻¹ • ((1 : ℝ), z)
  have hx : form x x = 1 := by
    simp only [x, form_smul_left, form_smul_right]
    field_simp
    rw [sq_sqrt ht.2.le]
  exact ⟨x, ⟨by simpa [x] using hn, by rw [hx]; exact one_pos⟩, hx,
    by rw [pr_smul (inv_ne_zero hn.ne')]; simp [pr], by simp [x]⟩

/-- The height over a unit vector. -/
theorem height_pr {x : Space} (hx : Timelike x) (hx1 : form x x = 1) :
    height (pr x) = log (form x corner₀) := by
  have e : ((1 : ℝ), pr x) = x.1⁻¹ • x := by
    rw [Prod.ext_iff]; exact ⟨by simp [hx.1.ne'], rfl⟩
  have := hx.1
  rw [height, e, form_smul_left, form_smul_left, form_smul_right, hx1, mul_one,
    sqrt_mul_self (inv_pos.2 this).le]
  congr 1
  field_simp

/-- The vertex is null and future. -/
theorem causal_corner : Causal corner₀ ∧ form corner₀ corner₀ = 0 ∧ IsIntegral corner₀ :=
  ⟨by norm_num [Causal, corner₀, form], by norm_num [corner₀, form],
    ⟨1, 1, 1, by simp [corner₀]⟩⟩

/-- The product of a timelike vector with the vertex is positive. -/
theorem form_corner_pos {x : Space} (hx : Timelike x) : 0 < form x corner₀ := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hx
  rw [form_comm]
  exact lt_of_lt_of_le (mul_pos hc causal_corner.1.1) (hle _ causal_corner.1)

/-- The elements that fix the vertex keep the height. -/
theorem height_act {g : FreeGroup (Fin 2)} (hg : boost g corner₀ = corner₀) {z : ℝ × ℝ}
    (hz : z ∈ disc) : height (act g z) = height z := by
  obtain ⟨x, hx, hx1, rfl, -⟩ := exists_unit hz
  rw [act_pr hx.1.ne', height_pr (timelike_boost g hx) (by rw [form_boost, hx1]),
    height_pr hx hx1]
  nth_rw 1 [← hg]
  rw [form_boost]

/-- The product of two null future vectors through their products with a unit vector. -/
theorem form_le_two_mul {x n m : Space} (hx : form x x = 1) (hn : form n n = 0) (hm : form m m = 0)
    (hxn : 0 ≤ form x n) (hxm : 0 ≤ form x m) : form n m ≤ 2 * form x n * form x m := by
  have key : form (cr x n) m ^ 2 = 2 * (form x x * form n n * form m m +
      2 * (form x n * form n m * form x m) - form x x * form n m ^ 2 -
      form n n * form x m ^ 2 - form m m * form x n ^ 2) := by
    simp [cr, form]
    ring
  rw [hx, hn, hm] at key
  by_contra hc
  rw [not_le] at hc
  nlinarith [sq_nonneg (form (cr x n) m), mul_nonneg hxn hxm]

/-- An integral null future vector apart from the vertex has product at least one with it, unless
it is a multiple of it. -/
theorem one_le_form_corner {N : Space} (hN : IsIntegral N) (h0 : form N N = 0)
    (hne : N ≠ N.1 • corner₀) : 1 ≤ |form corner₀ N| := by
  obtain ⟨K, hK⟩ := causal_corner.2.2.exists_form hN
  rw [hK, ← Int.cast_abs]
  refine Int.cast_one_le_of_pos ?_
  rw [abs_pos]
  rintro rfl
  refine hne ?_
  obtain ⟨a, b, c⟩ := N
  simp [form, corner₀] at h0 hK
  have h1 : (b - c) ^ 2 = 0 := by linear_combination (-2 : ℝ) * h0 + (2 * a + b + c) * hK
  rw [sq_eq_zero_iff, sub_eq_zero] at h1
  simp [corner₀, Prod.ext_iff]
  constructor <;> linarith

/-- A translate of the vertex that is a multiple of it is the vertex. -/
theorem boost_corner_of_smul {g : FreeGroup (Fin 2)}
    (h : boost g corner₀ = (boost g corner₀).1 • corner₀) : boost g corner₀ = corner₀ := by
  set r := (boost g corner₀).1
  have hr : 0 < r := (causal_boost g causal_corner.1).1
  have hinv : boost g⁻¹ corner₀ = r⁻¹ • corner₀ := by
    have := congrArg (boost g⁻¹) h
    rw [boost_inv_boost, map_smul] at this
    conv_rhs => rw [this]
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨a, b, c, ha⟩ := isIntegral_boost g causal_corner.2.2
  obtain ⟨a', b', c', ha'⟩ := isIntegral_boost g⁻¹ causal_corner.2.2
  have e1 : r = a := by simp only [r, ha]
  have e2 : r⁻¹ = a' := by
    rw [hinv] at ha'
    simpa [corner₀] using congrArg Prod.fst ha'
  have h1 : (1 : ℝ) ≤ a := Int.cast_one_le_of_pos (Int.cast_pos.1 (e1 ▸ hr))
  have h2 : (1 : ℝ) ≤ a' := Int.cast_one_le_of_pos (Int.cast_pos.1 (e2 ▸ inv_pos.2 hr))
  have h3 : r = 1 := by
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    rw [e2, e1] at this
    rw [e1]
    nlinarith
  rw [h, h3, one_smul]

/-- Deep horoballs at different translates of the vertex are disjoint. -/
theorem boost_corner_of_height_lt {g : FreeGroup (Fin 2)} {z : ℝ × ℝ} (hz : z ∈ disc)
    (h1 : height z < -1) (h2 : height (act g z) < -1) : boost g corner₀ = corner₀ := by
  obtain ⟨x, hx, hx1, rfl, -⟩ := exists_unit hz
  rw [height_pr hx hx1, log_lt_iff_lt_exp (form_corner_pos hx)] at h1
  rw [act_pr hx.1.ne', height_pr (timelike_boost g hx) (by rw [form_boost, hx1]),
    log_lt_iff_lt_exp (form_corner_pos (timelike_boost g hx))] at h2
  have he : exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  set y := boost g x
  set N := boost g corner₀
  have hyN : form y N = form x corner₀ := form_boost g _ _
  by_contra hne
  have hgap := one_le_form_corner (isIntegral_boost g causal_corner.2.2)
    (by rw [form_boost]; exact causal_corner.2.1) fun e => hne (boost_corner_of_smul e)
  have hle := form_le_two_mul (x := y) (n := corner₀) (m := N) (by rw [form_boost, hx1])
    causal_corner.2.1 (by rw [form_boost]; exact causal_corner.2.1)
    (form_corner_pos (timelike_boost g hx)).le (hyN ▸ (form_corner_pos hx).le)
  have hNc : 0 ≤ form corner₀ N := by
    obtain ⟨p, q⟩ := causal_boost g causal_corner.1
    change 0 ≤ form N N at q
    simp only [form, corner₀] at q ⊢
    nlinarith [sq_nonneg (N.2.1 - N.2.2)]
  rw [abs_of_nonneg hNc] at hgap
  rw [hyN] at hle
  nlinarith [form_corner_pos hx, form_corner_pos (timelike_boost g hx)]

/-- A periodic curve in the disc stays out of all deep horoballs. -/
theorem exists_lt_height {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ} (hL : IsEquivariantCurve W L) :
    ∃ y₀ : ℝ, ∀ g t, y₀ < height (act g (L t)) := by
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_form hL
  refine ⟨log (√δ / 3), fun g t => ?_⟩
  rw [hL.apply_eq_fract t, ← act_mul _ _ (hL.2.1 _)]
  set g' := g * W ^ ⌊t⌋
  obtain ⟨x, hx, hx1, hxz, hxf⟩ := exists_unit (hL.2.1 (Int.fract t))
  have hd := hle (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [← hxz, act_pr hx.1.ne', height_pr (timelike_boost g' hx) (by rw [form_boost, hx1])]
  refine log_lt_log (by positivity) ?_
  have hN0 := causal_boost g'⁻¹ causal_corner.1
  obtain ⟨a, b, c, hN⟩ := isIntegral_boost g'⁻¹ causal_corner.2.2
  rw [← form_boost g'⁻¹, boost_inv_boost, hN]
  rw [hN] at hN0
  obtain ⟨hpos, hnull⟩ := hN0
  have ha : (1 : ℝ) ≤ a := Int.cast_one_le_of_pos (Int.cast_pos.1 hpos)
  have hx0 := hx.1
  have hx1' : x.1 ≤ (√δ)⁻¹ := by
    rw [hxf]
    exact inv_anti₀ (sqrt_pos.2 hδ) (sqrt_le_sqrt hd)
  have h3 : (a : ℝ) / (2 * x.1) ≤ form x ((a : ℝ), (b : ℝ), (c : ℝ)) := by
    simp only [form] at hx1 hnull ⊢
    have h4 : (x.2.1 * b + x.2.2 * c) ^ 2 ≤ ((a : ℝ) * (2 * x.1 - 1 / (2 * x.1))) ^ 2 := by
      have h5 : (x.2.1 * b + x.2.2 * c) ^ 2 ≤
          (x.2.1 ^ 2 + x.2.2 ^ 2) * ((b : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (x.2.1 * c - x.2.2 * b)]
      refine h5.trans ?_
      rw [show x.2.1 ^ 2 + x.2.2 ^ 2 = 2 * x.1 ^ 2 - 1 by linarith, mul_pow]
      have h6 : (2 * x.1 - 1 / (2 * x.1)) ^ 2 = 4 * x.1 ^ 2 - 2 + 1 / (4 * x.1 ^ 2) := by
        field_simp
        ring
      rw [h6]
      have h7 : 0 ≤ 1 / (4 * x.1 ^ 2) := by positivity
      have h8 : 0 ≤ 2 * x.1 ^ 2 - 1 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
      nlinarith [mul_le_mul_of_nonneg_left (show (b : ℝ) ^ 2 + (c : ℝ) ^ 2 ≤ 2 * (a : ℝ) ^ 2 by
        nlinarith) h8]
    have h9 : 0 ≤ 2 * x.1 - 1 / (2 * x.1) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
    have h10 := abs_le_of_sq_le_sq' h4 (mul_nonneg (by linarith) h9)
    have : (a : ℝ) * (2 * x.1 - 1 / (2 * x.1)) = 2 * x.1 * a - a / (2 * x.1) := by ring
    linarith [h10.2]
  refine lt_of_lt_of_le ?_ h3
  have hs := sqrt_pos.2 hδ
  rw [lt_div_iff₀ (by positivity)]
  have h11 : x.1 * √δ ≤ 1 := by
    calc x.1 * √δ ≤ (√δ)⁻¹ * √δ := mul_le_mul_of_nonneg_right hx1' hs.le
      _ = 1 := inv_mul_cancel₀ hs.ne'
  nlinarith

/-- Horocyclic coordinates of an element that generates the stabiliser of the vertex. -/
structure Cusp (W : FreeGroup (Fin 2)) where
  /-- The coordinates. -/
  strip : Strip W
  coord_snd : ∀ z ∈ disc, (strip.coord z).2 = height z
  boost_corner : boost W corner₀ = corner₀
  eq_zpow_of_fix : ∀ g, boost g corner₀ = corner₀ → ∃ n : ℤ, g = W ^ n
  eq_smul_of_fix : ∀ N, boost W N = N → N = N.1 • corner₀

/-- The cusp of the loop round the puncture. -/
def cusp₀ : Cusp commutator₀ where
  strip := cuspStrip
  coord_snd _ _ := rfl
  boost_corner := by
    simp only [commutator₀, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
    norm_num [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply,
      corner₀]
  eq_zpow_of_fix := eq_zpow_of_fix_corner
  eq_smul_of_fix N hN := by
    simp only [commutator₀, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply] at hN
    simp [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply,
      Prod.ext_iff] at hN
    obtain ⟨h1, h2, h3⟩ := hN
    simp [corner₀, Prod.ext_iff]
    constructor <;> linarith

namespace Cusp

variable {W W' : FreeGroup (Fin 2)} (P : Cusp W) (P' : Cusp W')

/-- The cusp of the inverse. -/
def reverse : Cusp W⁻¹ where
  strip := P.strip.reverse
  coord_snd := P.coord_snd
  boost_corner := by
    conv_lhs => rw [← P.boost_corner]
    rw [boost_inv_boost]
  eq_zpow_of_fix g hg := by
    obtain ⟨n, hn⟩ := P.eq_zpow_of_fix g hg
    exact ⟨-n, by rw [hn, inv_zpow, zpow_neg, inv_inv]⟩
  eq_smul_of_fix N hN := P.eq_smul_of_fix N (by
    conv_lhs => rw [← hN]
    rw [boost_boost_inv])

/-- The height along a graph. -/
theorem height_line (σ : ℝ → ℝ) (t : ℝ) : height (P.strip.line σ t) = σ t := by
  rw [← P.coord_snd (P.strip.line σ t) (P.strip.mem_disc _), P.strip.coord_line]

/-- Deep graphs over horocycles meet only along translations that fix the vertex, at equal
height. -/
theorem of_meet {σ σ' : ℝ → ℝ} (h : ∀ t, σ t < -1) (h' : ∀ t, σ' t < -1) {g : FreeGroup (Fin 2)}
    {s t : ℝ} (e : P.strip.line σ s = act g (P'.strip.line σ' t)) :
    boost g corner₀ = corner₀ ∧ σ s = σ' t := by
  have hg : boost g corner₀ = corner₀ :=
    boost_corner_of_height_lt (P'.strip.mem_disc (t, σ' t))
      (show height (P'.strip.line σ' t) < -1 by rw [P'.height_line]; exact h' t)
      (show height (act g (P'.strip.line σ' t)) < -1 by rw [← e, P.height_line]; exact h s)
  refine ⟨hg, ?_⟩
  have := congrArg height e
  rwa [P.height_line, height_act hg (show P'.strip.line σ' t ∈ disc from P'.strip.mem_disc _),
    P'.height_line] at this

/-- A deep horocycle and a graph cross transversely where the graph has a slope. -/
theorem cross_ne_zero {σ : ℝ → ℝ} {c : ℝ} (hσ : ContDiff ℝ ∞ σ) {g : FreeGroup (Fin 2)}
    (hg : boost g corner₀ = corner₀) {s t : ℝ}
    (e : P.strip.line σ s = act g (P'.strip.line (fun _ => c) t)) (hd : deriv σ s ≠ 0) :
    cross (deriv (fun u => proj (P.strip.line σ u)) s)
      (deriv (fun u => proj (P'.strip.line (fun _ => c) u)) t) ≠ 0 := by
  rw [← Axis.deriv_proj_act (M := P'.strip.line fun _ => c) (fun u => P'.strip.mem_disc _) g t]
  have hd' : ∀ u, P'.strip.line (fun _ => c) u ∈ disc := fun u => P'.strip.mem_disc _
  have hM : DifferentiableAt ℝ (fun u => act g (P'.strip.line (fun _ => c) u)) t :=
    ((exists_hasFDerivAt_act g (hd' t)).1.differentiableAt (by simp)).comp t
      ((P'.strip.contDiff_line contDiff_const).differentiable (by simp) t)
  refine cross_deriv_proj_comp_ne_zero ((P.strip.contDiff_line hσ).differentiable (by simp) s) hM
    (P.strip.mem_disc _) e ?_ (F := fun z => (P.strip.coord z).2)
    ((P.strip.contDiffAt_coord _ (P.strip.mem_disc _)).snd.differentiableAt (by simp)) ?_ ?_
  · exact (P'.strip.conj g).deriv_line_ne_zero contDiff_const t
  · simpa [Strip.coord_line] using hd
  · have h1 : ∀ u, (P.strip.coord (act g (P'.strip.line (fun _ => c) u))).2 = c := fun u => by
      rw [P.coord_snd _ (act_mem_disc g (hd' u)), height_act hg (hd' u), P'.height_line]
    simp only [h1, deriv_const]

/-- Deep graphs over horocycles are tight. -/
theorem isTightLine {σ : ℝ → ℝ} (hσ : Continuous σ) (hp : Function.Periodic σ 1)
    (h : ∀ t, σ t < -1) : IsTightLine W (P.strip.line σ) :=
  ⟨P.strip.isEquivariantCurve_line hσ hp, P.strip.line_injective σ, fun g hg _ _ e => by
    obtain ⟨n, hn⟩ := P.eq_zpow_of_fix g (P.of_meet P h h e).1
    exact absurd hn (hg n)⟩

/-- Conjugating one of two loops round the puncture to the other, possibly inverted, fixes the
vertex. -/
theorem boost_corner_of_conj (P : Cusp W) {g : FreeGroup (Fin 2)}
    (h : W = g * W' * g⁻¹ ∨ W = g * W'⁻¹ * g⁻¹) (hP' : boost W' corner₀ = corner₀) :
    boost g corner₀ = corner₀ := by
  refine boost_corner_of_smul (P.eq_smul_of_fix _ ?_)
  have hi : boost W'⁻¹ corner₀ = corner₀ := by
    conv_lhs => rw [← hP']
    rw [boost_inv_boost]
  rcases h with rfl | rfl <;> rw [boost_mul_apply, boost_mul_apply, boost_inv_boost]
  · rw [hP']
  · rw [hi]

end Cusp

/-- An element round the puncture is conjugate to one with a cusp. -/
theorem exists_cusp_of_isPeripheral {W : FreeGroup (Fin 2)} (h : IsPeripheral W) :
    ∃ W₀, ConjClasses.mk W = ConjClasses.mk W₀ ∧ Nonempty (Cusp W₀) := by
  obtain ⟨g, rfl | rfl⟩ := h
  · exact ⟨commutator₀, (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩)).symm, ⟨cusp₀⟩⟩
  · exact ⟨commutator₀⁻¹, (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩)).symm,
      ⟨cusp₀.reverse⟩⟩

end BorderedFloer.CurvePosition
