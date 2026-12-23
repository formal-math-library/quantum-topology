/-
Lifts with linked ends meet.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Developing
import Canon.Lemmas.BorderedFloer.CurvePosition.Axis
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lifts with linked ends meet

A curve in the disc that a hyperbolic element shifts by one period stays at bounded distance from
the axis and runs from one of its ends to the other.  If the axes of two such elements cross, the
curves meet: otherwise the direction from one to the other would give a map of a square to the
punctured plane that winds once round on the boundary.

## Main results

* `BorderedFloer.CurvePosition.exists_zero_of_boundary`: the winding lemma.
* `BorderedFloer.CurvePosition.exists_meet`: equivariant curves along crossing axes meet.
-/

open Set Filter Topology Real

noncomputable section

namespace BorderedFloer.CurvePosition

/-! ### The winding lemma -/

/-- The point of the boundary of the unit square in the direction `θ`. -/
def boundaryPoint (θ : ℝ) : ℝ × ℝ :=
  (max |cos θ| |sin θ|)⁻¹ • (cos θ, sin θ)

/-- One of sine and cosine is not zero. -/
theorem max_abs_cos_sin_pos (θ : ℝ) : 0 < max |cos θ| |sin θ| := by
  by_contra hc
  rw [not_lt, max_le_iff] at hc
  have := Real.sin_sq_add_cos_sq θ
  rw [abs_nonpos_iff.1 hc.1, abs_nonpos_iff.1 hc.2] at this
  norm_num at this

/-- The boundary point lies on the boundary. -/
theorem boundaryPoint_mem (θ : ℝ) :
    max |(boundaryPoint θ).1| |(boundaryPoint θ).2| = 1 := by
  have h := max_abs_cos_sin_pos θ
  simp only [boundaryPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos h]
  rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']

/-- The boundary point is continuous in the direction. -/
theorem continuous_boundaryPoint : Continuous boundaryPoint :=
  ((continuous_cos.abs.max continuous_sin.abs).inv₀ fun θ => (max_abs_cos_sin_pos θ).ne').smul
    (continuous_cos.prodMk continuous_sin)

/-- Opposite directions have opposite boundary points. -/
theorem boundaryPoint_add_pi (θ : ℝ) : boundaryPoint (θ + π) = -boundaryPoint θ := by
  rw [boundaryPoint, boundaryPoint, cos_add_pi, sin_add_pi, abs_neg, abs_neg, ← smul_neg,
    Prod.neg_mk]

/-- The truncation to the unit interval. -/
def clampUnit (r : ℝ) : ℝ :=
  max 0 (min 1 r)

/-- The winding lemma: a continuous map of the square which on the boundary can be pushed straight,
without passing zero, to a linear bijection about an inner point has a zero. -/
theorem exists_zero_of_boundary {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F)
    (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (hA : Function.Injective A) {z₀ : ℝ × ℝ}
    (hz₀ : max |z₀.1| |z₀.2| < 1)
    (h : ∀ x : ℝ × ℝ, max |x.1| |x.2| = 1 → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • F x + u • A (x - z₀) ≠ 0) :
    ∃ x : ℝ × ℝ, max |x.1| |x.2| ≤ 1 ∧ F x = 0 := by
  by_contra hno
  push Not at hno
  set c : ℕ → ℝ → ℝ := fun i r => clampUnit (r - i)
  have hc : ∀ i, Continuous (c i) := fun i =>
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hc01 : ∀ i r, c i r ∈ Icc (0 : ℝ) 1 := fun i r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set K : ℝ × ℝ → ℝ × ℝ := fun x =>
    (1 - c 1 x.1) • F (c 0 x.1 • boundaryPoint x.2) +
      c 1 x.1 • A (boundaryPoint x.2 - (1 - c 2 x.1) • z₀)
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hKc : Continuous K := by
    have hb : Continuous fun x : ℝ × ℝ => boundaryPoint x.2 :=
      continuous_boundaryPoint.comp continuous_snd
    exact ((continuous_const.sub ((hc 1).comp continuous_fst)).smul
      (hF.comp (((hc 0).comp continuous_fst).smul hb))).add
      (((hc 1).comp continuous_fst).smul (hAc.comp
        (hb.sub ((continuous_const.sub ((hc 2).comp continuous_fst)).smul continuous_const))))
  have hK0 : ∀ x, K x ≠ 0 := by
    intro x
    have hb := boundaryPoint_mem x.2
    rcases lt_trichotomy x.1 1 with hx | hx | hx
    · have e1 : c 1 x.1 = 0 := by
        simp only [c, clampUnit]
        push_cast
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp only [K, e1, sub_zero, one_smul, zero_smul, add_zero]
      refine hno _ ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
        abs_of_nonneg (hc01 0 x.1).1]
      rw [← mul_max_of_nonneg _ _ (hc01 0 x.1).1, hb, mul_one]
      exact (hc01 0 x.1).2
    all_goals
      have e0 : c 0 x.1 = 1 := by
        simp only [c, clampUnit]
        push_cast
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      by_cases h2 : c 1 x.1 = 1
      · simp only [K, h2, sub_self, zero_smul, one_smul, zero_add]
        refine fun e => ?_
        rw [← map_zero A] at e
        have e' := sub_eq_zero.1 (hA e)
        have h1 := hc01 2 x.1
        rw [e'] at hb
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ 1 - c 2 x.1 by linarith [h1.2])] at hb
        rw [← mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 1 - c 2 x.1 by linarith [h1.2])] at hb
        nlinarith [h1.1, le_trans (abs_nonneg z₀.1) (le_max_left _ |z₀.2|)]
      · have e2 : c 2 x.1 = 0 := by
          simp only [c, clampUnit] at h2 ⊢
          push_cast at h2 ⊢
          have : x.1 < 2 := by
            by_contra hge
            exact h2 (by rw [min_eq_left (by linarith), max_eq_right zero_le_one])
          rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
        simp only [K, e0, e2, sub_zero, one_smul]
        exact h _ hb _ (hc01 1 x.1)
  set KC : ℝ × ℝ → ℂ := fun x => Complex.equivRealProdCLM.symm (K x)
  have hKC : Continuous KC := Complex.equivRealProdCLM.symm.continuous.comp hKc
  have hKC0 : ∀ x, KC x ≠ 0 := fun x e => hK0 x
    (Complex.equivRealProdCLM.symm.injective (e.trans (map_zero _).symm))
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Complex.exp z = KC (0, 0) :=
    ⟨_, Complex.exp_log (hKC0 _)⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨KC, hKC⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0, 0)) (e₀ := z) hz fun x => hKC0 x
  have hL' : ∀ x, Complex.exp (L x) = KC x := fun x => congrFun hL x
  have hKneg : ∀ θ, KC (3, θ + π) = -KC (3, θ) := fun θ => by
    have e1 : c 1 3 = 1 := by norm_num [c, clampUnit]
    have e2 : c 2 3 = 1 := by norm_num [c, clampUnit]
    simp only [KC, K, e1, e2, sub_self, zero_smul, sub_zero, one_smul, zero_add]
    rw [boundaryPoint_add_pi, map_neg, map_neg]
  have hKper : ∀ r θ, KC (r, θ + 2 * π) = KC (r, θ) := fun r θ => by
    have e : boundaryPoint (θ + 2 * π) = boundaryPoint θ := by
      rw [show θ + 2 * π = θ + π + π by ring, boundaryPoint_add_pi, boundaryPoint_add_pi, neg_neg]
    simp only [KC, K, e]
  have hint : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (f g : X → ℂ),
      Continuous f → Continuous g → (∀ x, Complex.exp (f x) = Complex.exp (g x)) →
      ∀ x y, f x - g x = f y - g y := by
    intro X _ _ f g hf hg he x y
    have hloc : IsLocallyConstant fun x => f x - g x := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
      have hpos : (0 : ℝ) < 2 * π := by positivity
      filter_upwards [(hf.sub hg).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (f a - g a) hpos)] with b hb
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he b)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he a)
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, Pi.sub_apply, hn, hm,
        add_sub_cancel_left] at hb ⊢
      have hnm : n = m := by
        rw [← sub_mul, norm_mul, ← Int.cast_sub, Complex.norm_intCast] at hb
        have hnorm : ‖(2 : ℂ) * π * Complex.I‖ = 2 * π := by
          simp [abs_of_pos Real.pi_pos]
        rw [hnorm] at hb
        have : |((n - m : ℤ) : ℝ)| < 1 := by
          nlinarith [abs_nonneg ((n - m : ℤ) : ℝ)]
        have h0 : |n - m| < 1 := by exact_mod_cast this
        linarith [Int.abs_lt_one_iff.1 h0]
      rw [hnm]
    exact hloc.apply_eq_of_preconnectedSpace x y
  have hperiod := hint (X := ℝ × ℝ) (fun x => L (x.1, x.2 + 2 * π)) L
    (L.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) L.continuous
    fun x => by rw [hL', hL', hKper]
  have hzero := hint (X := ℝ) (fun θ => L ((0 : ℝ), θ)) (fun _ => L (0, 0))
    (L.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const fun θ => by
      rw [hL', hL']
      have e0 : c 0 0 = 0 := by simp [c, clampUnit]
      have e1 : c 1 0 = 0 := by simp [c, clampUnit]
      simp [KC, K, e0, e1]
  have hhalf := hint (X := ℝ) (fun θ => L ((3 : ℝ), θ + π)) (fun θ => L (3, θ) + π * Complex.I)
    (L.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const)))
    ((L.continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const) fun θ => by
      rw [Complex.exp_add, hL', hL', Complex.exp_pi_mul_I, hKneg, mul_neg_one]
  have h1 := hperiod (3, 0) (0, 0)
  have h2 := hzero (2 * π) 0
  have h3 := hhalf π 0
  simp only [zero_add] at h1 h2 h3
  rw [sub_self] at h2
  rw [sub_eq_zero.1 (h2 : L (0, 2 * π) - L (0, 0) = 0), sub_self] at h1
  rw [show π + π = 2 * π by ring, sub_eq_zero.1 h1] at h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L (3, π)) = Complex.exp (L (3, 0) + π * Complex.I) by
      rw [Complex.exp_add, hL', hL', Complex.exp_pi_mul_I, mul_neg_one, ← hKneg, zero_add])
  rw [hn] at h3
  have h4 := congrArg Complex.im h3
  simp at h4
  have : ((2 * n + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 this with h5 | h5
  · have h6 : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h5
    omega
  · exact Real.pi_ne_zero h5

/-! ### Conjugate axes and ends -/

namespace Axis

variable {W : FreeGroup (Fin 2)} (A : Axis W)

/-- The axis of a conjugate. -/
def conj (g : FreeGroup (Fin 2)) : Axis (g * W * g⁻¹) where
  e := boost g A.e
  f := boost g A.f
  h := boost g A.h
  ℓ := A.ℓ
  N := boost g A.N
  size := A.size
  form_ee := by rw [form_boost, A.form_ee]
  form_ff := by rw [form_boost, A.form_ff]
  form_hh := by rw [form_boost, A.form_hh]
  form_ef := by rw [form_boost, A.form_ef]
  form_eh := by rw [form_boost, A.form_eh]
  form_fh := by rw [form_boost, A.form_fh]
  timelike_f := timelike_boost g A.timelike_f
  cr_ef := by rw [cr_boost, A.cr_ef, map_smul]
  ℓ_ne := A.ℓ_ne
  boost_e := by rw [boost_mul_apply, boost_mul_apply, boost_inv_boost, A.boost_e]
  boost_f := by
    rw [boost_mul_apply, boost_mul_apply, boost_inv_boost, A.boost_f, map_add, map_smul, map_smul]
  boost_h := by
    rw [boost_mul_apply, boost_mul_apply, boost_inv_boost, A.boost_h, map_add, map_smul, map_smul]
  integral := isIntegral_boost g A.integral
  size_pos := A.size_pos
  N_eq := by rw [A.N_eq, map_smul]

/-- The null vectors of the two ends. -/
def endVector (θ : ℝ) : Space :=
  A.f + θ • A.h

/-- The sign of the translation length. -/
def dir : ℝ :=
  A.ℓ / |A.ℓ|

/-- The sign is one or minus one. -/
theorem dir_sq : A.dir * A.dir = 1 := by
  rw [dir, div_mul_div_comm, abs_mul_abs_self]
  exact div_self (mul_ne_zero A.ℓ_ne A.ℓ_ne)

/-- An end vector is future null and orthogonal to the normal. -/
theorem endVector_null {θ : ℝ} (hθ : θ * θ = 1) :
    0 < (A.endVector θ).1 ∧ form (A.endVector θ) (A.endVector θ) = 0 ∧
      form (A.endVector θ) A.e = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hf := A.timelike_f.1
    have h2 := A.form_hh
    have h1 := A.form_ff
    have h0 := A.form_fh
    simp only [form] at h0 h1 h2
    have key : (2 * A.f.1 * A.h.1) ^ 2 ≤ (2 * A.f.1 ^ 2 - 1) * (2 * A.h.1 ^ 2 + 1) := by
      rw [show 2 * A.f.1 * A.h.1 = A.f.2.1 * A.h.2.1 + A.f.2.2 * A.h.2.2 by linarith,
        show 2 * A.f.1 ^ 2 - 1 = A.f.2.1 ^ 2 + A.f.2.2 ^ 2 by linarith,
        show 2 * A.h.1 ^ 2 + 1 = A.h.2.1 ^ 2 + A.h.2.2 ^ 2 by linarith]
      nlinarith [sq_nonneg (A.f.2.1 * A.h.2.2 - A.f.2.2 * A.h.2.1)]
    have hlt : A.h.1 ^ 2 < A.f.1 ^ 2 := by linarith
    have := abs_lt_of_sq_lt_sq hlt hf.le
    simp [endVector]
    rcases mul_self_eq_one_iff.1 hθ with rfl | rfl <;> linarith [le_abs_self A.h.1, neg_abs_le A.h.1]
  · simp [endVector, form_add_left, form_add_right, form_smul_left, form_smul_right, A.form_ff,
      A.form_hh, A.form_fh, form_comm A.h A.f]
    linarith
  · simp [endVector, form_add_left, form_smul_left, form_comm A.f A.e, form_comm A.h A.e,
      A.form_ef, A.form_eh]

/-- The point of an end. -/
def endPoint (θ : ℝ) : ℝ × ℝ :=
  pr (A.endVector θ)

/-- The iterates of a point of the disc tend to the ends. -/
theorem tendsto_act_zpow {p : ℝ × ℝ} (hp : p ∈ disc) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun n : ℕ => act (W ^ (σ * n)) p) atTop (𝓝 (A.endPoint (σ * A.dir))) := by
  set x : Space := (1, p)
  set P := form x A.f
  set R := form x A.h
  set S := form x A.e
  set θ : ℝ := σ * A.dir
  have hθ : θ * θ = 1 := by
    rcases hσ with rfl | rfl <;> simp [θ, A.dir_sq]
  set Φ : ℝ → ℝ → Space := fun a κ =>
    P • (A.f + a • A.h) - R • (a • A.f + A.h) - (S * κ) • A.e
  have hev : ∀ n : ℕ, act (W ^ (σ * n)) p =
      pr (Φ (tanh (A.ℓ * (σ * n : ℤ))) (cosh (A.ℓ * (σ * n : ℤ)))⁻¹) := fun n => by
    obtain ⟨he, hpt⟩ := A.boost_zpow (σ * n)
    set u := A.ℓ * ((σ * n : ℤ) : ℝ)
    have e : boost (W ^ (σ * (n : ℤ))) x = cosh u • Φ (tanh u) (cosh u)⁻¹ := by
      conv_lhs => rw [A.decompose x]
      rw [map_sub, map_sub, map_smul, map_smul, map_smul, he, A.boost_h_of_shift hpt, ← A.pt_zero,
        hpt, zero_add]
      simp only [Φ, pt, tanh_eq_sinh_div_cosh, mul_zero, cosh_zero, sinh_zero, one_smul, zero_smul,
        add_zero, u]
      have := (cosh_pos (A.ℓ * ((σ * n : ℤ) : ℝ))).ne'
      match_scalars <;> field_simp <;> simp only [P, R, S] <;> ring
    rw [show act (W ^ (σ * (n : ℤ))) p = pr (boost (W ^ (σ * (n : ℤ))) x) from rfl, e,
      pr_smul (cosh_pos u).ne']
  have hval : Φ θ 0 = (P - θ * R) • A.endVector θ := by
    simp only [Φ, endVector, mul_zero, zero_smul, sub_zero]
    match_scalars
    · ring
    · linear_combination R * hθ
  obtain ⟨hpos, hnull, -⟩ := A.endVector_null hθ
  have hPR : 0 < P - θ * R := by
    have hx : Timelike x := mem_disc_iff.1 hp
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hx
    have h1 := hle (A.endVector θ) ⟨hpos, hnull.ge⟩
    have h2 : form (A.endVector θ) x = P + θ * R := by
      simp [endVector, form_add_left, form_smul_left, form_comm A.f x, form_comm A.h x, P, R]
    have h3 := hle (A.endVector (-θ)) ⟨(A.endVector_null (θ := -θ) (by linarith)).1,
      (A.endVector_null (θ := -θ) (by linarith)).2.1.ge⟩
    have h4 : form (A.endVector (-θ)) x = P - θ * R := by
      simp only [endVector, form_add_left, form_smul_left, form_comm A.f x, form_comm A.h x, P, R]
      ring
    nlinarith [(A.endVector_null (θ := -θ) (by linarith)).1]
  have hcont : ContinuousAt (fun ak : ℝ × ℝ => pr (Φ ak.1 ak.2)) (θ, 0) := by
    have hΦ : Continuous fun ak : ℝ × ℝ => Φ ak.1 ak.2 := by simp only [Φ]; fun_prop
    have hne : (Φ θ 0).1 ≠ 0 := by rw [hval]; simp; exact ⟨hPR.ne', hpos.ne'⟩
    exact ((hΦ.fst.continuousAt).inv₀ hne).smul hΦ.snd.continuousAt
  have hlim : Tendsto (fun n : ℕ => (A.ℓ * ((σ * n : ℤ) : ℝ))) atTop
      (if 0 < θ then atTop else atBot) := by
    have e : ∀ n : ℕ, A.ℓ * ((σ * n : ℤ) : ℝ) = (θ * |A.ℓ|) * n := fun n => by
      simp only [θ, dir]
      push_cast
      field_simp [abs_ne_zero.2 A.ℓ_ne]
    simp only [e]
    rcases mul_self_eq_one_iff.1 hθ with h | h <;> rw [h]
    · rw [if_pos one_pos, one_mul]
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (abs_pos.2 A.ℓ_ne)
    · rw [if_neg (by norm_num)]
      exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by simp [abs_pos.2 A.ℓ_ne])
  have htan : Tendsto (fun n : ℕ => ((tanh (A.ℓ * ((σ * n : ℤ) : ℝ))),
      (cosh (A.ℓ * ((σ * n : ℤ) : ℝ)))⁻¹)) atTop (𝓝 (θ, 0)) := by
    have hc : Tendsto (fun n : ℕ => (cosh (A.ℓ * ((σ * n : ℤ) : ℝ)))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      have habs : Tendsto (fun n : ℕ => |A.ℓ * ((σ * n : ℤ) : ℝ)|) atTop atTop := by
        rcases mul_self_eq_one_iff.1 hθ with h | h <;> rw [h] at hlim
        · rw [if_pos one_pos] at hlim
          exact tendsto_abs_atTop_atTop.comp hlim
        · rw [if_neg (by norm_num)] at hlim
          exact tendsto_abs_atBot_atTop.comp hlim
      refine tendsto_atTop_mono (fun n => ?_) habs
      rw [← cosh_abs (A.ℓ * ((σ * n : ℤ) : ℝ))]
      exact (self_le_sinh_iff.2 (abs_nonneg _)).trans (sinh_lt_cosh _).le
    refine Tendsto.prodMk_nhds ?_ hc
    have key : ∀ u : ℝ, tanh u = (1 - exp (-u) * (cosh u)⁻¹) := fun u => by
      rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh, eq_sub_iff_add_eq, ← div_eq_mul_inv, ← add_div,
        add_sub_cancel, div_self (cosh_pos u).ne']
    have key' : ∀ u : ℝ, tanh u = (-1 + exp u * (cosh u)⁻¹) := fun u => by
      rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh, neg_add_eq_sub, ← div_eq_mul_inv, add_div,
        div_self (cosh_pos u).ne', add_sub_cancel_left]
    rcases mul_self_eq_one_iff.1 hθ with h | h <;> rw [h] at hlim ⊢
    · rw [if_pos one_pos] at hlim
      simp only [key]
      simpa using (((tendsto_exp_neg_atTop_nhds_zero.comp hlim).mul hc).const_sub 1)
    · rw [if_neg (by norm_num)] at hlim
      simp only [key']
      simpa using (((tendsto_exp_atBot.comp hlim).mul hc).const_add (-1 : ℝ))
  have hfin := hcont.tendsto.comp htan
  have hend : pr (Φ θ 0) = A.endPoint θ := by rw [hval, pr_smul hPR.ne', endPoint]
  rw [Function.comp_def] at hfin
  simp only [hend] at hfin
  exact hfin.congr fun n => (hev n).symm

/-- An equivariant curve stays in a horn round the axis. -/
theorem exists_bound_form_e {L : ℝ → ℝ × ℝ} (hL : IsEquivariantCurve W L) :
    ∃ C : ℝ, ∀ t, form (1, L t) A.e ^ 2 ≤ C * form (1, L t) (1, L t) := by
  set ρ : ℝ → ℝ := fun t => form (1, L t) A.e ^ 2 / form (1, L t) (1, L t)
  have hpos : ∀ t, 0 < form (1, L t) (1, L t) := fun t => (mem_disc_iff.1 (hL.2.1 t)).2
  have hcont : Continuous ρ := by
    have hx : Continuous fun t => ((1 : ℝ), L t) := continuous_const.prodMk hL.1
    have hf : ∀ {g g' : ℝ → Space}, Continuous g → Continuous g' →
        Continuous fun t => form (g t) (g' t) := fun hg hg' => by unfold form; fun_prop
    exact ((hf hx continuous_const).pow 2).div (hf hx hx) fun t => (hpos t).ne'
  have hper : Function.Periodic ρ 1 := fun t => by
    have ht := timelike_boost W (mem_disc_iff.1 (hL.2.1 t))
    have e : ((1 : ℝ), L (t + 1)) = (boost W (1, L t)).1⁻¹ • boost W (1, L t) := by
      rw [hL.2.2, Prod.ext_iff]
      exact ⟨by simp [ht.1.ne'], rfl⟩
    simp only [ρ, e, form_smul_left, form_smul_right]
    conv_lhs => arg 1; rw [← A.boost_e, form_boost]
    rw [form_boost]
    field_simp [ht.1.ne']
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous one_ne_zero hcont).bddAbove
  exact ⟨C, fun t => (div_le_iff₀ (hpos t)).1 (hC ⟨t, rfl⟩)⟩

/-- The lines through the axes cross inside the disc when the axes are linked. -/
theorem exists_common_pt {W' : FreeGroup (Fin 2)} (A' : Axis W') (h : |form A.e A'.e| < 1) :
    ∃ t t', A.pt t = A'.pt t' := by
  set P := form A'.e A.f
  set R := -form A'.e A.h
  have hγ : form A'.e A.e ^ 2 < 1 := by
    rw [form_comm, ← sq_abs]
    nlinarith [abs_nonneg (form A.e A'.e)]
  have hPR : P ^ 2 < R ^ 2 := by
    have h1 := A.form_eq A'.e A'.e
    rw [A'.form_ee] at h1
    nlinarith
  have hR : R ≠ 0 := fun hc => by rw [hc] at hPR; nlinarith [sq_nonneg P]
  set d := √(R ^ 2 - P ^ 2)
  have hd : 0 < d := sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = R ^ 2 - P ^ 2 := sq_sqrt (by linarith)
  obtain ⟨r, hr, hRr⟩ : ∃ r : ℝ, r * r = 1 ∧ r * R = |R| := by
    rcases abs_cases R with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, by norm_num, by rw [e, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [e, neg_one_mul]⟩
  set u := arsinh (P * r / d)
  refine ⟨u / A.ℓ, ?_⟩
  set v := A.pt (u / A.ℓ)
  have hv : form v A'.e = 0 := by
    have hc : cosh u = |R| / d := by
      rw [cosh_arsinh, sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, hd2,
        sq_abs]
      have : R ^ 2 - P ^ 2 ≠ 0 := by linarith
      field_simp
      linear_combination P ^ 2 * hr
    simp only [v, pt, mul_div_cancel₀ _ A.ℓ_ne, form_add_left, form_smul_left,
      form_comm A.f A'.e, form_comm A.h A'.e]
    rw [hc, sinh_arsinh, ← hRr]
    show r * R / d * P + P * r / d * form A'.e A.h = 0
    rw [show form A'.e A.h = -R by simp [R]]
    ring_nf
  have hvv := A'.form_eq v v
  rw [hv, A.form_pt_pt] at hvv
  have hvd := A'.decompose v
  rw [hv, zero_smul, sub_zero] at hvd
  have ha : 0 < form v A'.f := by
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le A'.timelike_f
    exact lt_of_lt_of_le (mul_pos hc (A.timelike_pt _).1)
      (hle v ⟨(A.timelike_pt _).1, (A.timelike_pt _).2.le⟩)
  refine ⟨arsinh (-form v A'.h) / A'.ℓ, ?_⟩
  have hc : cosh (arsinh (-form v A'.h)) = form v A'.f := by
    rw [cosh_arsinh, sqrt_eq_iff_eq_sq (by positivity) ha.le]
    nlinarith
  simp only [pt, mul_div_cancel₀ _ A'.ℓ_ne, hc, sinh_arsinh, neg_smul, ← sub_eq_add_neg]
  exact hvd

/-- The point of the axis lies on the chord between the ends, strictly inside. -/
theorem exists_pr_pt_eq (t : ℝ) : ∃ a ∈ Ioo (0 : ℝ) 1,
    pr (A.pt t) = (1 - a) • A.endPoint (-A.dir) + a • A.endPoint A.dir := by
  obtain ⟨h1, -, -⟩ := A.endVector_null A.dir_sq
  obtain ⟨h2, -, -⟩ := A.endVector_null (θ := -A.dir) (by rw [neg_mul_neg, A.dir_sq])
  set u := A.ℓ * t
  set θ := A.dir
  set w₁ := (cosh u + θ * sinh u) / 2
  set w₂ := (cosh u - θ * sinh u) / 2
  have hw : 0 < w₁ ∧ 0 < w₂ := by
    have := sinh_lt_cosh u
    have := sinh_lt_cosh (-u)
    rw [sinh_neg, cosh_neg] at this
    rcases mul_self_eq_one_iff.1 A.dir_sq with h | h <;> simp only [w₁, w₂, θ, h] <;>
      constructor <;> linarith
  have e : A.pt t = w₁ • A.endVector θ + w₂ • A.endVector (-θ) := by
    simp only [pt, endVector, w₁, w₂]
    match_scalars
    · field_simp; ring
    · have := A.dir_sq
      field_simp
      linear_combination -(2 * sinh u) * this
  set T₁ := w₁ * (A.endVector θ).1
  set T₂ := w₂ * (A.endVector (-θ)).1
  have hT₁ : 0 < T₁ := mul_pos hw.1 h1
  have hT₂ : 0 < T₂ := mul_pos hw.2 h2
  refine ⟨T₁ / (T₁ + T₂), ⟨div_pos hT₁ (by linarith), ?_⟩, ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · rw [e, endPoint, endPoint, pr, pr, pr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst,
      Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    have hT : T₁ + T₂ ≠ 0 := by linarith
    have k1 : T₁ / (T₁ + T₂) * (A.endVector θ).1⁻¹ = (T₁ + T₂)⁻¹ * w₁ := by
      rw [div_eq_inv_mul, mul_assoc, show T₁ * (A.endVector θ).1⁻¹ = w₁ from
        mul_inv_cancel_right₀ h1.ne' w₁]
    have k2 : (1 - T₁ / (T₁ + T₂)) * (A.endVector (-θ)).1⁻¹ = (T₁ + T₂)⁻¹ * w₂ := by
      rw [show 1 - T₁ / (T₁ + T₂) = T₂ / (T₁ + T₂) by
        rw [eq_div_iff hT, sub_mul, div_mul_cancel₀ _ hT]; ring, div_eq_inv_mul, mul_assoc,
        show T₂ * (A.endVector (-θ)).1⁻¹ = w₂ from mul_inv_cancel_right₀ h2.ne' w₂]
    rw [smul_smul, smul_smul, k1, k2]
    show (T₁ + T₂)⁻¹ • _ = _
    module

end Axis

/-- The support functional of a point of the circle. -/
def support (b q : ℝ × ℝ) : ℝ :=
  b.1 * q.1 + b.2 * q.2

/-- A point of the closed disc with support two is the point of the circle itself. -/
theorem eq_of_two_le_support {b q : ℝ × ℝ} (hb : b.1 ^ 2 + b.2 ^ 2 = 2)
    (hq : q.1 ^ 2 + q.2 ^ 2 ≤ 2) (h : 2 ≤ support b q) : q = b := by
  simp only [support] at h
  have h0 : (q.1 - b.1) ^ 2 + (q.2 - b.2) ^ 2 ≤ 0 := by nlinarith
  exact Prod.ext (by nlinarith [sq_nonneg (q.1 - b.1), sq_nonneg (q.2 - b.2)])
    (by nlinarith [sq_nonneg (q.1 - b.1), sq_nonneg (q.2 - b.2)])

/-- An end point lies on the circle and on the line of the axis. -/
theorem Axis.endPoint_spec {W : FreeGroup (Fin 2)} (A : Axis W) {θ : ℝ} (hθ : θ * θ = 1) :
    (A.endPoint θ).1 ^ 2 + (A.endPoint θ).2 ^ 2 = 2 ∧
      form (1, A.endPoint θ) A.e = 0 ∧ form (1, A.endPoint θ) (1, A.endPoint θ) = 0 := by
  obtain ⟨h0, h1, h2⟩ := A.endVector_null hθ
  have e : ((1 : ℝ), A.endPoint θ) = (A.endVector θ).1⁻¹ • A.endVector θ := by
    rw [Prod.ext_iff]
    exact ⟨by simp [h0.ne'], rfl⟩
  have h3 : form (1, A.endPoint θ) (1, A.endPoint θ) = 0 := by
    rw [e, form_smul_left, form_smul_right, h1]; ring
  refine ⟨?_, by rw [e, form_smul_left, h2, mul_zero], h3⟩
  simp only [form] at h3
  linarith

/-- The ends of one of two linked axes are off the other. -/
theorem Axis.form_endPoint_ne {W W' : FreeGroup (Fin 2)} (A : Axis W) (A' : Axis W')
    (h : |form A.e A'.e| < 1) {θ : ℝ} (hθ : θ * θ = 1) : form (1, A.endPoint θ) A'.e ≠ 0 := by
  intro h0
  have e := A.form_eq A'.e A'.e
  rw [A'.form_ee] at e
  obtain ⟨h1, -, -⟩ := A.endVector_null hθ
  have e' : form (A.endVector θ) A'.e = 0 := by
    rw [show A.endVector θ = (A.endVector θ).1 • ((1 : ℝ), A.endPoint θ) from (smul_pr h1.ne').symm,
      form_smul_left, h0, mul_zero]
  simp only [Axis.endVector, form_add_left, form_smul_left, form_comm A.f A'.e,
    form_comm A.h A'.e] at e'
  have hγ : form A'.e A.e ^ 2 < 1 := by
    rw [form_comm, ← sq_abs]
    nlinarith [abs_nonneg (form A.e A'.e)]
  have hsq : form A'.e A.f ^ 2 = form A'.e A.h ^ 2 := by
    have : form A'.e A.f = -θ * form A'.e A.h := by linarith
    rw [this]; linear_combination form A'.e A.h ^ 2 * hθ
  nlinarith

/-- A curve along one of two linked axes, and its ends, keep their distance from an end of the
other. -/
theorem exists_support_le {V V' : FreeGroup (Fin 2)} (B : Axis V) (B' : Axis V') {M : ℝ → ℝ × ℝ}
    (hM : IsEquivariantCurve V' M) (hlink : |form B.e B'.e| < 1) {θ : ℝ} (hθ : θ * θ = 1) :
    ∃ δ > 0, (∀ t, support (B.endPoint θ) (M t) ≤ 2 - δ) ∧
      ∀ θ' : ℝ, θ' * θ' = 1 → support (B.endPoint θ) (B'.endPoint θ') ≤ 2 - δ := by
  obtain ⟨C, hC⟩ := B'.exists_bound_form_e hM
  set S : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 2 ∧
    form (1, q) B'.e ^ 2 ≤ max C 0 * form (1, q) (1, q)}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c0 : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
      have c1 : Continuous fun q : ℝ × ℝ => form (1, q) B'.e ^ 2 := by simp only [form]; fun_prop
      have c2 : Continuous fun q : ℝ × ℝ => max C 0 * form (1, q) (1, q) := by
        simp only [form]; fun_prop
      exact (isClosed_le c0 continuous_const).inter (isClosed_le c1 c2)
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 2)).subset fun q hq => ?_
      have h2 : q.1 ^ 2 + q.2 ^ 2 ≤ 2 := hq.1
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs, max_le_iff]
      constructor <;> refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  have hMS : ∀ t, M t ∈ S := fun t => by
    have hd : (M t).1 ^ 2 + (M t).2 ^ 2 < 2 := hM.2.1 t
    refine ⟨hd.le, (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
    exact (mem_disc_iff.1 (hM.2.1 t)).2.le
  have hES : ∀ θ' : ℝ, θ' * θ' = 1 → B'.endPoint θ' ∈ S := fun θ' hθ' => by
    obtain ⟨e1, e2, e3⟩ := B'.endPoint_spec hθ'
    exact ⟨e1.le, by rw [e2, e3]; simp⟩
  have hc : Continuous (support (B.endPoint θ)) := by unfold support; fun_prop
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn ⟨M 0, hMS 0⟩ hc.continuousOn
  have hlt : support (B.endPoint θ) q < 2 := by
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨e1, -, e3⟩ := B.endPoint_spec hθ
    have := eq_of_two_le_support e1 hq.1 hge
    have h2 := hq.2
    rw [this, e3, mul_zero] at h2
    exact B.form_endPoint_ne B' hlink hθ (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h2 (sq_nonneg _)))
  refine ⟨2 - support (B.endPoint θ) q, by linarith, fun t => ?_, fun θ' hθ' => ?_⟩
  · linarith [show support (B.endPoint θ) (M t) ≤ support (B.endPoint θ) q from hmax (hMS t)]
  · linarith [show support (B.endPoint θ) (B'.endPoint θ') ≤ support (B.endPoint θ) q from
      hmax (hES θ' hθ')]

/-- An equivariant curve gets close to both ends at whole times. -/
theorem eventually_support_gt {V : FreeGroup (Fin 2)} (B : Axis V) {M : ℝ → ℝ × ℝ}
    (hM : IsEquivariantCurve V M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 2 - δ < support (B.endPoint B.dir) (M N) ∧
      2 - δ < support (B.endPoint (-B.dir)) (M (-N)) := by
  have hpos : ∀ N : ℕ, M N = act (V ^ (N : ℤ)) (M 0) ∧ M (-N) = act (V ^ (-(N : ℤ))) (M 0) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      constructor
      · push_cast
        rw [hM.2.2, ih.1, ← act_mul _ _ (hM.2.1 0), ← mul_self_zpow]
      · push_cast
        have e := hM.2.2 (-((k : ℝ) + 1))
        rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring, ih.2] at e
        have e2 := congrArg (act V⁻¹) e
        rw [← act_mul _ _ (hM.2.1 _), ← act_mul _ _ (hM.2.1 _), inv_mul_cancel, act_one] at e2
        rw [← e2, ← zpow_neg_one, ← zpow_add]
        congr 2
        ring
  have t1 := B.tendsto_act_zpow (hM.2.1 0) (σ := 1) (Or.inl rfl)
  have t2 := B.tendsto_act_zpow (hM.2.1 0) (σ := -1) (Or.inr rfl)
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at t1 t2
  have hsup : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 2 → {p | 2 - δ < support q p} ∈ 𝓝 q := by
    intro q hq
    refine (isOpen_lt continuous_const ?_).mem_nhds (by simp [support]; nlinarith)
    unfold support
    fun_prop
  filter_upwards [t1 (hsup _ (B.endPoint_spec B.dir_sq).1),
    t2 (hsup _ (B.endPoint_spec (θ := -B.dir) (by rw [neg_mul_neg, B.dir_sq])).1)] with N h1 h2
  exact ⟨by rw [(hpos N).1]; exact h1, by rw [(hpos N).2]; exact h2⟩

/-- The point of the chord between two points with the parameter `c ∈ [-1, 1]`. -/
def chord (p p' : ℝ × ℝ) (c : ℝ) : ℝ × ℝ :=
  ((1 - c) / 2) • p + ((1 + c) / 2) • p'

/-- The difference of the points of two crossing chords is a linear bijection about an inner
point. -/
theorem exists_linear_model {W W' : FreeGroup (Fin 2)} (A : Axis W) (A' : Axis W')
    (h : |form A.e A'.e| < 1) :
    ∃ (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (z₀ : ℝ × ℝ), Function.Injective T ∧ max |z₀.1| |z₀.2| < 1 ∧
      ∀ x : ℝ × ℝ, T (x - z₀) = chord (A.endPoint (-A.dir)) (A.endPoint A.dir) x.1 -
        chord (A'.endPoint (-A'.dir)) (A'.endPoint A'.dir) x.2 := by
  have h' : |form A'.e A.e| < 1 := by rwa [form_comm]
  have hm : -A.dir * -A.dir = 1 := by rw [neg_mul_neg, A.dir_sq]
  have hm' : -A'.dir * -A'.dir = 1 := by rw [neg_mul_neg, A'.dir_sq]
  obtain ⟨t₀, t₀', hmeet⟩ := A.exists_common_pt A' h
  obtain ⟨α, hα, eα⟩ := A.exists_pr_pt_eq t₀
  obtain ⟨β, hβ, eβ⟩ := A'.exists_pr_pt_eq t₀'
  have ea : form (1, A.endPoint (-A.dir)) A.e = 0 := (A.endPoint_spec hm).2.1
  have eb : form (1, A.endPoint A.dir) A.e = 0 := (A.endPoint_spec A.dir_sq).2.1
  have hab : A.endPoint (-A.dir) ≠ A.endPoint A.dir := fun hc => by
    have h7 := pr_mem_disc (A.timelike_pt t₀)
    rw [eα, hc, ← add_smul, sub_add_cancel, one_smul] at h7
    exact absurd h7 (not_lt.2 (A.endPoint_spec A.dir_sq).1.ge)
  have hb' : form (1, A'.endPoint A'.dir) A.e ≠ form (1, A'.endPoint (-A'.dir)) A.e := by
    intro hc
    have hh : form (1, pr (A'.pt t₀')) A.e = 0 := by
      rw [← hmeet]
      have ht := A.timelike_pt t₀
      rw [show ((1 : ℝ), pr (A.pt t₀)) = (A.pt t₀).1⁻¹ • A.pt t₀ by
        rw [Prod.ext_iff]; exact ⟨by simp [ht.1.ne'], rfl⟩, form_smul_left, A.form_pt_e, mul_zero]
    rw [eβ] at hh
    refine A'.form_endPoint_ne A h' hm' ?_
    simp only [form, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hh hc ⊢
    linear_combination hh - β * hc
  set a := A.endPoint (-A.dir)
  set b := A.endPoint A.dir
  set a' := A'.endPoint (-A'.dir)
  set b' := A'.endPoint A'.dir
  refine ⟨(LinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • (b - a)) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • (b' - a')), (2 * α - 1, 2 * β - 1), ?_, ?_,
    fun x => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply] at hx
    have f1 := congrArg (fun v : ℝ × ℝ => -(v.1 * A.e.2.1) - v.2 * A.e.2.2) hx
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at f1
    have hx2 : x.2 = 0 := by
      refine (mul_eq_zero.1 (?_ : x.2 * (form (1, b') A.e - form (1, a') A.e) = 0)).resolve_right
        (sub_ne_zero.2 hb')
      simp only [form] at ea eb ⊢
      linear_combination x.1 * eb - x.1 * ea - 2 * f1
    rw [hx2, zero_smul, sub_zero, smul_eq_zero, smul_eq_zero] at hx
    refine Prod.ext (hx.resolve_right fun hc => ?_) hx2
    rcases hc with hc | hc
    · norm_num at hc
    · exact hab (sub_eq_zero.1 hc).symm
  · simp only [max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hα.1], by linarith [hα.2]⟩, by linarith [hβ.1], by linarith [hβ.2]⟩
  · have e : (1 - α) • a + α • b = (1 - β) • a' + β • b' := by rw [← eα, ← eβ, hmeet]
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_sub, Prod.snd_sub, chord]
    linear_combination (norm := module) (-1 : ℝ) • e

/-- Support is additive on differences. -/
theorem support_sub (q p p' : ℝ × ℝ) : support q (p - p') = support q p - support q p' := by
  simp [support]; ring

/-- Near an end of one chord the segment from the difference of the curves to the difference of
the chords keeps off zero. -/
theorem ne_zero_of_support {q p p' s s' : ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : support q p' < support q p) (h' : support q s' < support q s) :
    (1 - u) • (p - p') + u • (s - s') ≠ 0 := by
  intro hz
  have hz' := congrArg (support q) hz
  have e : support q ((1 - u) • (p - p') + u • (s - s')) =
      (1 - u) * (support q p - support q p') + u * (support q s - support q s') := by
    simp [support]; ring
  rw [e, show support q 0 = 0 by simp [support]] at hz'
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0] at hz'; linarith
  · nlinarith [hu.2]

/-- The support on a chord is bounded by that at its two ends. -/
theorem support_chord_le {q p p' : ℝ × ℝ} {c m : ℝ} (hc : |c| ≤ 1) (h : support q p ≤ m)
    (h' : support q p' ≤ m) : support q (chord p p' c) ≤ m := by
  have e : support q (chord p p' c) = (1 - c) / 2 * support q p + (1 + c) / 2 * support q p' := by
    simp [support, chord]; ring
  rw [e]
  nlinarith [abs_le.1 hc]

/-- Two equivariant curves along linked axes meet. -/
theorem exists_meet {W W' : FreeGroup (Fin 2)} (A : Axis W) (A' : Axis W') {L L' : ℝ → ℝ × ℝ}
    (hL : IsEquivariantCurve W L) (hL' : IsEquivariantCurve W' L')
    (h : |form A.e A'.e| < 1) : ∃ s t, L s = L' t := by
  have h' : |form A'.e A.e| < 1 := by rwa [form_comm]
  set a := A.endPoint (-A.dir)
  set b := A.endPoint A.dir
  set a' := A'.endPoint (-A'.dir)
  set b' := A'.endPoint A'.dir
  have hm : -A.dir * -A.dir = 1 := by rw [neg_mul_neg, A.dir_sq]
  have hm' : -A'.dir * -A'.dir = 1 := by rw [neg_mul_neg, A'.dir_sq]
  obtain ⟨δa, hδa, ha1, ha2⟩ := exists_support_le A A' hL' h hm
  obtain ⟨δb, hδb, hb1, hb2⟩ := exists_support_le A A' hL' h A.dir_sq
  obtain ⟨δa', hδa', ha1', ha2'⟩ := exists_support_le A' A hL h' hm'
  obtain ⟨δb', hδb', hb1', hb2'⟩ := exists_support_le A' A hL h' A'.dir_sq
  obtain ⟨N, ⟨hNb, hNa⟩, hNb', hNa'⟩ := ((eventually_support_gt A hL (lt_min hδa hδb)).and
    (eventually_support_gt A' hL' (lt_min hδa' hδb'))).exists
  obtain ⟨T, z₀, hT, hz₀, hTz⟩ := exists_linear_model A A' h
  set F : ℝ × ℝ → ℝ × ℝ := fun x => L (x.1 * N) - L' (x.2 * N)
  have hF : Continuous F :=
    (hL.1.comp (continuous_fst.mul continuous_const)).sub
      (hL'.1.comp (continuous_snd.mul continuous_const))
  obtain ⟨x, -, hx⟩ := exists_zero_of_boundary hF T hT hz₀ fun x hx u hu => by
    rw [hTz]
    obtain ⟨hx1, hx2⟩ : |x.1| ≤ 1 ∧ |x.2| ≤ 1 := max_le_iff.1 hx.le
    have two : ∀ {V : FreeGroup (Fin 2)} (B : Axis V) (θ : ℝ), θ * θ = 1 →
        support (B.endPoint θ) (B.endPoint θ) = 2 := fun B θ hθ => by
      simp only [support]
      linarith [(B.endPoint_spec hθ).1]
    have c1 : ∀ p q : ℝ × ℝ, chord p q 1 = q := fun p q => by simp [chord]
    have c2 : ∀ p q : ℝ × ℝ, chord p q (-1) = p := fun p q => by simp [chord]
    have flip : ∀ p q : ℝ × ℝ, ∀ v w : ℝ × ℝ, (1 - u) • (p - q) + u • (v - w) =
        -((1 - u) • (q - p) + u • (w - v)) := fun p q v w => by module
    have hl := min_le_left δa δb
    have hr := min_le_right δa δb
    have hl' := min_le_left δa' δb'
    have hr' := min_le_right δa' δb'
    rcases max_cases |x.1| |x.2| with ⟨hm1, -⟩ | ⟨hm1, -⟩ <;> rw [hm1] at hx
    · rcases (abs_eq zero_le_one).1 hx with hv | hv <;>
        simp only [F, hv, one_mul, neg_one_mul, c1, c2]
      · refine ne_zero_of_support (q := b) hu ?_ ?_
        · linarith [hb1 (x.2 * N)]
        · linarith [two A _ A.dir_sq,
            support_chord_le hx2 (hb2 _ hm') (hb2 _ A'.dir_sq)]
      · refine ne_zero_of_support (q := a) hu ?_ ?_
        · linarith [ha1 (x.2 * N)]
        · linarith [two A _ hm, support_chord_le hx2 (ha2 _ hm') (ha2 _ A'.dir_sq)]
    · rcases (abs_eq zero_le_one).1 hx with hv | hv <;>
        simp only [F, hv, one_mul, neg_one_mul, c1, c2] <;> rw [flip, neg_ne_zero]
      · refine ne_zero_of_support (q := b') hu ?_ ?_
        · linarith [hb1' (x.1 * N)]
        · linarith [two A' _ A'.dir_sq,
            support_chord_le hx1 (hb2' _ hm) (hb2' _ A.dir_sq)]
      · refine ne_zero_of_support (q := a') hu ?_ ?_
        · linarith [ha1' (x.1 * N)]
        · linarith [two A' _ hm', support_chord_le hx1 (ha2' _ hm) (ha2' _ A.dir_sq)]
  exact ⟨_, _, sub_eq_zero.1 hx⟩

end BorderedFloer.CurvePosition
