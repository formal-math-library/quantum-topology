/-
Paths of the torus with one hole which stay in a strip.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.TorusPaths
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop

/-!
# Paths in strips of the torus with one hole

Paths which stay below or beside the hole are determined by their ends and a number of turns.

## Main results

* `AdditionalLemmas.Lego.exists_mk_eq_tall`: paths beside the hole.
* `AdditionalLemmas.Lego.exists_mk_eq_wide`: paths below the hole.
-/

open scoped Manifold ContDiff unitInterval Real
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus

noncomputable section

namespace AdditionalLemmas.Lego

/-- An angle whose cosine is at most that of `y`. -/
theorem mem_Icc_of_cos_le {x y : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 π)
    (h : Real.cos x ≤ Real.cos y) : x ∈ Icc y (2 * π - y) := by
  refine ⟨not_lt.1 fun hxy => h.not_gt ?_, not_lt.1 fun hxy => h.not_gt ?_⟩
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.2]) hy.2 (by linarith)

/-- A path in the circle off an arc about `1` has angles. -/
theorem exists_angles {y : ℝ} (hy : y ∈ Ioo 0 π) (γ : C(I, Circle))
    (h : ∀ t, (γ t : ℂ).re ≤ Real.cos y) :
    ∃ θ : C(I, ℝ), ∀ t, θ t ∈ Icc y (2 * π - y) ∧ Circle.exp (θ t) = γ t := by
  have hne (t : I) : γ t ≠ 1 := by
    intro h1
    have := h t
    rw [h1, Circle.coe_one, Complex.one_re] at this
    have h0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hy.2.le hy.1
    rw [Real.cos_zero] at h0
    linarith
  have hexp (t : I) : Circle.exp (π + Complex.arg (-(γ t : ℂ))) = γ t := by
    simpa [Circle.straighten] using Circle.straighten_one (γ t)
  refine ⟨⟨fun t => π + Complex.arg (-(γ t : ℂ)), continuous_const.add ?_⟩, fun t => ⟨?_, hexp t⟩⟩
  · exact continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Circle.neg_mem_slitPlane (hne t))).comp (f := fun t => -(γ t : ℂ))
        (by fun_prop)
  · refine mem_Icc_of_cos_le ?_ ⟨hy.1.le, hy.2.le⟩ ?_
    · constructor
      · show 0 ≤ π + _
        linarith [Complex.neg_pi_lt_arg (-(γ t : ℂ))]
      · show π + _ ≤ _
        linarith [Complex.arg_le_pi (-(γ t : ℂ))]
    · refine le_trans (le_of_eq ?_) (h t)
      conv_rhs => rw [← hexp t]
      exact (Circle.re_exp _).symm

/-- The angle off an arc is unique. -/
theorem eq_of_exp_eq {y s t : ℝ} (hy : 0 < y) (hs : s ∈ Icc y (2 * π - y))
    (ht : t ∈ Icc y (2 * π - y)) (h : Circle.exp s = Circle.exp t) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have h1 : (m : ℝ) < 1 := by
    by_contra hm1
    nlinarith [hs.2, ht.1, not_lt.1 hm1]
  have h2 : (-1 : ℝ) < m := by
    by_contra hm1
    nlinarith [hs.1, ht.2, not_lt.1 hm1]
  have : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  simpa [this] using hm

/-- A path in the circle has angles. -/
theorem exists_lift (γ : C(I, Circle)) {s : ℝ} (hs : Circle.exp s = γ 0) :
    ∃ θ : C(I, ℝ), θ 0 = s ∧ ∀ t, Circle.exp (θ t) = γ t := by
  obtain ⟨θ, h, h0⟩ :=
    Circle.isAddQuotientCoveringMap_exp.isCoveringMap.exists_path_lifts γ s hs.symm
  exact ⟨θ, h0, fun t => congrFun h t⟩

theorem wide_add_int (s t : ℝ) (k : ℤ) : wide (s + k * (2 * π), t) = wide (s, t) := by
  show ofTorus _ = ofTorus _
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem tall_add_int (s t : ℝ) (k : ℤ) : tall (s, t + k * (2 * π)) = tall (s, t) := by
  show ofTorus _ = ofTorus _
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem three_pi : 3 * π / 2 = 2 * π - π / 2 := by ring

/-- **Paths beside the hole** are determined by their ends and a number of turns. -/
theorem exists_mk_eq_tall {p q : Body} (γ : Path p q) (h : ∀ t, ((toTorus (γ t)).1 : ℂ).re ≤ 0)
    {a b : ℝ × ℝ} (ha : a.1 ∈ Icc (π / 2) (3 * π / 2)) (hb : b.1 ∈ Icc (π / 2) (3 * π / 2))
    (hp : tall a = p) (hq : tall b = q) :
    ∃ k : ℤ, .mk γ = imageClass tall hp
      (b := (b.1, b.2 + k * (2 * π))) ((tall_add_int _ _ _).trans hq) := by
  have hπ := Real.pi_pos
  have hc := isEmbedding_toTorus.continuous.comp γ.continuous
  obtain ⟨θ, hθ⟩ := exists_angles (y := π / 2) ⟨by linarith, by linarith⟩
    ⟨fun t => (toTorus (γ t)).1, hc.fst⟩ fun t => (h t).trans_eq Real.cos_pi_div_two.symm
  rw [← three_pi] at hθ
  have h0 : toTorus (γ 0) = (Circle.exp a.1, Circle.exp a.2) := by
    rw [γ.source, ← hp]
    exact toTorus_tall ha
  have h1 : toTorus (γ 1) = (Circle.exp b.1, Circle.exp b.2) := by
    rw [γ.target, ← hq]
    exact toTorus_tall hb
  obtain ⟨τ, hτ0, hτ⟩ := exists_lift ⟨fun t => (toTorus (γ t)).2, hc.snd⟩ (s := a.2)
    (congrArg Prod.snd h0).symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hτ 1).trans (congrArg Prod.snd h1))
  have ha' : θ 0 = a.1 := by
    rw [three_pi] at *
    exact eq_of_exp_eq (by linarith) (hθ 0).1 ha ((hθ 0).2.trans (congrArg Prod.fst h0))
  have hb' : θ 1 = b.1 := by
    rw [three_pi] at *
    exact eq_of_exp_eq (by linarith) (hθ 1).1 hb ((hθ 1).2.trans (congrArg Prod.fst h1))
  refine ⟨k, mk_eq_imageClass _ _ γ ⟨⟨fun t => (θ t, τ t), by fun_prop⟩, Prod.ext ha' hτ0,
    Prod.ext hb' hk⟩ fun t => injective_toTorus ?_⟩
  exact (Prod.ext (hθ t).2 (hτ t)).symm.trans (toTorus_tall (hθ t).1).symm

/-- **Paths below the hole** are determined by their ends and a number of turns. -/
theorem exists_mk_eq_wide {p q : Body} (γ : Path p q)
    (h : ∀ t, ((toTorus (γ t)).2 : ℂ).re ≤ 13 / 19) {a b : ℝ × ℝ}
    (ha : a.2 ∈ Icc height (2 * π - height)) (hb : b.2 ∈ Icc height (2 * π - height))
    (hp : wide a = p) (hq : wide b = q) :
    ∃ k : ℤ, .mk γ = imageClass wide hp
      (b := (b.1 + k * (2 * π), b.2)) ((wide_add_int _ _ _).trans hq) := by
  have hπ := Real.pi_pos
  have hh := height_mem
  have hc := isEmbedding_toTorus.continuous.comp γ.continuous
  obtain ⟨θ, hθ⟩ := exists_angles (y := height) ⟨hh.1, by linarith [hh.2]⟩
    ⟨fun t => (toTorus (γ t)).2, hc.snd⟩ fun t => (h t).trans_eq cos_height.symm
  have h0 : toTorus (γ 0) = (Circle.exp a.1, Circle.exp a.2) := by
    rw [γ.source, ← hp]
    exact toTorus_wide ha
  have h1 : toTorus (γ 1) = (Circle.exp b.1, Circle.exp b.2) := by
    rw [γ.target, ← hq]
    exact toTorus_wide hb
  obtain ⟨τ, hτ0, hτ⟩ := exists_lift ⟨fun t => (toTorus (γ t)).1, hc.fst⟩ (s := a.1)
    (congrArg Prod.fst h0).symm
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hτ 1).trans (congrArg Prod.fst h1))
  have ha' : θ 0 = a.2 :=
    eq_of_exp_eq hh.1 (hθ 0).1 ha ((hθ 0).2.trans (congrArg Prod.snd h0))
  have hb' : θ 1 = b.2 :=
    eq_of_exp_eq hh.1 (hθ 1).1 hb ((hθ 1).2.trans (congrArg Prod.snd h1))
  refine ⟨k, mk_eq_imageClass _ _ γ ⟨⟨fun t => (τ t, θ t), by fun_prop⟩, Prod.ext hτ0 ha',
    Prod.ext hk hb'⟩ fun t => injective_toTorus ?_⟩
  exact (Prod.ext (hτ t) (hθ t).2).symm.trans (toTorus_wide (hθ t).1).symm

end AdditionalLemmas.Lego
