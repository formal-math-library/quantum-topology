/-
Pushing a strand over another one when both are graphs in a round disc.
-/
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.RegularHomotopy
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing a graph over another graph

Suppose that a round disc meets a plane diagram in two arcs, one below the axis and one above it,
both graphs over the first coordinate.  Adding a bump to the height of the lower arc pushes it
over the upper one: this is a second Reidemeister move, and the two new crossings come at the two
points where the bump has height one.

## Main results

* `Diagram.exists_bump_eq_one`: a bump which takes the value `1` at two points only, once on the
  way up and once on the way down.
* `Diagram.PlaneDiagram.exists_addsBigon_of_graphs`: the move, with the sign of its first crossing
  and the order of the crossings along the upper arc.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- **A bump through height one.**  For `ρ, δ > 0` a smooth function with values in `[0, 1 + δ]`,
zero outside `(-ρ, ρ)`, takes the value `1` exactly at two opposite points `-a` and `a`, increasing
through the first and decreasing through the second. -/
theorem exists_bump_eq_one {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (φ : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ φ ∧ 0 < a ∧ a < ρ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1 + δ) ∧
      (∀ x, ρ ≤ |x| → φ x = 0) ∧ (∀ x, φ x = 1 ↔ x = a ∨ x = -a) ∧
      0 < deriv φ (-a) ∧ deriv φ a < 0 := by
  set M : ℝ := Real.exp (-(1 : ℝ)⁻¹) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hM1 : expNegInvGlue 1 = M := by simp [expNegInvGlue, hM]
  set L : ℝ := Real.log (1 + δ) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set z₀ : ℝ := (1 + L)⁻¹ with hz₀
  have hz₀0 : 0 < z₀ := by positivity
  have hz₀1 : z₀ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsq : Real.sqrt (1 - z₀) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hsq0 : 0 < Real.sqrt (1 - z₀) := Real.sqrt_pos.2 (by linarith)
  set a : ℝ := ρ * Real.sqrt (1 - z₀) with ha
  have ha0 : 0 < a := mul_pos hρ hsq0
  set φ : ℝ → ℝ := fun x => (1 + δ) / M * expNegInvGlue (1 - (x / ρ) ^ 2) with hφ
  have hφc : ContDiff ℝ ∞ φ := contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))
  have hC : 0 < (1 + δ) / M := by positivity
  have hval : ∀ z : ℝ, (1 + δ) / M * expNegInvGlue z = 1 ↔ z = z₀ := by
    intro z
    rcases le_or_gt z 0 with hz | hz
    · rw [expNegInvGlue.zero_of_nonpos hz, mul_zero]
      exact iff_of_false zero_ne_one (by linarith)
    · have e : expNegInvGlue z = Real.exp (-z⁻¹) := by simp [expNegInvGlue, not_le.2 hz]
      have e' : (1 + δ) / M * Real.exp (-z⁻¹) = Real.exp (L + 1 - z⁻¹) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, hL, Real.exp_log (by linarith), hM,
          inv_one, Real.exp_neg 1, div_inv_eq_mul]
      rw [e, e', Real.exp_eq_one_iff, hz₀]
      constructor
      · intro h
        rw [show 1 + L = z⁻¹ by linarith, inv_inv]
      · intro h
        rw [h, inv_inv]
        ring
  have hdiv : (a / ρ) ^ 2 = 1 - z₀ := by
    rw [ha, mul_div_cancel_left₀ _ hρ.ne', Real.sq_sqrt (by linarith)]
  have hD : ∀ x, (x = a ∨ x = -a) →
      deriv φ x = (1 + δ) / M * (Real.exp (-z₀⁻¹) * (z₀ ^ 2)⁻¹ * -(2 * (x / ρ) / ρ)) := by
    intro x hx
    have hx' : 1 - (x / ρ) ^ 2 = z₀ := by
      rcases hx with rfl | rfl
      · linarith
      · rw [neg_div, neg_sq]
        linarith
    have h1 : HasDerivAt (fun y => 1 - (y / ρ) ^ 2) (-(2 * (x / ρ) / ρ)) x := by
      refine ((((hasDerivAt_id x).div_const ρ).pow 2).const_sub 1).congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 : HasDerivAt expNegInvGlue (Real.exp (-z₀⁻¹) * (z₀ ^ 2)⁻¹) z₀ := by
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-z₀⁻¹) * (z₀ ^ 2)⁻¹) z₀ :=
        ((hasDerivAt_inv hz₀0.ne').neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hz₀0] with y hy
      simp [expNegInvGlue, not_le.2 hy]
    rw [← hx'] at h2
    refine ((h2.comp x h1).const_mul ((1 + δ) / M)).deriv.trans ?_
    rw [hx']
  have hE : 0 < Real.exp (-z₀⁻¹) * (z₀ ^ 2)⁻¹ := by positivity
  refine ⟨φ, a, hφc, ha0, mul_lt_of_lt_one_right hρ hsq, fun x => ⟨?_, ?_⟩, fun x hx => ?_,
    fun x => ?_, ?_, ?_⟩
  · exact mul_nonneg hC.le (expNegInvGlue.nonneg _)
  · have hle : expNegInvGlue (1 - (x / ρ) ^ 2) ≤ M := by
      rw [← hM1]
      exact expNegInvGlue.monotone (by linarith [sq_nonneg (x / ρ)])
    calc φ x ≤ (1 + δ) / M * M := mul_le_mul_of_nonneg_left hle hC.le
      _ = 1 + δ := div_mul_cancel₀ _ hM0.ne'
  · have h1 : 1 ≤ (x / ρ) ^ 2 := by
      rw [← sq_abs (x / ρ), abs_div, abs_of_pos hρ, one_le_sq_iff₀ (by positivity),
        one_le_div hρ]
      exact hx
    simp only [hφ]
    rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
  · simp only [hφ]
    rw [hval, ← sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · intro h
      have h' : (x / ρ) ^ 2 = (a / ρ) ^ 2 := by linarith
      rw [div_pow, div_pow] at h'
      field_simp at h'
      exact h'
    · intro h
      rw [div_pow, h, ← div_pow, hdiv]
      ring
  · rw [hD (-a) (Or.inr rfl)]
    have h1 : 0 < -(2 * (-a / ρ) / ρ) := by
      rw [neg_div, mul_neg, neg_div, neg_neg]
      positivity
    exact mul_pos hC (mul_pos hE h1)
  · rw [hD a (Or.inl rfl)]
    have h1 : -(2 * (a / ρ) / ρ) < 0 := neg_lt_zero.2 (by positivity)
    exact mul_neg_of_pos_of_neg hC (mul_neg_of_pos_of_neg hE h1)

/-- An arc along which the first coordinate has a velocity of constant sign is strictly monotone
in the first coordinate. -/
theorem strictMonoOn_sign_mul {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : Differentiable ℝ P)
    {a b σ : ℝ} (h : ∀ u ∈ Icc a b, 0 < σ * deriv P u 0) :
    StrictMonoOn (fun u => σ * P u 0) (Icc a b) := by
  have hd : ∀ u, HasDerivAt (fun u => σ * P u 0) (σ * deriv P u 0) u := fun u =>
    ((Knot.hasDerivAt_euclidean_iff.1 (hP u).hasDerivAt) 0).const_mul σ
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun u _ => (hd u).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [(hd u).deriv]
  exact h u (interior_subset hu)

namespace PlaneDiagram

variable {n : ℕ}

/-- **Pushing a graph over a graph.**  The closed disc about the origin of radius `r` meets `D` in
an arc below the axis, the graph of `f`, and an arc above it, the graph of `g`, the first
coordinate moving along them in the directions `σ` and `σ'`; both arcs run across `[-ρ, ρ]`, and
above this interval the disc contains the strip between `f` and a little beyond `g`.  Then the
lower arc can be pushed over the upper one, and the first coordinate tells the sign of the first
new crossing and the order along the upper arc. -/
theorem exists_addsBigon_of_graphs (D : PlaneDiagram n) {i j : Fin n}
    {a b a' b' σ σ' r ρ δ : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hlen : b < a + 2 * Real.pi)
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hdi : ∀ u ∈ Icc a b, 0 < σ * deriv (D i) u 0)
    (hdj : ∀ u ∈ Icc a' b', 0 < σ' * deriv (D j) u 0)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfi : ∀ u ∈ Icc a b, D i u 1 = f (D i u 0))
    (hgj : ∀ u ∈ Icc a' b', D j u 1 = g (D j u 0))
    (hneg : ∀ u ∈ Icc a b, D i u 1 < 0) (hpos : ∀ u ∈ Icc a' b', 0 < D j u 1)
    (hdisc : D.MeetsDisc 0 r (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      fun k u => InArc i a b k u ∨ InArc j a' b' k u)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxi : ∀ x, |x| ≤ ρ → ∃ u ∈ Ioo a b, D i u 0 = x)
    (hxj : ∀ x, |x| ≤ ρ → ∃ u ∈ Ioo a' b', D j u 0 = x)
    (hball : ∀ x y, |x| ≤ ρ → f x ≤ y → y ≤ f x + (1 + δ) * (g x - f x) →
      (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 r) :
    ∃ (D₂ : PlaneDiagram n) (p q : ℝ × ℝ), D.AddsBigon D₂ 0 r i j a b a' b' p q ∧
      (0 < planeDet (deriv (D₂ i) p.1) (deriv (D₂ j) p.2) ↔ σ' = -1) ∧
      (p.2 < q.2 ↔ σ = σ') := by
  classical
  set T := 2 * Real.pi with hT
  obtain ⟨φ, e, hφc, he0, heρ, hφb, hφ0, hφ1, hφu, hφd⟩ := exists_bump_eq_one hρ hδ
  have hfg : ∀ x, |x| ≤ ρ → f x < g x := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := hxi x hx
    obtain ⟨v, hv, hvx⟩ := hxj x hx
    have h1 := hfi u (Ioo_subset_Icc_self hu)
    have h2 := hgj v (Ioo_subset_Icc_self hv)
    rw [hux] at h1
    rw [hvx] at h2
    linarith [hneg u (Ioo_subset_Icc_self hu), hpos v (Ioo_subset_Icc_self hv)]
  -- monotonicity of the first coordinate
  have hdiff : ∀ l, Differentiable ℝ (D l) := fun l => (D.contDiff l).differentiable (by simp)
  have hψ : StrictMonoOn (fun u => σ * D i u 0) (Icc a b) := strictMonoOn_sign_mul (hdiff i) hdi
  have hψ' : StrictMonoOn (fun u => σ' * D j u 0) (Icc a' b') :=
    strictMonoOn_sign_mul (hdiff j) hdj
  have habsσ : ∀ y : ℝ, |σ * y| = |y| := fun y => by rcases hσ with rfl | rfl <;> simp
  have hsq : σ * σ = 1 ∧ σ' * σ' = 1 := by
    constructor
    · rcases hσ with rfl | rfl <;> norm_num
    · rcases hσ' with rfl | rfl <;> norm_num
  have hinj : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, D i u 0 = D i v 0 → u = v := fun u hu v hv h =>
    hψ.injOn hu hv (by show σ * D i u 0 = σ * D i v 0; rw [h])
  have hinj' : ∀ u ∈ Icc a' b', ∀ v ∈ Icc a' b', D j u 0 = D j v 0 → u = v := fun u hu v hv h =>
    hψ'.injOn hu hv (by show σ' * D j u 0 = σ' * D j v 0; rw [h])
  have hsame : ∀ {l : Fin n} {w v : ℝ} {m : ℤ}, w + m * T = v → SameParam l l w v :=
    fun {_ w v m} hw => ⟨rfl, -m, by push_cast; rw [← hT]; linarith⟩
  have hsame_eq : ∀ {l : Fin n} {w : ℝ} (m : ℤ), D l (w + m * T) = D l w := fun {l w} m =>
    (D.periodic l).int_mul m w
  -- the two arcs are apart
  have hapart : ∀ l u, OnArc i a b l u → OnArc j a' b' l u → False := by
    rintro l u ⟨rfl, k, hk⟩ ⟨hl, k', hk'⟩
    have h1 := hneg _ hk
    have h2 := hpos _ hk'
    subst hl
    rw [hsame_eq] at h1 h2
    linarith
  -- the part of the lower arc that moves
  obtain ⟨a₀, ha₀, hxa₀⟩ := hxi (-σ * ρ) (by rw [neg_mul, abs_neg, habsσ, abs_of_pos hρ])
  obtain ⟨b₀, hb₀, hxb₀⟩ := hxi (σ * ρ) (by rw [habsσ, abs_of_pos hρ])
  have ea₀ : σ * D i a₀ 0 = -ρ := by rw [hxa₀]; linear_combination -ρ * hsq.1
  have eb₀ : σ * D i b₀ 0 = ρ := by rw [hxb₀]; linear_combination ρ * hsq.1
  have hab₀ : a₀ < b₀ := by
    by_contra h
    have h1 : σ * D i b₀ 0 ≤ σ * D i a₀ 0 :=
      hψ.monotoneOn (Ioo_subset_Icc_self hb₀) (Ioo_subset_Icc_self ha₀) (not_lt.1 h)
    linarith
  have hout : ∀ u ∈ Icc a b, u ∉ Ioo a₀ b₀ → ρ ≤ |D i u 0| := by
    intro u hu hu'
    rw [← habsσ]
    rcases le_or_gt u a₀ with h | h
    · have h1 : σ * D i u 0 ≤ σ * D i a₀ 0 := hψ.monotoneOn hu (Ioo_subset_Icc_self ha₀) h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : σ * D i b₀ 0 ≤ σ * D i u 0 :=
        hψ.monotoneOn (Ioo_subset_Icc_self hb₀) hu (not_lt.1 fun hlt => hu' ⟨h, hlt⟩)
      rw [abs_of_nonneg (by linarith)]
      linarith
  set slack : ℝ := min (a₀ - a) (b - b₀) with hslack
  have hslack0 : 0 < slack := lt_min (sub_pos.2 ha₀.1) (sub_pos.2 hb₀.2)
  let χ : ContDiffBump ((a₀ + b₀) / 2) :=
    ⟨(b₀ - a₀) / 2, (b₀ - a₀) / 2 + slack, by linarith, by linarith⟩
  have hχ1 : ∀ u ∈ Icc a₀ b₀, χ u = 1 := by
    intro u hu
    refine χ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |u - (a₀ + b₀) / 2| ≤ (b₀ - a₀) / 2
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have hχ0 : ∀ u, u ∉ Icc a b → χ u = 0 := by
    intro u hu
    refine χ.zero_of_le_dist ?_
    rw [Real.dist_eq]
    show (b₀ - a₀) / 2 + slack ≤ |u - (a₀ + b₀) / 2|
    rcases lt_or_ge u a with h | h
    · rw [abs_of_nonpos (by linarith [ha₀.1])]
      linarith [min_le_left (a₀ - a) (b - b₀)]
    · have h' : b < u := not_le.1 fun h'' => hu ⟨h, h''⟩
      rw [abs_of_nonneg (by linarith [hb₀.2])]
      linarith [min_le_right (a₀ - a) (b - b₀)]
  -- the height added to the lower arc, made periodic
  set rise : ℝ → ℝ := fun x => φ x * (g x - f x) with hrise
  have hrise_c : ContDiff ℝ ∞ rise := hφc.mul (hg.sub hf)
  have hx_c : ∀ l, ContDiff ℝ ∞ fun u => D l u 0 := fun l => contDiff_euclidean.1 (D.contDiff l) 0
  have hΔ : ContDiff ℝ ∞ fun z : ℝ × ℝ => χ z.2 * rise (D i z.2 0) :=
    (χ.contDiff.comp contDiff_snd).mul (hrise_c.comp ((hx_c i).comp contDiff_snd))
  obtain ⟨Δ', hΔ'c, hΔ'p, hΔ'e⟩ := RegularHomotopy.exists_periodic_of_eq_zero hΔ
    (a := a) (b := b) (T := T) hab.le (by linarith) fun _ u hu => by
      show χ u * _ = 0
      rw [hχ0 u hu, zero_mul]
  set h : ℝ → ℝ := fun u => Δ' (0, u)
  have hh_c : ContDiff ℝ ∞ h := hΔ'c.comp (contDiff_const.prodMk contDiff_id)
  have hh_p : Function.Periodic h T := fun u => hΔ'p 0 u
  have hh_arc : ∀ u ∈ Icc a b, h u = rise (D i u 0) := by
    intro u hu
    have hmem : u + (0 : ℤ) * T ∈ Ioo (b - T) (a + T) := by
      rw [Int.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    show Δ' (0, u) = _
    rw [hΔ'e 0 u 0 hmem]
    simp only [Int.cast_zero, zero_mul, add_zero]
    by_cases h' : u ∈ Icc a₀ b₀
    · rw [hχ1 u h', one_mul]
    · have h0 : rise (D i u 0) = 0 := by
        simp only [hrise]
        rw [hφ0 _ (hout u hu fun h'' => h' (Ioo_subset_Icc_self h'')), zero_mul]
      rw [h0, mul_zero]
  have hh_out : ∀ u, ¬ InArc i a b i u → h u = 0 := by
    intro u hu
    have hT0 : 0 < T := Real.two_pi_pos
    obtain ⟨k, hk⟩ : ∃ k : ℤ, u + k * T ∈ Ico ((a + b - T) / 2) ((a + b - T) / 2 + T) := by
      refine ⟨-toIcoDiv hT0 ((a + b - T) / 2) u, ?_⟩
      have := toIcoMod_mem_Ico hT0 ((a + b - T) / 2) u
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this
      push_cast
      rwa [neg_mul, ← sub_eq_add_neg]
    show Δ' (0, u) = 0
    rw [hΔ'e 0 u k ⟨by linarith [hk.1], by linarith [hk.2]⟩]
    by_cases h' : u + k * T ∈ Icc a b
    · have hne : u + k * T ∉ Ioo a b := fun h'' => hu ⟨rfl, k, h''⟩
      have h0 : rise (D i (u + k * T) 0) = 0 := by
        simp only [hrise]
        rw [hφ0 _ (hout _ h' fun h'' => hne ⟨ha₀.1.trans h''.1, h''.2.trans hb₀.2⟩), zero_mul]
      show χ (u + k * T) * rise (D i (u + k * T) 0) = 0
      rw [h0, mul_zero]
    · show χ (u + k * T) * rise (D i (u + k * T) 0) = 0
      rw [hχ0 _ h', zero_mul]
  -- the new curves
  set F : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun l u =>
    D l u + (if l = i then h u else 0) • !₂[0, 1] with hF
  have hF0 : ∀ l u, F l u 0 = D l u 0 := fun l u => by by_cases hl : l = i <;> simp [hF, hl]
  have hFc : ∀ l, ContDiff ℝ ∞ (F l) := by
    intro l
    have h1 : ContDiff ℝ ∞ fun u => if l = i then h u else 0 := by
      by_cases hl : l = i <;> simp only [hl, if_true, if_false]
      · exact hh_c
      · exact contDiff_const
    exact (D.contDiff l).add (h1.smul contDiff_const)
  have hFp : ∀ l, Function.Periodic (F l) (2 * Real.pi) := fun l u => by
    simp only [hF]
    rw [D.periodic l u, ← hT, hh_p u]
  have hFout : ∀ l u, ¬ InArc i a b l u → F l u = D l u := by
    intro l u hu
    by_cases hl : l = i
    · subst hl
      simp [hF, hh_out u hu]
    · simp [hF, hl]
  have hFarc : ∀ u ∈ Icc a b,
      F i u = !₂[D i u 0, f (D i u 0) + rise (D i u 0)] := by
    intro u hu
    ext k
    fin_cases k
    · simp [hF]
    · simp [hF, hh_arc u hu, hfi u hu]
  have hjarc : ∀ u ∈ Icc a' b', D j u = !₂[D j u 0, g (D j u 0)] := by
    intro u hu
    ext k
    fin_cases k
    · simp
    · simp [hgj u hu]
  -- the moved part stays in the open disc
  have hin : ∀ l u, InArc i a b l u → F l u ∈ Metric.ball 0 r := by
    rintro l u ⟨rfl, k, hk⟩
    rw [← hT] at hk
    have hper : F l u = F l (u + k * T) := ((hFp l).int_mul k u).symm
    rw [hper]
    by_cases hx : |D l (u + k * T) 0| ≤ ρ
    · rw [hFarc _ (Ioo_subset_Icc_self hk)]
      refine hball _ _ hx ?_ ?_
      · simp only [hrise]
        nlinarith [(hφb (D l (u + k * T) 0)).1, hfg _ hx]
      · simp only [hrise]
        nlinarith [(hφb (D l (u + k * T) 0)).2, hfg _ hx]
    · have h0 : h (u + k * T) = 0 := by
        rw [hh_arc _ (Ioo_subset_Icc_self hk), hrise]
        simp only [hφ0 _ (le_of_lt (not_le.1 hx)), zero_mul]
      have : F l (u + k * T) = D l (u + k * T) := by
        simp only [hF, h0, if_pos, zero_smul, add_zero]
      rw [this]
      exact (hdisc.2 l _).2 (Or.inl ⟨rfl, 0, by simpa using hk⟩)
  -- two points with one image
  have hno : ∀ l u l' u', D l u = D l' u' → ¬ SameParam l l' u u' →
      ¬ (OnArc i a b l u ∨ OnArc j a' b' l u) := by
    intro l u l' u' heq hne hu
    have hu' := (hdisc.1 l' u').1 (heq ▸ (hdisc.1 l u).2 hu)
    rcases hu with ⟨rfl, k, hk⟩ | ⟨rfl, k, hk⟩ <;> rcases hu' with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · refine hne ((hsame (m := k) rfl).trans (SameParam.symm (hsame (m := m) ?_)))
      exact (hinj _ hk _ hm (by rw [hsame_eq, hsame_eq, heq])).symm
    · have h1 := hneg _ hk
      have h2 := hpos _ hm
      rw [hsame_eq] at h1 h2
      rw [heq] at h1
      linarith
    · have h1 := hpos _ hk
      have h2 := hneg _ hm
      rw [hsame_eq] at h1 h2
      rw [heq] at h1
      linarith
    · refine hne ((hsame (m := k) rfl).trans (SameParam.symm (hsame (m := m) ?_)))
      exact (hinj' _ hk _ hm (by rw [hsame_eq, hsame_eq, heq])).symm
  -- the two new crossings
  have habse : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → |τ * e| ≤ ρ := by
    rintro τ (rfl | rfl) <;> simp [abs_of_pos he0, heρ.le]
  obtain ⟨p₁, hp₁, hxp₁⟩ := hxi (-σ * e)
    (habse _ (by rcases hσ with rfl | rfl <;> simp))
  obtain ⟨q₁, hq₁, hxq₁⟩ := hxi (σ * e) (habse _ hσ)
  obtain ⟨p₂, hp₂, hxp₂⟩ := hxj (-σ * e)
    (habse _ (by rcases hσ with rfl | rfl <;> simp))
  obtain ⟨q₂, hq₂, hxq₂⟩ := hxj (σ * e) (habse _ hσ)
  have hpq : p₁ < q₁ := by
    by_contra h'
    have h1 : σ * D i q₁ 0 ≤ σ * D i p₁ 0 :=
      hψ.monotoneOn (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hp₁) (not_lt.1 h')
    rw [hxp₁, hxq₁] at h1
    have := hsq.1
    nlinarith
  have hmeet : ∀ u v, u ∈ Icc a b → v ∈ Icc a' b' →
      (F i u = D j v ↔ (u, v) = (p₁, p₂) ∨ (u, v) = (q₁, q₂)) := by
    intro u v hu hv
    rw [hFarc u hu, hjarc v hv]
    constructor
    · intro h'
      have e0 : D i u 0 = D j v 0 := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h'
      have e1 : f (D i u 0) + rise (D i u 0) = g (D j v 0) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h'
      rw [← e0] at e1
      have hne : g (D i u 0) - f (D i u 0) ≠ 0 := by
        have h1 := hneg u hu
        have h2 := hpos v hv
        rw [hfi u hu] at h1
        rw [hgj v hv, ← e0] at h2
        linarith
      have hφe : φ (D i u 0) = 1 := by
        simp only [hrise] at e1
        have : (φ (D i u 0) - 1) * (g (D i u 0) - f (D i u 0)) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right hne]
      have hcase : D i u 0 = -σ * e ∨ D i u 0 = σ * e := by
        rcases (hφ1 _).1 hφe with h | h <;> rcases hσ with rfl | rfl <;> simp [h]
      rcases hcase with h | h
      · exact Or.inl (Prod.ext (hinj u hu p₁ (Ioo_subset_Icc_self hp₁) (h.trans hxp₁.symm))
          (hinj' v hv p₂ (Ioo_subset_Icc_self hp₂) ((e0 ▸ h).trans hxp₂.symm)))
      · exact Or.inr (Prod.ext (hinj u hu q₁ (Ioo_subset_Icc_self hq₁) (h.trans hxq₁.symm))
          (hinj' v hv q₂ (Ioo_subset_Icc_self hq₂) ((e0 ▸ h).trans hxq₂.symm)))
    · intro h'
      have hone : ∀ x, (x = -σ * e ∨ x = σ * e) → φ x = 1 := by
        intro x hx
        refine (hφ1 x).2 ?_
        rcases hσ with rfl | rfl <;> rcases hx with rfl | rfl <;> simp
      rcases h' with h' | h' <;> cases h'
      · rw [hxp₁, hxp₂, hrise]
        simp only [hone _ (Or.inl rfl), one_mul, add_sub_cancel]
      · rw [hxq₁, hxq₂, hrise]
        simp only [hone _ (Or.inr rfl), one_mul, add_sub_cancel]
  -- every double point of the new curves is old or new
  have hclass : ∀ l u l' u', F l u = F l' u' → InArc i a b l u → ¬ SameParam l l' u u' →
      ∃ k m : ℤ, l' = j ∧ (u + k * T, u' + m * T) ∈ ({(p₁, p₂), (q₁, q₂)} : Set (ℝ × ℝ)) := by
    rintro l u l' u' heq ⟨rfl, k, hk⟩ hne
    have hb' : F l' u' ∈ Metric.ball 0 r := heq ▸ hin l u ⟨rfl, k, hk⟩
    by_cases h' : InArc l a b l' u'
    · obtain ⟨rfl, m, hm⟩ := h'
      refine absurd ((hsame (m := k) rfl).trans (SameParam.symm (hsame (m := m) ?_))) hne
      refine (hinj _ (Ioo_subset_Icc_self hk) _ (Ioo_subset_Icc_self hm) ?_).symm
      rw [← hF0, ← hF0, (hFp l').int_mul, (hFp l').int_mul, heq]
    · rw [hFout l' u' h'] at hb' heq
      rcases (hdisc.2 l' u').1 hb' with h'' | ⟨rfl, m, hm⟩
      · exact absurd h'' h'
      refine ⟨k, m, rfl, ?_⟩
      rw [mem_insert_iff, mem_singleton_iff]
      refine (hmeet _ _ (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hm)).1 ?_
      rw [(hFp l).int_mul, hsame_eq, heq]
  -- velocities
  have hvel0 : ∀ l u, deriv (F l) u 0 = deriv (D l) u 0 := by
    intro l u
    have h1 := (Knot.hasDerivAt_euclidean_iff.1
      ((hFc l).differentiable (by simp) u).hasDerivAt) 0
    have h2 := (Knot.hasDerivAt_euclidean_iff.1 (hdiff l u).hasDerivAt) 0
    simp only [hF0] at h1
    exact h1.unique h2
  have hnear : ∀ l u, ¬ OnArc i a b l u → D l u ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      r → deriv (F l) u = deriv (D l) u := by
    intro l u _ hu
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [((D.contDiff l).continuous.continuousAt (x := u)).preimage_mem_nhds
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu)] with v hv
    exact hFout l v fun h' => hv ((hdisc.1 l v).2 (Or.inl h'.onArc))
  have hshift : ∀ (G : ℝ → EuclideanSpace ℝ (Fin 2)), Function.Periodic G T → ∀ u (k : ℤ),
      deriv G (u + k * T) = deriv G u := by
    intro G hG u k
    have e : (fun x => G (x + k * T)) = G := funext fun x => hG.int_mul k x
    rw [← deriv_comp_add_const, e]
  have hFne : ∀ l u, deriv (F l) u ≠ 0 := by
    intro l u h0
    by_cases hu : OnArc i a b l u
    · obtain ⟨rfl, k, hk⟩ := hu
      have h1 := hdi _ hk
      rw [hshift _ (D.periodic l) u k, ← hvel0, h0] at h1
      simp at h1
    · by_cases hu' : OnArc j a' b' l u
      · obtain ⟨rfl, k, hk⟩ := hu'
        have h1 := hdj _ hk
        rw [hshift _ (D.periodic l) u k, ← hvel0, h0] at h1
        simp at h1
      · refine D.deriv_ne_zero l u ?_
        rw [← hnear l u hu fun hm => ((hdisc.1 l u).1 hm).elim hu hu']
        exact h0
  have hdet : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a' b' → D i u 0 = D j v 0 → φ (D i u 0) = 1 →
      planeDet (deriv (F i) u) (deriv (F j) v) =
        -(deriv (D i) u 0 * deriv (D j) v 0 * deriv φ (D i u 0) * (g (D i u 0) - f (D i u 0))) := by
    intro u v hu hv hx hone
    have hx1 := (Knot.hasDerivAt_euclidean_iff.1 (hdiff i u).hasDerivAt) 0
    have hx2 := (Knot.hasDerivAt_euclidean_iff.1 (hdiff j v).hasDerivAt) 0
    have hf' := (hf.differentiable (by simp) (D i u 0)).hasDerivAt
    have hg' := (hg.differentiable (by simp) (D i u 0)).hasDerivAt
    have hφ' := (hφc.differentiable (by simp) (D i u 0)).hasDerivAt
    have hm : HasDerivAt (fun x => f x + rise x) (deriv f (D i u 0) +
        (deriv φ (D i u 0) * (g (D i u 0) - f (D i u 0)) +
          φ (D i u 0) * (deriv g (D i u 0) - deriv f (D i u 0)))) (D i u 0) :=
      hf'.add (hφ'.mul (hg'.sub hf'))
    have e1 : deriv (F i) u 1 = (deriv f (D i u 0) +
        (deriv φ (D i u 0) * (g (D i u 0) - f (D i u 0)) +
          φ (D i u 0) * (deriv g (D i u 0) - deriv f (D i u 0)))) * deriv (D i) u 0 := by
      have h1 := (Knot.hasDerivAt_euclidean_iff.1
        ((hFc i).differentiable (by simp) u).hasDerivAt) 1
      refine h1.unique ((hm.comp u hx1).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx'
      simp [hFarc x (Ioo_subset_Icc_self hx')]
    have e2 : deriv (F j) v 1 = deriv g (D i u 0) * deriv (D j) v 0 := by
      have h1 := (Knot.hasDerivAt_euclidean_iff.1
        ((hFc j).differentiable (by simp) v).hasDerivAt) 1
      rw [hx] at hg' ⊢
      refine h1.unique ((hg'.comp v hx2).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx'
      rw [hFout j x fun h' => hapart j x h'.onArc (onArc_of_mem (Ioo_subset_Icc_self hx')),
        hgj x (Ioo_subset_Icc_self hx')]
      rfl
    simp only [planeDet, hvel0]
    rw [e1, e2, hone]
    ring
  have hφne : ∀ x, φ x = 1 → deriv φ x ≠ 0 := by
    intro x hx
    rcases (hφ1 x).1 hx with rfl | rfl
    exacts [hφd.ne, hφu.ne']
  have hnew : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a' b' → F i u = F j v →
      planeDet (deriv (F i) u) (deriv (F j) v) ≠ 0 := by
    intro u v hu hv heq
    rw [hFout j v fun h' => hapart j v h'.onArc (onArc_of_mem (Ioo_subset_Icc_self hv))] at heq
    have hx : D i u 0 = D j v 0 := by rw [← hF0 i u, heq]
    have hlt : f (D i u 0) < g (D i u 0) := by
      have h1 := hneg u (Ioo_subset_Icc_self hu)
      have h2 := hpos v (Ioo_subset_Icc_self hv)
      rw [hfi u (Ioo_subset_Icc_self hu)] at h1
      rw [hgj v (Ioo_subset_Icc_self hv), ← hx] at h2
      linarith
    have hone : φ (D i u 0) = 1 := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) heq
      rw [hFarc u (Ioo_subset_Icc_self hu)] at h1
      have h2 : f (D i u 0) + rise (D i u 0) = D j v 1 := h1
      rw [hgj v (Ioo_subset_Icc_self hv), ← hx] at h2
      simp only [hrise] at h2
      have h3 : (φ (D i u 0) - 1) * (g (D i u 0) - f (D i u 0)) = 0 := by linarith
      linarith [(mul_eq_zero.1 h3).resolve_right (by linarith)]
    rw [hdet u v hu hv hx hone, neg_ne_zero]
    have h1 := hdi u (Ioo_subset_Icc_self hu)
    have h2 := hdj v (Ioo_subset_Icc_self hv)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (hφne _ hone)) (by linarith)
    · exact fun h0 => by simp [h0] at h1
    · exact fun h0 => by simp [h0] at h2
  have hpair : ∀ {u v}, (u, v) ∈ ({(p₁, p₂), (q₁, q₂)} : Set (ℝ × ℝ)) →
      u ∈ Ioo a b ∧ v ∈ Ioo a' b' := by
    intro u v huv
    rcases huv with huv | huv <;> cases huv
    exacts [⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩]
  have htrans1 : ∀ l u l' u', F l u = F l' u' → InArc i a b l u → ¬ SameParam l l' u u' →
      planeDet (deriv (F l) u) (deriv (F l') u') ≠ 0 := by
    intro l u l' u' heq hu hne
    obtain ⟨k, m, rfl, hkm⟩ := hclass l u l' u' heq hu hne
    obtain ⟨rfl, -⟩ := hu
    obtain ⟨h1, h2⟩ := hpair hkm
    have := hnew _ _ h1 h2 (by rw [(hFp l).int_mul, (hFp l').int_mul, heq])
    rwa [hshift _ (hFp l) u k, hshift _ (hFp l') u' m] at this
  have hsymm : ∀ {l l' : Fin n} {u u' : ℝ}, ¬ SameParam l l' u u' → ¬ SameParam l' l u' u :=
    fun h h' => h h'.symm
  have hoff : ∀ {l u l' u'}, ¬ InArc i a b l u → ¬ InArc i a b l' u' → F l u = F l' u' →
      ¬ SameParam l l' u u' → D l u = D l' u' ∧ ¬ (OnArc i a b l u ∨ OnArc j a' b' l u) := by
    intro l u l' u' h1 h2 heq hne
    rw [hFout l u h1, hFout l' u' h2] at heq
    exact ⟨heq, hno l u l' u' heq hne⟩
  have htrans : ∀ l l' u u', F l u = F l' u' → ¬ SameParam l l' u u' →
      planeDet (deriv (F l) u) (deriv (F l') u') ≠ 0 := by
    intro l l' u u' heq hne
    by_cases h1 : InArc i a b l u
    · exact htrans1 l u l' u' heq h1 hne
    by_cases h2 : InArc i a b l' u'
    · rw [planeDet_swap, neg_ne_zero]
      exact htrans1 l' u' l u heq.symm h2 (hsymm hne)
    obtain ⟨heq', hu⟩ := hoff h1 h2 heq hne
    have hu' := hno l' u' l u heq'.symm (hsymm hne)
    rw [hnear l u (fun h => hu (Or.inl h)) fun hm => hu ((hdisc.1 l u).1 hm),
      hnear l' u' (fun h => hu' (Or.inl h)) fun hm => hu' ((hdisc.1 l' u').1 hm)]
    exact D.planeDet_deriv_ne_zero heq' hne
  have htriple1 : ∀ l u l' u' l'' u'', F l u = F l' u' → F l u = F l'' u'' → InArc i a b l u →
      SameParam l l' u u' ∨ SameParam l' l'' u' u'' ∨ SameParam l l'' u u'' := by
    intro l u l' u' l'' u'' e1 e2 hu
    by_cases hn1 : SameParam l l' u u'
    · exact Or.inl hn1
    by_cases hn2 : SameParam l l'' u u''
    · exact Or.inr (Or.inr hn2)
    obtain ⟨k, m, rfl, h1⟩ := hclass l u l' u' e1 hu hn1
    obtain ⟨k', m', rfl, h2⟩ := hclass l u l'' u'' e2 hu hn2
    have hx1 : D l'' (u' + m * T) 0 = D l'' (u'' + m' * T) 0 := by
      rw [hsame_eq, hsame_eq, ← hF0, ← hF0, ← e1, ← e2]
    have := hinj' _ (Ioo_subset_Icc_self (hpair h1).2) _ (Ioo_subset_Icc_self (hpair h2).2) hx1
    exact Or.inr (Or.inl ((hsame (m := m) rfl).trans (SameParam.symm (hsame this.symm))))
  set isNew : Fin n → ℝ → Prop := fun l u =>
    l = i ∧ ∃ k : ℤ, u + k * T = p₁ ∨ u + k * T = q₁
  have hnew_in : ∀ {l u}, isNew l u → InArc i a b l u := by
    rintro l u ⟨rfl, k, hk | hk⟩
    exacts [⟨rfl, k, hk ▸ hp₁⟩, ⟨rfl, k, hk ▸ hq₁⟩]
  have hold : ∀ {l u}, D.IsOver l u → ¬ (OnArc i a b l u ∨ OnArc j a' b' l u) := by
    intro l u hu
    obtain ⟨l', u', h1, h2⟩ := D.isOver_crossing hu
    exact hno l u l' u' h1 h2
  have hover1 : ∀ l u l' u', F l u = F l' u' → InArc i a b l u → ¬ SameParam l l' u u' →
      isNew l u ∧ ¬ (D.IsOver l' u' ∨ isNew l' u') := by
    intro l u l' u' heq hu hne
    obtain ⟨k, m, rfl, hkm⟩ := hclass l u l' u' heq hu hne
    refine ⟨⟨hu.1, k, ?_⟩, ?_⟩
    · rcases hkm with h | h
      exacts [Or.inl (congrArg Prod.fst h), Or.inr (congrArg Prod.fst h)]
    · have hj : OnArc l' a' b' l' u' := ⟨rfl, m, Ioo_subset_Icc_self (hpair hkm).2⟩
      rintro (h | h)
      · exact hold h (Or.inr hj)
      · exact hapart _ _ (hnew_in h).onArc hj
  let D₂ : PlaneDiagram n :=
    { toFun := F
      contDiff' := hFc
      periodic' := hFp
      deriv_ne_zero' := hFne
      transversal' := fun l l' u u' heq hne =>
        linearIndependent_of_planeDet_ne_zero (htrans l l' u u' heq hne)
      no_triple' := fun l l' l'' u u' u'' e1 e2 => by
        by_cases h1 : InArc i a b l u
        · exact htriple1 l u l' u' l'' u'' e1 (e1.trans e2) h1
        by_cases h2 : InArc i a b l' u'
        · rcases htriple1 l' u' l'' u'' l u e2 e1.symm h2 with h | h | h
          exacts [Or.inr (Or.inl h), Or.inr (Or.inr h.symm), Or.inl h.symm]
        by_cases h3 : InArc i a b l'' u''
        · rcases htriple1 l'' u'' l u l' u' (e1.trans e2).symm e2.symm h3 with h | h | h
          exacts [Or.inr (Or.inr h.symm), Or.inl h, Or.inr (Or.inl h.symm)]
        rw [hFout l u h1, hFout l' u' h2] at e1
        rw [hFout l' u' h2, hFout l'' u'' h3] at e2
        exact D.no_triple e1 e2
      IsOver := fun l u => D.IsOver l u ∨ isNew l u
      isOver_periodic' := fun l u => by
        refine or_congr (D.isOver_periodic l u) (and_congr_right fun _ => ⟨?_, ?_⟩)
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have e : u + ((k + 1 : ℤ) : ℝ) * T = u + T + k * T := by push_cast; ring
          rw [e]
          exact hk
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          have e : u + T + ((k - 1 : ℤ) : ℝ) * T = u + k * T := by push_cast; ring
          rw [← hT, e]
          exact hk
      isOver_crossing' := fun l u hu => by
        rcases hu with hu | hu
        · obtain ⟨l', u', h1, h2⟩ := D.isOver_crossing hu
          refine ⟨l', u', ?_, h2⟩
          rw [hFout l u fun h => hold hu (Or.inl h.onArc),
            hFout l' u' fun h => hno l' u' l u h1.symm (hsymm h2) (Or.inl h.onArc), h1]
        · obtain ⟨rfl, k, hk⟩ := hu
          obtain ⟨v, hv, heq⟩ : ∃ v, v ∈ Ioo a' b' ∧ F l (u + k * T) = D j v := by
            rcases hk with hk | hk
            · exact ⟨p₂, hp₂, hk ▸ (hmeet _ _ (Ioo_subset_Icc_self hp₁)
                (Ioo_subset_Icc_self hp₂)).2 (Or.inl rfl)⟩
            · exact ⟨q₂, hq₂, hk ▸ (hmeet _ _ (Ioo_subset_Icc_self hq₁)
                (Ioo_subset_Icc_self hq₂)).2 (Or.inr rfl)⟩
          have hvj : OnArc j a' b' j v := onArc_of_mem (Ioo_subset_Icc_self hv)
          refine ⟨j, v, ?_, ?_⟩
          · rw [hFout j v fun h => hapart j v h.onArc hvj, ← heq, (hFp l).int_mul]
          · rintro ⟨rfl, m, hm⟩
            refine hapart l v ?_ hvj
            refine ⟨rfl, m + k, ?_⟩
            have hu' : u + k * T ∈ Icc a b := by
              rcases hk with hk | hk <;> rw [hk]
              exacts [Ioo_subset_Icc_self hp₁, Ioo_subset_Icc_self hq₁]
            have e : v + ((m + k : ℤ) : ℝ) * T = u + k * T := by
              push_cast
              rw [hT]
              linarith
            rw [← hT, e]
            exact hu'
      isOver_xor' := fun l l' u u' heq hne => by
        by_cases h1 : InArc i a b l u
        · obtain ⟨h, h'⟩ := hover1 l u l' u' heq h1 hne
          exact iff_of_true (Or.inr h) h'
        by_cases h2 : InArc i a b l' u'
        · obtain ⟨h, h'⟩ := hover1 l' u' l u heq.symm h2 (hsymm hne)
          exact iff_of_false h' (not_not.2 (Or.inr h))
        have n1 : ¬ isNew l u := fun h => h1 (hnew_in h)
        have n2 : ¬ isNew l' u' := fun h => h2 (hnew_in h)
        simp only [n1, n2, or_false]
        exact D.isOver_xor (hoff h1 h2 heq hne).1 hne }
  have hselfj : arcSelfMeet D j a' b' = ∅ := eq_empty_of_forall_notMem fun x hx =>
    hx.2.2.1.ne (hinj' _ hx.1 _ hx.2.1 (by rw [hx.2.2.2]))
  have hmeets : D₂.MeetsDisc 0 r (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      fun k u => InArc i a b k u ∨ InArc j a' b' k u := by
    refine ⟨fun l u => ?_, fun l u => ?_⟩ <;> by_cases h1 : InArc i a b l u
    · exact iff_of_true (Metric.ball_subset_closedBall (hin l u h1)) (Or.inl h1.onArc)
    · show F l u ∈ _ ↔ _
      rw [hFout l u h1]
      exact hdisc.1 l u
    · exact iff_of_true (hin l u h1) (Or.inl h1)
    · show F l u ∈ _ ↔ _
      rw [hFout l u h1]
      exact hdisc.2 l u
  have hFj : ∀ v ∈ Icc a' b', F j v = D j v := fun v hv =>
    hFout j v fun h => hapart j v h.onArc (onArc_of_mem hv)
  refine ⟨D₂, (p₁, p₂), (q₁, q₂), ⟨⟨fun l u hu => ⟨hFout l u fun h => hu (Or.inl h), ?_⟩,
    hdisc, hmeets⟩, ?_, hselfj, ?_, ?_, ?_, ?_, hpq, ?_, ?_⟩, ?_, ?_⟩
  · exact or_iff_left fun h => hu (Or.inl (hnew_in h))
  · exact eq_empty_of_forall_notMem fun x hx =>
      hx.2.2.1.ne (hinj _ hx.1 _ hx.2.1 (by rw [hx.2.2.2]))
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := hneg _ hx.1
    have h2 := hpos _ hx.2.1
    rw [hx.2.2] at h1
    linarith
  · exact eq_empty_of_forall_notMem fun x hx => hx.2.2.1.ne (hinj _ hx.1 _ hx.2.1
      (by rw [← hF0, ← hF0]; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hx.2.2.2))
  · refine eq_empty_of_forall_notMem fun x hx => hx.2.2.1.ne (hinj' _ hx.1 _ hx.2.1 ?_)
    rw [← hF0, ← hF0]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hx.2.2.2
  · ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine (hmeet x.1 x.2 h1 h2).1 ?_
      rw [← hFj _ h2]
      exact h3
    · intro hx
      have hx' : x.1 ∈ Icc a b ∧ x.2 ∈ Icc a' b' :=
        ⟨Ioo_subset_Icc_self (hpair hx).1, Ioo_subset_Icc_self (hpair hx).2⟩
      refine ⟨hx'.1, hx'.2, ?_⟩
      show F i x.1 = F j x.2
      rw [hFj _ hx'.2]
      exact (hmeet x.1 x.2 hx'.1 hx'.2).2 hx
  · exact Or.inr ⟨rfl, 0, Or.inl (by simp)⟩
  · exact Or.inr ⟨rfl, 0, Or.inr (by simp)⟩
  · show 0 < planeDet (deriv (F i) p₁) (deriv (F j) p₂) ↔ σ' = -1
    have hone : φ (D i p₁ 0) = 1 := by
      rw [hxp₁, hφ1]
      rcases hσ with rfl | rfl <;> simp
    rw [hdet p₁ p₂ hp₁ hp₂ (hxp₁.trans hxp₂.symm) hone]
    have h1 := hdi p₁ (Ioo_subset_Icc_self hp₁)
    have h2 := hdj p₂ (Ioo_subset_Icc_self hp₂)
    have h4 : f (D i p₁ 0) < g (D i p₁ 0) := by
      rw [hxp₁]
      exact hfg _ (habse _ (by rcases hσ with rfl | rfl <;> simp))
    have h3 : 0 < σ * deriv φ (D i p₁ 0) := by
      rw [hxp₁]
      rcases hσ with rfl | rfl
      · simpa using hφu
      · simpa using neg_pos.2 hφd
    have hprod : 0 < σ' * (deriv (D i) p₁ 0 * deriv (D j) p₂ 0 * deriv φ (D i p₁ 0) *
        (g (D i p₁ 0) - f (D i p₁ 0))) := by
      have := mul_pos (mul_pos (mul_pos h1 h2) h3) (sub_pos.2 h4)
      have e : σ * deriv (D i) p₁ 0 * (σ' * deriv (D j) p₂ 0) * (σ * deriv φ (D i p₁ 0)) *
          (g (D i p₁ 0) - f (D i p₁ 0)) = σ * σ * (σ' * (deriv (D i) p₁ 0 * deriv (D j) p₂ 0 *
            deriv φ (D i p₁ 0) * (g (D i p₁ 0) - f (D i p₁ 0)))) := by ring
      rwa [e, hsq.1, one_mul] at this
    rcases hσ' with rfl | rfl
    · refine iff_of_false (by linarith) (by norm_num)
    · exact iff_of_true (by linarith) rfl
  · show p₂ < q₂ ↔ σ = σ'
    rw [← hψ'.lt_iff_lt (Ioo_subset_Icc_self hp₂) (Ioo_subset_Icc_self hq₂)]
    show σ' * D j p₂ 0 < σ' * D j q₂ 0 ↔ σ = σ'
    rw [hxp₂, hxq₂]
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;>
      constructor <;> intro h <;> linarith

end PlaneDiagram

end Diagram
