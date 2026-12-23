/-
The changes of charts of the triangulated Fermat surface are analytic.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Chart
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Changes of charts of the Fermat surface

The chart around a vertex of colour `k` is the chart of the first colour after `k` turns of the
colours.  Turning once changes the `N`-th power `u` of the coordinate into `-(1 + u) / u`, and
translating multiplies the coordinate by a root of unity, so the changes of charts are analytic.

## Main results

* `Knot.CassonGordon.CyclicSurface.chart`: the chart around the vertex `(k, x)`.
* `Knot.CassonGordon.CyclicSurface.analyticAt_chart_comp_symm`: the changes of charts.
* `Knot.CassonGordon.CyclicSurface.chart_translate`: translations in the charts.
-/

open Set Function Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- A continuous function whose positive power is analytic and not zero at a point is analytic
there. -/
theorem Complex.analyticAt_of_pow {F G : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hF : ContinuousAt F z₀) (hG : AnalyticAt ℂ G z₀) (h : ∀ᶠ z in 𝓝 z₀, F z ^ n = G z)
    (h0 : G z₀ ≠ 0) : AnalyticAt ℂ F z₀ := by
  have hF0 : F z₀ ≠ 0 := fun e => h0 (by rw [← h.self_of_nhds, e, zero_pow hn])
  set R : ℂ → ℂ := fun z => F z₀ * (G z / G z₀) ^ ((n : ℂ)⁻¹) with hR
  have hone : G z₀ / G z₀ ∈ Complex.slitPlane := by
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  have hRa : AnalyticAt ℂ R z₀ :=
    analyticAt_const.mul ((hG.div analyticAt_const h0).cpow analyticAt_const hone)
  have hR0 : R z₀ = F z₀ := by simp [hR, div_self h0]
  have hRn : ∀ z, R z ^ n = G z := fun z => by
    rw [hR]
    simp only [mul_pow, Complex.cpow_nat_inv_pow _ hn]
    rw [h.self_of_nhds, mul_div_cancel₀ _ h0]
  have hev : ∀ᶠ z in 𝓝 z₀, R z = F z := by
    have hq : Tendsto (fun z => F z / R z) (𝓝 z₀) (𝓝 1) := by
      have := hF.div hRa.continuousAt (by rwa [hR0])
      rwa [ContinuousAt, Pi.div_apply, hR0, div_self hF0] at this
    have hfin : {a : ℂ | a ^ n = 1 ∧ a ≠ 1}.Finite :=
      (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun a ha => by
        simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using ha.1
    filter_upwards [h, hq.eventually (hfin.isClosed.isOpen_compl.mem_nhds (by simp)),
      hRa.continuousAt.eventually_ne (by rwa [hR0] : R z₀ ≠ 0)] with z hz hz' hz0
    by_contra hne
    refine hz' ⟨?_, fun e => hne ((div_eq_one_iff_eq hz0).1 e).symm⟩
    rw [div_pow, hz, ← hRn z, div_self (pow_ne_zero _ hz0)]
  exact hRa.congr hev

namespace Knot.CassonGordon.CyclicSurface

/-- The shape is the number in the closed upper half plane with the given moduli. -/
theorem eq_shape {l : Fin 3 → ℝ} (hl : l ∈ stdSimplex ℝ (Fin 3)) (h : 0 < l 0) {v : ℂ}
    (ha : ‖v‖ = (1 - l 0) / (1 - l 2)) (hb : ‖1 + v‖ = (1 - l 1) / (1 - l 2)) (hv : 0 ≤ v.im) :
    v = shape l := by
  have e1 : Complex.normSq v = Complex.normSq (shape l) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, ha, norm_shape hl h]
  have e2 : Complex.normSq (1 + v) = Complex.normSq (1 + shape l) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, hb, norm_one_add_shape hl h]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, zero_add] at e1 e2
  have hre : v.re = (shape l).re := by nlinarith
  refine Complex.ext hre ?_
  have : 0 ≤ (shape l).im := Real.sqrt_nonneg _
  nlinarith

variable {N : ℕ} [NeZero N] [Fact (1 < N)]

/-- **Turning the colours in coordinates.**  Where both coordinates are defined, the `N`-th
power `u` of the coordinate becomes `-(1 + u) / u`. -/
theorem coordinateFun_turn_pow {p : CyclicSurface N} {x y : ZMod N} (hx : p ∈ star 0 x)
    (hy : turn p ∈ star 0 y) :
    coordinateFun p ^ N ≠ 0 ∧
      coordinateFun (turn p) ^ N = -(1 + coordinateFun p ^ N) / coordinateFun p ^ N := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  simp only [turn_point] at hy ⊢
  have h0 : 0 < l.1 0 := (point_mem_star.1 hx).2
  have h1 : 0 < l.1 1 := (point_mem_star.1 hy).2
  have h0' : 0 < (turnWeights l).1 0 := h1
  rw [coordinateFun_point t l h0, coordinateFun_point _ _ h0', coordinate_pow, coordinate_pow]
  obtain ⟨p1, p2⟩ := one_sub_pos l.2 h0
  have hs := l.2.2
  rw [Fin.sum_univ_three] at hs
  have hu0 : shape l.1 ≠ 0 := fun e => by
    have := norm_shape l.2 h0
    rw [e, norm_zero, eq_comm, div_eq_zero_iff] at this
    have := l.2.1 2
    rcases ‹_ ∨ _› with e' | e' <;> linarith
  have hp0 : 1 - l.1 0 ≠ 0 := by
    have := l.2.1 2
    intro e
    linarith
  have key : -(1 + shape l.1) / shape l.1 = shape (turnWeights l).1 := by
    refine eq_shape (turnWeights l).2 h0' ?_ ?_ ?_
    · rw [norm_div, norm_neg, norm_one_add_shape l.2 h0, norm_shape l.2 h0]
      show _ = (1 - l.1 1) / (1 - l.1 0)
      field_simp
    · rw [show 1 + -(1 + shape l.1) / shape l.1 = -1 / shape l.1 by field_simp; ring, norm_div,
        norm_neg, norm_one, norm_shape l.2 h0]
      show _ = (1 - l.1 2) / (1 - l.1 0)
      field_simp
    · have him : 0 ≤ (shape l.1).im := Real.sqrt_nonneg _
      have hn := Complex.normSq_pos.2 hu0
      rw [show -(1 + shape l.1) / shape l.1 = -1 - (shape l.1)⁻¹ by field_simp; ring]
      simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.inv_im, neg_zero,
        zero_sub, neg_div, neg_neg]
      exact div_nonneg him hn.le
  have hlevel : (Triangle.turn t).2 = t.2 := rfl
  rw [signedShape, signedShape, hlevel, ← key]
  cases t.2
  · exact ⟨hu0, rfl⟩
  · exact ⟨(map_ne_zero _).2 hu0, by simp⟩

/-- The `k`-fold turn of the colours. -/
def turns : Fin 3 → CyclicSurface N ≃ₜ CyclicSurface N :=
  ![Homeomorph.refl _, turn, turn.trans turn]

omit [NeZero N] [Fact (1 < N)] in
/-- The turned point at the first colour is the point at colour `k`. -/
theorem turns_apply (k : Fin 3) (p : CyclicSurface N) (i : Fin 3) :
    (turns k p).1 i = p.1 (i + k) := by
  fin_cases k
  · exact congrArg p.1 (add_zero i).symm
  · rfl
  · exact congrArg p.1 (by fin_cases i <;> rfl)

omit [NeZero N] [Fact (1 < N)] in
/-- The turns add. -/
theorem turns_add (k j : Fin 3) (p : CyclicSurface N) :
    turns (k + j) p = turns j (turns k p) :=
  Subtype.ext <| funext fun i => by
    rw [turns_apply, turns_apply, turns_apply, add_assoc, add_comm k j]

omit [NeZero N] [Fact (1 < N)] in
/-- The star of colour `k` is the star of the first colour, turned. -/
theorem turns_mem_star_iff (k : Fin 3) (x : ZMod N) (p : CyclicSurface N) :
    turns k p ∈ star 0 x ↔ p ∈ star k x := by
  show 0 < (turns k p).1 0 x ↔ 0 < p.1 k x
  rw [turns_apply, zero_add]

/-- **The chart around the vertex `x` of colour `k`.** -/
def chart (k : Fin 3) (x : ZMod N) : OpenPartialHomeomorph (CyclicSurface N) ℂ :=
  (turns k).toOpenPartialHomeomorph.trans (vertexChart x)

/-- The source of a chart is the star of its vertex. -/
theorem chart_source (k : Fin 3) (x : ZMod N) :
    (chart k x : OpenPartialHomeomorph (CyclicSurface N) ℂ).source = star k x := by
  ext p
  simp only [chart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, mem_preimage]
  exact turns_mem_star_iff k x p

/-- The value of a chart. -/
theorem chart_apply (k : Fin 3) (x : ZMod N) (p : CyclicSurface N) :
    chart k x p = coordinateFun (turns k p) := rfl

/-- **The changes of charts are analytic.** -/
theorem analyticAt_chart_comp_symm (k k' : Fin 3) (x x' : ZMod N) {z : ℂ}
    (hz : z ∈ ((chart k x).symm.trans (chart k' x')).source) :
    AnalyticAt ℂ ((chart k x).symm.trans (chart k' x')) z := by
  set T : OpenPartialHomeomorph ℂ ℂ := (chart k x).symm.trans (chart k' x') with hT
  have hev : ∀ᶠ w in 𝓝 z, w ∈ T.source := T.open_source.mem_nhds hz
  have hmem : ∀ w ∈ T.source, (chart k x).symm w ∈ star k x ∧ (chart k x).symm w ∈ star k' x' ∧
      coordinateFun (turns k ((chart k x).symm w)) = w := fun w hw => by
    rw [hT, OpenPartialHomeomorph.trans_source] at hw
    obtain ⟨h1, h2⟩ := hw
    refine ⟨?_, by simpa [chart_source] using h2, ?_⟩
    · rw [← chart_source]
      exact (chart k x).map_target h1
    · rw [← chart_apply k x]
      exact (chart k x).right_inv h1
  have hTv : ∀ w, T w = coordinateFun (turns k' ((chart k x).symm w)) := fun w => rfl
  have hTc : ContinuousAt T z := T.continuousAt hz
  -- same colour: the identity
  by_cases hkk : k' = k
  · subst hkk
    refine analyticAt_id.congr ?_
    filter_upwards [hev] with w hw
    rw [hTv, (hmem w hw).2.2]
    rfl
  -- one or two turns further
  have hcases : k' = k + 1 ∨ k = k' + 1 :=
    (show ∀ a b : Fin 3, ¬b = a → b = a + 1 ∨ a = b + 1 by decide) k k' hkk
  rcases hcases with rfl | rfl
  · refine Complex.analyticAt_of_pow (NeZero.ne N) hTc
      (G := fun w => -(1 + w ^ N) / w ^ N) ?_ ?_ ?_
    · have h := (hmem z hz)
      have := coordinateFun_turn_pow ((turns_mem_star_iff k x _).2 h.1)
        (show turns 1 (turns k _) ∈ star 0 x' by
          rw [← turns_add]; exact (turns_mem_star_iff _ x' _).2 h.2.1)
      rw [h.2.2] at this
      exact ((analyticAt_const.add (analyticAt_id.pow N)).neg).div (analyticAt_id.pow N) this.1
    · filter_upwards [hev] with w hw
      have h := hmem w hw
      have := coordinateFun_turn_pow ((turns_mem_star_iff k x _).2 h.1)
        (show turns 1 (turns k _) ∈ star 0 x' by
          rw [← turns_add]; exact (turns_mem_star_iff _ x' _).2 h.2.1)
      rw [h.2.2] at this
      rw [hTv, turns_add]
      exact this.2
    · have h := hmem z hz
      have := coordinateFun_turn_pow ((turns_mem_star_iff k x _).2 h.1)
        (show turns 1 (turns k _) ∈ star 0 x' by
          rw [← turns_add]; exact (turns_mem_star_iff _ x' _).2 h.2.1)
      rw [h.2.2] at this
      show -(1 + z ^ N) / z ^ N ≠ 0
      intro e
      rw [div_eq_zero_iff, neg_eq_zero] at e
      refine e.elim (fun e => ?_) this.1
      -- `z ^ N = -1` is outside the range of the chart
      have hr : z ∈ chartRange N := by
        rw [hT, OpenPartialHomeomorph.trans_source] at hz
        have h1 : z ∈ (chart k x).target := hz.1
        simp only [chart, OpenPartialHomeomorph.trans_target] at h1
        exact h1.1
      exact hr (by rw [eq_neg_of_add_eq_zero_right e]; simp)
  · refine Complex.analyticAt_of_pow (NeZero.ne N) hTc (G := fun w => -1 / (1 + w ^ N)) ?_ ?_ ?_
    all_goals
      have key : ∀ w ∈ T.source, 1 + w ^ N ≠ 0 ∧ T w ^ N = -1 / (1 + w ^ N) := fun w hw => by
        have h := hmem w hw
        have := coordinateFun_turn_pow ((turns_mem_star_iff k' x' _).2 h.2.1)
          (show turns 1 (turns k' _) ∈ star 0 x by
            rw [← turns_add]; exact (turns_mem_star_iff _ x _).2 h.1)
        rw [show turn (turns k' ((chart (k' + 1) x).symm w)) =
          turns (k' + 1) ((chart (k' + 1) x).symm w) from (turns_add k' 1 _).symm, h.2.2] at this
        obtain ⟨hv, hw'⟩ := this
        rw [← hTv] at hv hw'
        have he : 1 + w ^ N = -1 / T w ^ N := by
          rw [hw']
          field_simp
          ring
        refine ⟨by rw [he]; exact div_ne_zero (neg_ne_zero.2 one_ne_zero) hv, ?_⟩
        rw [he]
        field_simp
    · exact analyticAt_const.div (analyticAt_const.add (analyticAt_id.pow N)) (key z hz).1
    · filter_upwards [hev] with w hw
      exact (key w hw).2
    · exact div_ne_zero (neg_ne_zero.2 one_ne_zero) (key z hz).1

omit [Fact (1 < N)] in
/-- The coordinate of a translated triangle. -/
theorem coordinate_translate (u w : ZMod N) (t : Triangle N) (l : Fin 3 → ℝ) :
    coordinate (Triangle.translate u w t) l = rootPower (-u - w) * coordinate t l := by
  rw [coordinate, coordinate, Triangle.vertex_translate]
  simp only [rootPower, AddChar.map_add_eq_mul, Circle.coe_mul, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [show (Triangle.translate u w t).2 = t.2 from rfl]
  ring

omit [NeZero N] [Fact (1 < N)] in
/-- Translation and turning. -/
theorem turns_translate (k : Fin 3) (u w : ZMod N) (p : CyclicSurface N) :
    turns k (translate u w p) =
      translate (![u, w, -u - w] k) (![u, w, -u - w] (k + 1)) (turns k p) := by
  refine Subtype.ext (funext fun i => funext fun x => ?_)
  rw [turns_apply]
  show p.1 (i + k) (x - ![u, w, -u - w] (i + k)) =
    (turns k p).1 i (x - ![![u, w, -u - w] k, ![u, w, -u - w] (k + 1),
      -(![u, w, -u - w] k) - ![u, w, -u - w] (k + 1)] i)
  rw [turns_apply]
  fin_cases k <;> fin_cases i <;> simp <;> ring_nf

/-- **Translations in the charts**: the coordinate around the moved vertex is the coordinate
times a root of unity. -/
theorem chart_translate (k : Fin 3) (x : ZMod N) (u w : ZMod N) {p : CyclicSurface N}
    (hp : p ∈ star k x) :
    translate u w p ∈ star k (x + ![u, w, -u - w] k) ∧
      chart k (x + ![u, w, -u - w] k) (translate u w p) =
        rootPower (![u, w, -u - w] (k + 2)) * chart k x p := by
  have hmem : translate u w p ∈ star k (x + ![u, w, -u - w] k) := by
    show 0 < p.1 k (x + ![u, w, -u - w] k - ![u, w, -u - w] k)
    rwa [add_sub_cancel_right]
  refine ⟨hmem, ?_⟩
  have hmem' := (turns_mem_star_iff k _ _).2 hmem
  rw [turns_translate] at hmem'
  rw [chart_apply, chart_apply, turns_translate]
  have hq := (turns_mem_star_iff k x p).2 hp
  obtain ⟨⟨t, l⟩, he⟩ := surjective_point (turns k p)
  rw [← he] at hq hmem' ⊢
  simp only [translate_point] at hmem' ⊢
  rw [coordinateFun_point _ _ (point_mem_star.1 hmem').2,
    coordinateFun_point t l (point_mem_star.1 hq).2, coordinate_translate]
  congr 2
  fin_cases k <;> simp <;> ring_nf

end Knot.CassonGordon.CyclicSurface
