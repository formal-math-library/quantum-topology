/-
The knot of a long knot, and long knots tied into unknots.
-/
import Canon.Bridge.Proofs.Knot.LongKnot.Isotopy
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Long knots tied into unknots

Every long knot is isotopic to the long knot of a knot: it is moved off the origin and closed up by
the inversion. A tie of it into an unknot is that knot. So long knots tied into unknots give
isotopic knots exactly when they are isotopic.

## Main results

* `Canon.Tie.exists_closure`: the knot of a long knot;
* `Canon.Tie.isLongIsotopic_iff_isIsotopic`: long knots against their ties into unknots.
-/

noncomputable section

open scoped ContDiff NNReal Topology
open Set Filter Function MonotoneInterpolation

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {R : ℝ} {ℓ ℓ' : ℝ → E}

/-- A long knot is moved off the origin through long knots. -/
theorem IsLongKnot.exists_avoiding (h : IsLongKnot R ℓ) :
    ∃ ℓ₁, IsLongIsotopic ℓ ℓ₁ ∧ ∀ s, ℓ₁ s ≠ 0 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨v, hv, hvℓ⟩ : ∃ v : E, ‖v‖ < 1 / (2 * (C + 1)) ∧ v ∉ range ℓ := by
    obtain ⟨v, hv, hv'⟩ := ((h.smooth.of_le (by simp) : ContDiff ℝ 1 ℓ)
      |>.dense_compl_range_of_finrank_lt_finrank (by simp)).inter_open_nonempty
      (Metric.ball 0 (1 / (2 * (C + 1)))) Metric.isOpen_ball ⟨0, by simp; positivity⟩
    exact ⟨v, by simpa using hv, hv'⟩
  have hv1 : ‖v‖ ≤ 1 := hv.le.trans (by rw [div_le_one (by positivity)]; linarith)
  set X : E → E := fun x => b x • (-v) with hX
  have hXs : ContDiff ℝ ∞ X := hbs.smul contDiff_const
  obtain ⟨T, U, hT, hU, hUT, hTU, h0, h1, hfix⟩ := exists_isotopy_of_small hXs fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, show fderiv ℝ X x = (fderiv ℝ b x).smulRight (-v) from
      ((hbs.differentiable (by simp) x).hasFDerivAt.smul_const (-v)).fderiv,
      ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    refine (mul_le_mul (hC x) hv.le (norm_nonneg _) hC0).trans ?_
    push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨fun s => T 1 (ℓ s), ?_, fun s hs => ?_⟩
  · have := IsLongIsotopic.of_family (L := fun u s => T u (ℓ s))
      (hT.comp (contDiff_fst.prodMk (h.smooth.comp contDiff_snd))) (R₀ := max R 2)
      (fun u s hs => by
        rw [h.eq_axis s ((le_max_left _ _).trans hs), hfix]
        simp [hX, b.zero_of_le_dist (x := axis s)
          (by simpa [dist_eq_norm] using (le_max_right _ _).trans hs)])
      (fun u _ s => deriv_comp_ne_zero (h.smooth.differentiable (by simp) s)
        ((hT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
        ((hU.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
        (Eventually.of_forall fun y => hUT u _) (h.deriv_ne_zero s))
      (fun u _ a c e => h.injective (LeftInverse.injective (hUT u) e))
    rwa [show (fun s => T 0 (ℓ s)) = ℓ from funext fun s => h0 _] at this
  · simp only at hs
    rw [h1] at hs
    simp only [hX, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hs
    refine hvℓ ⟨s, ?_⟩
    rwa [b.one_of_mem_closedBall, one_smul] at hs
    rw [mem_closedBall_zero_iff, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact mul_le_one₀ b.le_one (norm_nonneg _) hv1

/-- Every value in the open period is taken by the standard turn. -/
lemma mem_range_turn {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : y ∈ range turn := by
  obtain ⟨hy0, hy1⟩ := hy
  set a := -max 4 (2 / y)
  set b := max 4 (2 / (1 - y))
  have ha : turn a ≤ y := by
    rw [isTurn_turn.eq_left a (neg_le_neg (le_max_left _ _)), inv_neg, neg_neg]
    refine inv_le_of_inv_le₀ hy0 (le_trans ?_ (le_max_right 4 (2 / y)))
    rw [inv_eq_one_div]; gcongr; norm_num
  have hb : y ≤ turn b := by
    rw [isTurn_turn.eq_right b (le_max_left _ _)]
    have : b⁻¹ ≤ 1 - y := inv_le_of_inv_le₀ (by linarith)
      (le_trans (by rw [inv_eq_one_div]; gcongr; norm_num) (le_max_right 4 (2 / (1 - y))))
    linarith
  have hab : a ≤ b := (neg_nonpos.2 (le_max_of_le_left (by norm_num))).trans
    (le_max_of_le_left (by norm_num))
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab contDiff_turn.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- The closed curve of a long knot: it is inverted and run with the standard turn. -/
def closureFun (ℓ : ℝ → E) (t : ℝ) : E :=
  if Int.fract t = 0 then 0 else inversion (ℓ (Function.invFun turn (Int.fract t)))

/-- Near an integer the closed curve is the axis. -/
lemma closureFun_eq_axis (h : IsLongKnot R ℓ) {t : ℝ} {k : ℤ}
    (ht : |t - k| < (max R 4)⁻¹) : closureFun ℓ t = axis (t - k) := by
  have hS : (4 : ℝ) ≤ max R 4 := le_max_right _ _
  have hS' : (max R 4)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hS
  rcases lt_trichotomy t k with hlt | rfl | hgt
  · have hy : 0 < (k : ℝ) - t := sub_pos.2 hlt
    rw [abs_of_neg (by linarith), neg_sub] at ht
    have hfr : Int.fract t = 1 - (k - t) :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k - 1, by push_cast; ring⟩
    have hx : max R 4 ≤ ((k : ℝ) - t)⁻¹ := (le_inv_comm₀ (by linarith) hy).2 ht.le
    have hturn : turn ((k : ℝ) - t)⁻¹ = 1 - (k - t) := by
      rw [isTurn_turn.eq_right _ (hS.trans hx), inv_inv]
    rw [closureFun, if_neg (by rw [hfr]; linarith), hfr, ← hturn,
      invFun_apply isTurn_turn.deriv_pos,
      h.eq_axis _ (((le_max_left _ _).trans hx).trans (le_abs_self _)), inversion_axis, inv_inv,
      neg_sub]
  · simp [closureFun]
  · have hy : 0 < t - (k : ℝ) := sub_pos.2 hgt
    rw [abs_of_pos hy] at ht
    have hfr : Int.fract t = t - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
    have hx : max R 4 ≤ (t - (k : ℝ))⁻¹ := (le_inv_comm₀ (by linarith) hy).2 ht.le
    have hturn : turn (-(t - (k : ℝ))⁻¹) = t - k := by
      rw [isTurn_turn.eq_left _ (neg_le_neg (hS.trans hx)), inv_neg, inv_inv, neg_neg]
    rw [closureFun, if_neg (by rw [hfr]; linarith), hfr, ← hturn,
      invFun_apply isTurn_turn.deriv_pos,
      h.eq_axis _ (((le_max_left _ _).trans hx).trans
        ((le_abs_self _).trans_eq (abs_neg _).symm)),
      inversion_axis, inv_neg, inv_inv, neg_neg, hturn]

/-- **The knot of a long knot.** A long knot off the origin is the long knot of a knot seen in the
identity chart at the origin. -/
theorem exists_closure (h : IsLongKnot R ℓ) (h0 : ∀ s, ℓ s ≠ 0) :
    ∃ (N : Knot) (W : ℝ), IsClear N .refl 0 W ∧ longFun N .refl 0 turn = ℓ := by
  have hd := isTurn_turn.deriv_pos
  have hfr : ∀ t, Int.fract t ≠ 0 → Int.fract t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨(Int.fract_nonneg t).lt_of_ne' ht, Int.fract_lt_one t⟩
  have hint : ∀ t, Int.fract t = 0 → (fun y => closureFun ℓ y) =ᶠ[𝓝 t]
      fun y => axis (y - ⌊t⌋) := fun t ht => by
    have : |t - ⌊t⌋| < (max R 4)⁻¹ := by
      rw [Int.self_sub_floor, ht, abs_zero]; exact inv_pos.2 (by positivity)
    filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - ⌊t⌋|) (by fun_prop)
      continuous_const).mem_nhds this] with y hy using closureFun_eq_axis h hy
  have hnon : ∀ t, Int.fract t ≠ 0 → (fun y => closureFun ℓ y) =ᶠ[𝓝 t]
      fun y => inversion (ℓ (Function.invFun turn (y - ⌊t⌋))) := fun t ht => by
    filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) < t by
        linarith [(hfr t ht).1, Int.self_sub_floor t]) (Int.lt_floor_add_one t)] with y hy
    have hy' : Int.fract y = y - ⌊t⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2], ⌊t⌋, by ring⟩
    rw [closureFun, if_neg (by rw [hy']; linarith [hy.1]), hy']
  have hinv : ∀ t, Int.fract t ≠ 0 →
      HasDerivAt (fun y => Function.invFun turn (y - ⌊t⌋))
        (deriv turn (Function.invFun turn (Int.fract t)))⁻¹ t := fun t ht => by
    have := hasDerivAt_invFun contDiff_turn hd (Function.invFun turn (Int.fract t))
    rw [apply_invFun (mem_range_turn (hfr t ht))] at this
    exact this.comp_sub_const t _
  have hsm : ContDiff ℝ ∞ (closureFun ℓ) := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : Int.fract t = 0
    · exact (contDiff_axis.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (hint t ht)
    · refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (g := inversion)
        (f := fun y => ℓ (Function.invFun turn (y - ⌊t⌋))) t (contDiffAt_inversion (h0 _))
        (h.smooth.contDiffAt.comp t ?_)) (hnon t ht)
      exact ContDiffAt.comp (g := Function.invFun turn) (f := fun y : ℝ => y - ⌊t⌋) t
        (contDiffAt_invFun contDiff_turn hd (mem_range_turn (hfr t ht)))
        (contDiffAt_id.sub contDiffAt_const)
  have hreg : ∀ t, deriv (closureFun ℓ) t ≠ 0 := fun t => by
    by_cases ht : Int.fract t = 0
    · rw [(hint t ht).deriv_eq, deriv_comp_sub_const (f := axis)]
      exact deriv_axis_ne_zero _
    · rw [(hnon t ht).deriv_eq]
      have h1 := (h.smooth.differentiable (by simp) _).hasDerivAt.scomp t (hinv t ht)
      refine deriv_inversion_comp_ne_zero h1.differentiableAt (h0 _) ?_
      rw [show (fun y => ℓ (Function.invFun turn (y - ⌊t⌋))) =
        ℓ ∘ fun y => Function.invFun turn (y - ⌊t⌋) from rfl, h1.deriv]
      exact smul_ne_zero (inv_ne_zero (hd _).ne') (h.deriv_ne_zero _)
  have hinj : ∀ a b, closureFun ℓ a = closureFun ℓ b → (a : UnitAddCircle) = b := fun a b hab => by
    have key : Int.fract a = Int.fract b := by
      simp only [closureFun] at hab
      split_ifs at hab with ha hb hb
      · rw [ha, hb]
      · exact absurd hab.symm (inversion_ne_zero (h0 _))
      · exact absurd hab (inversion_ne_zero (h0 _))
      · have h1 := congrArg inversion hab
        simp only [inversion_inversion] at h1
        have h2 := congrArg turn (h.injective h1)
        rwa [apply_invFun (mem_range_turn (hfr a ha)),
          apply_invFun (mem_range_turn (hfr b hb))] at h2
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 key
    rw [show a = b + z • (1 : ℝ) by simp; linarith, AddCircle.coe_add, add_eq_left]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨z, rfl⟩
  set N := Knot.ofCurve (closureFun ℓ) hsm (fun t => by simp [closureFun]) hreg hinj
  have hN : N.curve = closureFun ℓ := rfl
  obtain ⟨W, hW⟩ := exists_isClear (K := N) (χ := AmbientIsotopy.refl) (t₀ := 0)
    (δ := (max R 4)⁻¹ / 2) (by positivity) fun s hs => by
      rw [hN, closureFun_eq_axis (k := 0) h (by
        simpa using hs.trans_lt (half_lt_self (inv_pos.2 (by positivity))))]
      simp [AmbientIsotopy.refl]
  refine ⟨N, W, hW, funext fun s => ?_⟩
  have hm := isTurn_turn.mem_Ioo s
  rw [longFun, hN, zero_add, closureFun, Int.fract_eq_self.2 ⟨hm.1.le, hm.2⟩, if_neg hm.1.ne',
    invFun_apply hd]
  exact inversion_inversion _

/-- A tie of a long knot into an unknot is the knot of every long knot off the origin isotopic to
it. -/
theorem isIsotopic_closure_of_isTie {U M N : Knot} (hU : U.1.IsUnknot) {χ : AmbientIsotopy}
    {t W : ℝ} (hM : IsTie U χ t ℓ M) (hN : IsClear N .refl 0 W)
    (hℓ : IsLongIsotopic ℓ (longFun N .refl 0 turn)) : M.1.IsIsotopic N.1 := by
  obtain ⟨W₁, -, -, hc, -⟩ := id hM
  obtain ⟨_, -, hR⟩ := hℓ.exists_isLongKnot
  obtain ⟨M₁, hM₁⟩ := exists_isTie hc hR
  have hsum := Knot.IsConnectedSum.of_isTieSum
    (⟨χ, t, _, 0, W, 4, turn, hN, isTurn_turn, hM₁⟩ : IsTieSum U N M₁)
  exact (Knot.type_eq_iff.1 (hℓ.type_eq hM hM₁)).trans (hsum.isIsotopic
    (Link.IsConnectedSum.comm (Knot.isConnectedSum_unknot hU N)) (Link.isIsotopic_refl _)
    (Link.isIsotopic_refl _))

/-- **Long knots and their closures.** Long knots tied into unknots give isotopic knots exactly
when the long knots are isotopic. -/
theorem isLongIsotopic_iff_isIsotopic {U U' M M' : Knot} (hU : U.1.IsUnknot)
    (hU' : U'.1.IsUnknot) {χ χ' : AmbientIsotopy} {t t' : ℝ} (hM : IsTie U χ t ℓ M)
    (hM' : IsTie U' χ' t' ℓ' M') : IsLongIsotopic ℓ ℓ' ↔ M.1.IsIsotopic M'.1 := by
  obtain ⟨-, -, S, -, hℓ, -⟩ := id hM
  obtain ⟨-, -, S', -, hℓ', -⟩ := id hM'
  obtain ⟨ℓ₁, e, h0⟩ := hℓ.exists_avoiding
  obtain ⟨_, -, hR⟩ := e.exists_isLongKnot
  obtain ⟨N, W, hN, rfl⟩ := exists_closure hR h0
  have hMN := isIsotopic_closure_of_isTie hU hM hN e
  refine ⟨fun h => hMN.trans (isIsotopic_closure_of_isTie hU' hM' hN (h.symm.trans e)).symm,
    fun h => ?_⟩
  obtain ⟨ℓ₂, e', h0'⟩ := hℓ'.exists_avoiding
  obtain ⟨_, -, hR'⟩ := e'.exists_isLongKnot
  obtain ⟨N', W', hN', rfl⟩ := exists_closure hR' h0'
  obtain ⟨ψ, hψ⟩ := exists_isotopy_curve
    ((hMN.symm.trans h).trans (isIsotopic_closure_of_isTie hU' hM' hN' e')) 0
  have hc := hN.transport hψ
  rw [add_zero] at hc
  have := isLongIsotopic_longFun_of_chart hc hN' isTurn_turn
  have ht := longFun_transport (χ := AmbientIsotopy.refl) (t₀ := 0) hψ turn
  rw [add_zero] at ht
  exact (e.trans (ht ▸ this)).trans e'.symm

end Canon.Tie
