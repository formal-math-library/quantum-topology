/-
Variations of the quotient with prescribed poles along the two circles.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuotient

/-!
# The variations of the quotient vanish

A variation `f` of the quotient `N (-z) / N z` that is tangent to the two circles on the edges of
the quadrant gives the function `f N² / γ`, real on the real and imaginary on the imaginary edge.
Its reflection is an odd entire function, of growth below `z ^ 4 c` when `f` vanishes at infinity,
with the `4 c + 1` zeros at the corner and over the poles: so it is zero.

## Main results

* `FloerAnalysis.Link.eqOn_zero_of_axes`: the statement for the reflected function.
* `FloerAnalysis.Link.eqOn_zero_of_tangent`: a tangent variation that vanishes at both ends is
  zero.
-/

open Complex Filter Topology Set Asymptotics
open scoped ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-- The point of the closed quadrant with the absolute values of the two parts. -/
private def absPair (z : ℂ) : ℂ := ⟨|z.re|, |z.im|⟩

/-- A function on the closed quadrant, real on the real and imaginary on the imaginary edge,
continued by the two reflections. -/
private def axesExtend (R : ℂ → ℂ) (z : ℂ) : ℂ :=
  ⟨if 0 ≤ z.re then (R (absPair z)).re else -(R (absPair z)).re,
    if 0 ≤ z.im then (R (absPair z)).im else -(R (absPair z)).im⟩

/-- **Functions with the two symmetries and many zeros.**  A function holomorphic on the quadrant
and continuous up to the edges, real on the real and imaginary on the imaginary one, with zeros
at the corner and at `c` points and growing less than `z ^ (4 c)` is zero. -/
theorem eqOn_zero_of_axes {R : ℂ → ℂ} {F : Finset ℂ} (hF : ↑F ⊆ quadrant)
    (hc : ContinuousOn R closedQuadrant) (hd : DifferentiableOn ℂ R quadrant)
    (hre : ∀ z ∈ closedQuadrant, z.im = 0 → (R z).im = 0)
    (him : ∀ z ∈ closedQuadrant, z.re = 0 → (R z).re = 0)
    (h0 : R 0 = 0) (hR : ∀ a ∈ F, R a = 0)
    (hinf : Tendsto (fun z => R z / z ^ (4 * F.card)) (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 0)) :
    EqOn R 0 closedQuadrant := by
  classical
  have hq : ∀ z, absPair z ∈ closedQuadrant := fun z => ⟨abs_nonneg z.re, abs_nonneg z.im⟩
  have hqc : Continuous absPair := by
    have : absPair = fun z => equivRealProdCLM.symm (|z.re|, |z.im|) := by
      funext z
      exact Complex.ext (by simp [absPair]) (by simp [absPair])
    rw [this]
    fun_prop
  set g := axesExtend R
  have hA : Continuous fun z => R (absPair z) := hc.comp_continuous hqc hq
  have hgc : Continuous g := by
    have e : g = fun z => equivRealProdCLM.symm
        (if 0 ≤ z.re then (R (absPair z)).re else -(R (absPair z)).re,
          if 0 ≤ z.im then (R (absPair z)).im else -(R (absPair z)).im) := by
      funext z
      exact Complex.ext (by simp [g, axesExtend]) (by simp [g, axesExtend])
    rw [e]
    refine equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · refine Continuous.if_le (continuous_re.comp hA) (continuous_re.comp hA).neg continuous_const
        continuous_re fun z hz => ?_
      have h := him _ (hq z) (by simp [absPair, ← hz])
      simp [h]
    · refine Continuous.if_le (continuous_im.comp hA) (continuous_im.comp hA).neg continuous_const
        continuous_im fun z hz => ?_
      have h := hre _ (hq z) (by simp [absPair, ← hz])
      simp [h]
  -- on the four open quadrants
  have hquad : IsOpen quadrant :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hgd : Differentiable ℂ g := by
    refine differentiableOn_univ.1 (differentiableOn_of_off_axes isOpen_univ hgc.continuousOn
      countable_empty fun z _ hzr hzi _ => ?_)
    have hRd : ∀ y ∈ quadrant, DifferentiableAt ℂ R y := fun y hy =>
      hd.differentiableAt (hquad.mem_nhds hy)
    rcases lt_or_gt_of_ne hzr with hr | hr <;> rcases lt_or_gt_of_ne hzi with hi | hi
    · refine ((hRd (-z) ⟨by simpa using hr, by simpa using hi⟩).comp z
        (f := fun y : ℂ => -y) differentiableAt_id.neg).neg.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hr,
        (isOpen_lt continuous_im continuous_const).mem_nhds hi] with y hy hy'
      have e : absPair y = -y :=
        Complex.ext (by simp [absPair, abs_of_neg hy]) (by simp [absPair, abs_of_neg hy'])
      apply Complex.ext <;> simp [g, axesExtend, e, not_le.2 hy, not_le.2 hy']
    · have hd' : DifferentiableAt ℂ (fun y => -R (-y)) (conj z) :=
        ((hRd (-conj z) ⟨by simpa using hr, by simpa using hi⟩).comp (conj z)
          (f := fun y : ℂ => -y) differentiableAt_id.neg).neg
      refine DifferentiableAt.congr_of_eventuallyEq
        (f := conj ∘ (fun y => -R (-y)) ∘ conj) (by simpa using hd'.conj_conj) ?_
      · filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hr,
          (isOpen_lt continuous_const continuous_im).mem_nhds hi] with y hy hy'
        have e : absPair y = -conj y :=
          Complex.ext (by simp [absPair, abs_of_neg hy]) (by simp [absPair, abs_of_pos hy'])
        apply Complex.ext <;> simp [g, axesExtend, e, not_le.2 hy, le_of_lt hy']
    · refine DifferentiableAt.congr_of_eventuallyEq (f := conj ∘ R ∘ conj)
        (by simpa using
          (hRd (conj z) ⟨by simpa using hr, by simpa using hi⟩).conj_conj) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr,
        (isOpen_lt continuous_im continuous_const).mem_nhds hi] with y hy hy'
      have e : absPair y = conj y :=
        Complex.ext (by simp [absPair, abs_of_pos hy]) (by simp [absPair, abs_of_neg hy'])
      apply Complex.ext <;> simp [g, axesExtend, e, le_of_lt hy, not_le.2 hy']
    · refine (hRd z ⟨hr, hi⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr,
        (isOpen_lt continuous_const continuous_im).mem_nhds hi] with y hy hy'
      have e : absPair y = y :=
        Complex.ext (by simp [absPair, abs_of_pos hy]) (by simp [absPair, abs_of_pos hy'])
      apply Complex.ext <;> simp [g, axesExtend, e, le_of_lt hy, le_of_lt hy']
  have hnorm : ∀ z, ‖g z‖ = ‖R (absPair z)‖ := fun z => by
    simp only [Complex.norm_def, normSq_apply, g, axesExtend]
    congr 1
    split_ifs <;> ring
  have hqnorm : ∀ z, ‖absPair z‖ = ‖z‖ := fun z => by
    simp [Complex.norm_def, normSq_apply, absPair, abs_mul_abs_self]
  -- growth
  set n := 4 * F.card
  have hglim : Tendsto (fun z => g z / z ^ n) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hqq : Tendsto absPair (cocompact ℂ) (cocompact ℂ ⊓ 𝓟 closedQuadrant) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall hq)⟩
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1
        ((tendsto_norm_cobounded_atTop (E := ℂ)).congr fun z => (hqnorm z).symm)
    refine ((tendsto_zero_iff_norm_tendsto_zero.1 hinf).comp hqq).congr fun z => ?_
    simp [norm_pow, hnorm, hqnorm, n]
  -- the polynomial
  obtain ⟨T, hTn, hTl, hTe⟩ := exists_polynomial_of_entire
    (hgd.add ((differentiable_id (𝕜 := ℂ) (E := ℂ)).pow n)) (n := n) one_ne_zero (by
      have h1 := hglim.add (tendsto_const_nhds (x := (1 : ℂ)))
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      have hz' : z ≠ 0 := hz
      simp [add_div, hz'])
  set Q := T - Polynomial.X ^ n with hQ
  have hQe : ∀ z, Q.eval z = g z := fun z => by
    rw [hQ, Polynomial.eval_sub, ← hTe]
    simp
  have hQd : Q.degree < (n : ℕ) := by
    have hT0 : T ≠ 0 := fun h => by simp [h] at hTl
    have hdeg : T.degree = (Polynomial.X ^ n : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hT0, hTn]
    have := Polynomial.degree_sub_lt_left hdeg hT0 (by simp [hTl])
    rwa [Polynomial.degree_eq_natDegree hT0, hTn] at this
  -- the zeros
  let Z : Finset ℂ := insert 0 (((F ∪ F.image fun z : ℂ => conj z) ∪ F.image fun z : ℂ => -z) ∪
    F.image fun z : ℂ => -conj z)
  have hZ : ∀ z ∈ Z, g z = 0 := by
    intro z hz
    have : R (absPair z) = 0 := by
      simp only [Z, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with rfl | ((h | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
      · have : absPair 0 = 0 := Complex.ext (by simp [absPair]) (by simp [absPair])
        rw [this, h0]
      all_goals
        obtain ⟨h1, h2⟩ := hF h
        first
        | rw [show absPair z = z from Complex.ext (by simp [absPair, h1.le])
            (by simp [absPair, h2.le]), hR z h]
        | rw [show absPair _ = a from Complex.ext (by simp [absPair, h1.le])
            (by simp [absPair, h2.le]), hR a h]
    simp only [g, axesExtend, this]
    simp
    rfl
  have hcard : Z.card = n + 1 := by
    have hs : ∀ {a b : ℂ}, a ∈ F → b ∈ F → a ≠ conj b ∧ a ≠ -b ∧ a ≠ -conj b ∧
        conj a ≠ -b ∧ conj a ≠ -conj b ∧ -a ≠ -conj b := fun {a b} ha hb => by
      obtain ⟨a1, a2⟩ := hF ha
      obtain ⟨b1, b2⟩ := hF hb
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have e1 := congrArg re h
        have e2 := congrArg im h
        simp at e1 e2
        linarith
    have h0' : ∀ a ∈ F, a ≠ 0 := fun a ha h => by
      obtain ⟨a1, -⟩ := hF ha
      simp [h] at a1
    rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_image_of_injective _ neg_injective,
      Finset.card_image_of_injective _ (starRingEnd ℂ).injective, Finset.card_image_of_injective]
    · show _ = 4 * F.card + 1
      ring
    · exact fun a b h => (starRingEnd ℂ).injective (neg_injective h)
    · rw [Finset.disjoint_left]
      rintro a ha hmem
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hmem
      exact (hs ha hb).1 rfl
    · rw [Finset.disjoint_left]
      rintro a ha hmem
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hmem
      rcases Finset.mem_union.1 ha with ha | ha
      · exact (hs ha hb).2.1 rfl
      · obtain ⟨a, ha, h⟩ := Finset.mem_image.1 ha
        exact (hs ha hb).2.2.2.1 h
    · rw [Finset.disjoint_left]
      rintro a ha hmem
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hmem
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact (hs ha hb).2.2.1 rfl
        · obtain ⟨a, ha, h⟩ := Finset.mem_image.1 ha
          exact (hs ha hb).2.2.2.2.1 h
      · obtain ⟨a, ha, h⟩ := Finset.mem_image.1 ha
        exact (hs ha hb).2.2.2.2.2 h
    · simp only [Finset.mem_union, Finset.mem_image, map_eq_zero, neg_eq_zero, not_or, not_exists,
        not_and]
      exact ⟨⟨⟨fun h => h0' 0 h rfl, h0'⟩, h0'⟩, h0'⟩
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Z
    (hQd.trans (by rw [hcard]; exact WithBot.coe_lt_coe.2 (Nat.lt_succ_self n)))
    fun z hz => (hQe z).trans (hZ z hz)
  intro z hz
  have hg0 : g z = 0 := by rw [← hQe, hQ0, Polynomial.eval_zero]
  have e : absPair z = z :=
    Complex.ext (by simp [absPair, hz.1]) (by simp [absPair, hz.2])
  have h1 := congrArg re hg0
  have h2 := congrArg im hg0
  simp [g, axesExtend, e, hz.1, hz.2] at h1 h2
  exact Complex.ext (by simpa using h1) (by simpa using h2)

/-- In the coordinate `f N² / γ` the tangent lines of the two circles at the values of the quotient
are the real and the imaginary line. -/
theorem tangent_iff {m : ℕ} (hm : Even m) (τ : ℝ) (x : Fin m → ℝ) {z : ℂ}
    (hz : z.im = 0 ∨ z.re = 0) (hN : freePoly (1 - τ * I) x z ≠ 0) (δ : ℂ) :
    (z.im = 0 → (δ.im + τ * (conj (freeQuotient (1 - τ * I) x z) * δ).re = 0 ↔
        (δ * freePoly (1 - τ * I) x z ^ 2 / (1 - τ * I)).im = 0)) ∧
      (z.re = 0 → ((conj (freeQuotient (1 - τ * I) x z) * δ).re - τ * δ.im = 0 ↔
        (δ * freePoly (1 - τ * I) x z ^ 2 / (1 - τ * I)).re = 0)) := by
  obtain ⟨A, O, h1, h2, hA, hOr, hOi⟩ := freePoly_split hm τ x z hz
  rw [freeQuotient, h1, h2]
  rw [h1] at hN
  set γ : ℂ := 1 - τ * I
  have hγ : γ ≠ 0 := fun h => by simpa [γ] using congrArg re h
  set r := δ * (A + γ * O) ^ 2 / γ
  have hA' := conj_eq_iff_im.1 hA
  have hD : normSq (A + γ * O) ≠ 0 := normSq_eq_zero.not.2 hN
  have hδ : δ = γ * r * conj (A + γ * O) ^ 2 / (normSq (A + γ * O) : ℂ) ^ 2 := by
    rw [← mul_conj]
    simp only [r]
    have : conj (A + γ * O) ≠ 0 := (map_ne_zero _).2 hN
    field_simp
  have hδe : conj ((A - γ * O) / (A + γ * O)) * δ =
      γ * r * (conj (A - γ * O) * conj (A + γ * O)) / (normSq (A + γ * O) : ℂ) ^ 2 := by
    rw [map_div₀, ← mul_conj]
    simp only [r]
    have : conj (A + γ * O) ≠ 0 := (map_ne_zero _).2 hN
    field_simp
  have hT : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  constructor <;> intro h
  · have hO := conj_eq_iff_im.1 (hOr h)
    have key : δ.im + τ * (conj ((A - γ * O) / (A + γ * O)) * δ).re =
        (1 + τ ^ 2) / normSq (A + γ * O) * r.im := by
      rw [hδe, hδ, ← ofReal_pow, div_ofReal_re, div_ofReal_im]
      field_simp
      simp [γ, normSq_apply, hA', hO, pow_two]
      ring
    rw [key]
    simp [hD, hT]
  · have hO : O.re = 0 := by
      have := congrArg re (hOi h)
      simp at this
      linarith
    have key : (conj ((A - γ * O) / (A + γ * O)) * δ).re - τ * δ.im =
        (1 + τ ^ 2) / normSq (A + γ * O) * r.re := by
      rw [hδe, hδ, ← ofReal_pow, div_ofReal_re, div_ofReal_im]
      field_simp
      simp [γ, normSq_apply, hA', hO, pow_two]
      ring
    rw [key]
    simp [hD, hT]

/-- **No variation of the quotient.**  A holomorphic variation tangent to the two circles along the
edges, of order below two at the poles and zero at both ends, vanishes. -/
theorem eqOn_zero_of_tangent {τ : ℝ} {F : Finset ℂ} (hF : ↑F ⊆ quadrant)
    {x : Fin (2 * F.card) → ℝ}
    (hN : ∀ z ∈ closedQuadrant, freePoly (1 - τ * I) x z = 0 ↔ z ∈ F) {f : ℂ → ℂ}
    (hc : ContinuousOn f (closedQuadrant \ ↑F)) (hd : DifferentiableOn ℂ f (quadrant \ ↑F))
    (hpole : ∀ a ∈ F, Tendsto (fun z => (z - a) ^ 2 * f z) (𝓝[≠] a) (𝓝 0))
    (hre : ∀ z ∈ closedQuadrant, z.im = 0 →
      (f z).im + τ * (conj (freeQuotient (1 - τ * I) x z) * f z).re = 0)
    (him : ∀ z ∈ closedQuadrant, z.re = 0 →
      (conj (freeQuotient (1 - τ * I) x z) * f z).re - τ * (f z).im = 0)
    (h0 : f 0 = 0) (hinf : Tendsto f (cocompact ℂ ⊓ 𝓟 closedQuadrant) (𝓝 0)) :
    EqOn f 0 (closedQuadrant \ ↑F) := by
  classical
  set γ : ℂ := 1 - τ * I
  have hγ : γ ≠ 0 := fun h => by simpa [γ] using congrArg re h
  set N := freePoly γ x
  have hNd : Differentiable ℂ N := by
    unfold N freePoly
    fun_prop
  set R : ℂ → ℂ := fun z => if z ∈ F then 0 else f z * N z ^ 2 / γ
  have hquad : IsOpen quadrant :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hFne : ∀ z, (z.im = 0 ∨ z.re = 0) → z ∉ F := fun z hz hzF => by
    obtain ⟨h1, h2⟩ := hF hzF
    rcases hz with h | h <;> simp [h] at *
  have hR : ∀ z ∉ F, R z = f z * N z ^ 2 / γ := fun z hz => if_neg hz
  have hnhd : ∀ z ∉ F, (↑F : Set ℂ)ᶜ ∈ 𝓝 z := fun z hz =>
    F.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  have hRc : ContinuousOn R closedQuadrant := by
    intro z hz
    by_cases hzF : z ∈ F
    · refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds, show R z = 0 from if_pos hzF]
      have hne : ∀ᶠ y in 𝓝[≠] z, y ∉ F := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds ((F.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (x := z) (by simp)), self_mem_nhdsWithin] with y hy hyz hyF
        exact hy (Finset.mem_erase.2 ⟨hyz, hyF⟩)
      have hsl : Tendsto (slope N z) (𝓝[≠] z) (𝓝 (deriv N z)) :=
        hasDerivAt_iff_tendsto_slope.1 (hNd z).hasDerivAt
      have := ((hpole z hzF).mul (hsl.pow 2)).div_const γ
      rw [zero_mul, zero_div] at this
      refine this.congr' ?_
      filter_upwards [hne, self_mem_nhdsWithin] with y hy hyz
      rw [hR y hy, slope_def_field, (hN z hz).2 hzF, sub_zero]
      have : y - z ≠ 0 := sub_ne_zero.2 hyz
      field_simp
    · refine ContinuousWithinAt.congr_of_eventuallyEq
        (f := fun y => f y * N y ^ 2 / γ) ?_ ?_ (hR z hzF)
      · refine ContinuousWithinAt.div_const (ContinuousWithinAt.mul ?_
          ((hNd.continuous.pow 2).continuousWithinAt)) γ
        refine (hc z ⟨hz, hzF⟩).mono_of_mem_nhdsWithin ?_
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hnhd z hzF))
      · exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hnhd z hzF)) hR
  have hRd : DifferentiableOn ℂ R quadrant := by
    refine differentiableOn_of_off_axes hquad (hRc.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
      F.countable_toSet fun z hz _ _ hzF => ?_
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => f y * N y ^ 2 / γ) ?_
      (eventually_of_mem (hnhd z hzF) hR)
    exact ((hd.differentiableAt ((hquad.sdiff F.finite_toSet.isClosed).mem_nhds ⟨hz, hzF⟩)).mul
      ((hNd z).pow 2)).div_const γ
  have hRinf : Tendsto (fun z => R z / z ^ (4 * F.card)) (cocompact ℂ ⊓ 𝓟 closedQuadrant)
      (𝓝 0) := by
    set S := ∑ j, |x j| * ‖freeWeight γ (2 * F.card) j‖
    have hb : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 closedQuadrant,
        ‖R z / z ^ (4 * F.card)‖ ≤ ‖f z‖ * ((1 + S) ^ 2 / ‖γ‖) := by
      refine Eventually.filter_mono inf_le_left ?_
      filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 1,
        F.finite_toSet.isCompact.compl_mem_cocompact] with z hz hzF
      have h := (abs_le.1 (abs_norm_freePoly_sub_le γ x le_rfl hz)).2
      rw [div_one] at h
      have hzp : 0 < ‖z‖ ^ (2 * F.card) := pow_pos (by linarith) _
      have hN2 : ‖N z‖ ^ 2 ≤ ((1 + S) * ‖z‖ ^ (2 * F.card)) ^ 2 := by
        gcongr
        linarith
      rw [hR z hzF, norm_div, norm_div, norm_mul, norm_pow, norm_pow,
        show 4 * F.card = 2 * F.card * 2 by ring, pow_mul, div_le_iff₀ (by positivity),
        div_le_iff₀ (norm_pos_iff.2 hγ)]
      calc ‖f z‖ * ‖N z‖ ^ 2 ≤ ‖f z‖ * ((1 + S) * ‖z‖ ^ (2 * F.card)) ^ 2 := by gcongr
        _ = _ := by
          have := norm_ne_zero_iff.2 hγ
          field_simp
    refine squeeze_zero_norm' hb ?_
    simpa using hinf.norm.mul_const ((1 + S) ^ 2 / ‖γ‖)
  have hmain := eqOn_zero_of_axes hF hRc hRd
    (fun z hz h => by
      have hzF := hFne z (Or.inl h)
      rw [hR z hzF]
      exact ((tangent_iff ⟨F.card, by ring⟩ τ x (Or.inl h) (fun h' => hzF ((hN z hz).1 h'))
        (f z)).1 h).1 (hre z hz h))
    (fun z hz h => by
      have hzF := hFne z (Or.inr h)
      rw [hR z hzF]
      exact ((tangent_iff ⟨F.card, by ring⟩ τ x (Or.inr h) (fun h' => hzF ((hN z hz).1 h'))
        (f z)).2 h).1 (him z hz h))
    (by rw [hR 0 (hFne 0 (Or.inl zero_im)), h0]; simp)
    (fun a ha => if_pos ha) hRinf
  intro z hz
  have := hmain hz.1
  rw [hR z hz.2, Pi.zero_apply] at this
  have hN0 : N z ≠ 0 := fun h => hz.2 ((hN z hz.1).1 h)
  simpa [hγ, hN0] using this

end FloerAnalysis.Link

end
