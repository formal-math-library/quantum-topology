import Canon.Lemmas.Elliptic.Discriminant
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The fibres of the Weierstrass function

For `w` off the lattice with `℘' w ≠ 0` the periodic function
`(℘ (z + w) - ℘ (z - w)) (℘ z - ℘ w)² + ℘' z ℘' w` has no pole, so it vanishes. At a point `v`
with `℘ v = ℘ w` this says `℘' v ℘' w = 0` unless `v ≡ ±w`, and a perturbation removes the
condition on `℘' w`. So `℘` takes each value exactly at one class `±w` modulo the lattice, and
`℘'` vanishes only at the half-periods.
-/

noncomputable section

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair)

/-- Near a point off the lattice `℘` is not constant. -/
lemma not_eventually_weierstrassP_eq {x : ℂ} (hx : x ∉ L.lattice) (a : ℂ) :
    ¬ ∀ᶠ z in 𝓝 x, ℘[L] z = a := fun h => by
  have h0 : Set.EqOn ℘[L] (fun _ => a) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      L.isConnected_compl_lattice.isPreconnected hx h
  obtain ⟨z, hz, hza⟩ := L.exists_weierstrassP_eq (a + 1)
  simp [h0 hz] at hza

/-- `℘'' = 6 ℘² - g₂ / 2` where `℘'` does not vanish. -/
lemma deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hP : HasDerivAt ℘[L] (L.derivWeierstrassP z) z := by
    simpa using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have hD := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have h1 := hD.pow 2
  have h2 := (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
  have heq : (L.derivWeierstrassP ^ 2) =ᶠ[𝓝 z] fun y => 4 * ℘[L] y ^ 3 - L.g₂ * ℘[L] y - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with y hy
    exact L.derivWeierstrassP_sq y hy
  have he := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at he
  refine mul_left_cancel₀ h ?_
  linear_combination he / 2

/-- `℘''' = 12 ℘ ℘'` where `℘'` does not vanish. -/
lemma deriv_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z ≠ 0) :
    deriv (deriv L.derivWeierstrassP) z = 12 * ℘[L] z * L.derivWeierstrassP z := by
  have hP : HasDerivAt ℘[L] (L.derivWeierstrassP z) z := by
    simpa using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have heq : deriv L.derivWeierstrassP =ᶠ[𝓝 z] fun y => 6 * ℘[L] y ^ 2 - L.g₂ / 2 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      (L.analyticOnNhd_derivWeierstrassP z hz).continuousAt.eventually_ne h] with y hy hy'
    exact L.deriv_derivWeierstrassP hy hy'
  rw [heq.deriv_eq]
  refine ((((hP.pow 2).const_mul 6).sub_const (L.g₂ / 2)).congr_deriv ?_).deriv
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The function whose vanishing gives the fibres of `℘`. -/
private def fibreDefect (w z : ℂ) : ℂ :=
  (℘[L] (z + w) - ℘[L] (z - w)) * (℘[L] z - ℘[L] w) ^ 2 + L.derivWeierstrassP z * L.derivWeierstrassP w

private lemma fibreDefect_neg (w z : ℂ) : L.fibreDefect w (-z) = -L.fibreDefect w z := by
  simp only [fibreDefect, show -z + w = -(z - w) by ring, show -z - w = -(z + w) by ring,
    weierstrassP_neg, derivWeierstrassP_neg]
  ring

private lemma fibreDefect_add_coe (w z : ℂ) (l : L.lattice) :
    L.fibreDefect w (z + l) = L.fibreDefect w z := by
  simp only [fibreDefect, show z + l + w = z + w + l by ring, show z + l - w = z - w + l by ring,
    weierstrassP_add_coe, derivWeierstrassP_add_coe]

/-- Near `0` the defect agrees off `0` with an analytic function. -/
private lemma exists_analytic_fibreDefect_zero {w : ℂ} (hw : w ∉ L.lattice)
    (hd : L.derivWeierstrassP w ≠ 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ L.fibreDefect w =ᶠ[𝓝[≠] 0] g := by
  have hPw := L.analyticOnNhd_weierstrassP w hw
  have h₁ : AnalyticAt ℂ (fun z => ℘[L] (z + w)) 0 :=
    (show AnalyticAt ℂ ℘[L] (0 + w) by simpa using hPw).comp (f := fun z => z + w) (by fun_prop)
  have h₂ : AnalyticAt ℂ (fun z => ℘[L] (w - z)) 0 :=
    (show AnalyticAt ℂ ℘[L] (w - 0) by simpa using hPw).comp (f := fun z => w - z) (by fun_prop)
  obtain ⟨R, hR, hA⟩ := (h₁.fun_sub h₂).exists_eq_sum_add_pow_mul 4
  set h := ℘[L - (0 : ℂ)] with hh
  have hha : AnalyticAt ℂ h 0 := L.analyticAt_weierstrassPExcept 0
  set k := dslope h 0
  have hka : AnalyticAt ℂ k 0 :=
    (hha.hasFPowerSeriesAt.has_fpower_series_dslope_fslope).analyticAt
  have hk : ∀ z, h z = z * k z := fun z => by
    have := sub_smul_dslope h 0 z
    simpa [hh, smul_eq_mul] using this.symm
  have hA' : ∀ z, ℘[L] (z + w) - ℘[L] (w - z) =
      z * (2 * L.derivWeierstrassP w) + z ^ 3 * (4 * ℘[L] w * L.derivWeierstrassP w) + z ^ 4 * R z := fun z => by
    have e : ∀ n : ℕ, iteratedDeriv n (fun z => ℘[L] (z + w) - ℘[L] (w - z)) 0 =
        (1 - (-1) ^ n) * iteratedDeriv n ℘[L] w := fun n => by
      rw [iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt, iteratedDeriv_comp_add_const,
        iteratedDeriv_comp_const_sub]
      simp only [zero_add, sub_zero, smul_eq_mul]
      ring
    rw [hA z, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, e, e, e, e]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_weierstrassP,
      L.deriv_deriv_derivWeierstrassP hw hd, Nat.factorial, smul_eq_mul]
    push_cast
    ring
  have hP : ∀ z, ℘[L] z = h z + 1 / z ^ 2 := fun z => by
    have := L.weierstrassPExcept_add 0 z
    simpa [hh] using this.symm
  have hD : ∀ z, L.derivWeierstrassP z = (L.derivWeierstrassPExcept 0) z - 2 / z ^ 3 := fun z => by
    have := L.derivWeierstrassPExcept_sub 0 z
    simpa using this.symm
  refine ⟨fun z => 4 * L.derivWeierstrassP w * k z + 4 * ℘[L] w * L.derivWeierstrassP w * z *
      (2 * (h z - ℘[L] w) + z ^ 2 * (h z - ℘[L] w) ^ 2) +
      2 * L.derivWeierstrassP w * z * (h z - ℘[L] w) ^ 2 + R z * (1 + z ^ 2 * (h z - ℘[L] w)) ^ 2 +
      (L.derivWeierstrassPExcept 0) z * L.derivWeierstrassP w, ?_, ?_⟩
  · have := L.analyticAt_derivWeierstrassPExcept 0
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [fibreDefect, show ℘[L] (z - w) = ℘[L] (w - z) by rw [← L.weierstrassP_neg, neg_sub],
      hA', hP z, hD z, hk z]
    field_simp
    ring

/-- Near `w` the defect agrees off `w` with an analytic function. -/
private lemma exists_analytic_fibreDefect_self {w : ℂ} (hw : w ∉ L.lattice)
    (hd : L.derivWeierstrassP w ≠ 0) :
    ∃ g, AnalyticAt ℂ g w ∧ L.fibreDefect w =ᶠ[𝓝[≠] w] g := by
  have h2w : w + w ∉ L.lattice := fun h => hd <| by
    have := L.derivWeierstrassP_add_coe (-w) ⟨_, h⟩
    simp only [neg_add_cancel_left, derivWeierstrassP_neg] at this
    exact CharZero.eq_neg_self_iff.1 this
  have hPw := L.analyticOnNhd_weierstrassP w hw
  set d := dslope ℘[L] w
  have hda : AnalyticAt ℂ d w :=
    (hPw.hasFPowerSeriesAt.has_fpower_series_dslope_fslope).analyticAt
  have h₁ : AnalyticAt ℂ (fun z => ℘[L] (z + w)) w :=
    (L.analyticOnNhd_weierstrassP _ h2w).comp (f := fun z => z + w) (by fun_prop)
  have h₂ : AnalyticAt ℂ (fun z => ℘[L - (0 : ℂ)] (z - w)) w :=
    (show AnalyticAt ℂ ℘[L - (0 : ℂ)] (w - w) by simpa using L.analyticAt_weierstrassPExcept 0).comp
      (f := fun z => z - w) (by fun_prop)
  refine ⟨fun z => (℘[L] (z + w) - ℘[L - (0 : ℂ)] (z - w)) * (℘[L] z - ℘[L] w) ^ 2 - d z ^ 2 +
    L.derivWeierstrassP z * L.derivWeierstrassP w, ?_, ?_⟩
  · have := L.analyticOnNhd_derivWeierstrassP w hw
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ w)
    have hs : ℘[L] z - ℘[L] w = (z - w) * d z := (sub_smul_dslope ℘[L] w z).symm
    have hP : ℘[L] (z - w) = ℘[L - (0 : ℂ)] (z - w) + 1 / (z - w) ^ 2 := by
      have := L.weierstrassPExcept_add 0 (z - w)
      simpa using this.symm
    have hzw : z - w ≠ 0 := sub_ne_zero.2 hz
    rw [fibreDefect, hP, hs]
    field_simp
    ring

/-- If `℘' w ≠ 0` then `(℘ (z + w) - ℘ (z - w)) (℘ z - ℘ w)² + ℘' z ℘' w` vanishes wherever it
is defined. -/
theorem weierstrassP_add_sub_sub_identity {w z : ℂ} (hw : w ∉ L.lattice) (hd : L.derivWeierstrassP w ≠ 0)
    (hz : z ∉ L.lattice) (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    (℘[L] (z + w) - ℘[L] (z - w)) * (℘[L] z - ℘[L] w) ^ 2 + L.derivWeierstrassP z * L.derivWeierstrassP w = 0 := by
  set E := L.fibreDefect w
  have hloc : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := by
    intro x
    have shift : ∀ y : ℂ, x - y ∈ L.lattice →
        (∃ g, AnalyticAt ℂ g y ∧ E =ᶠ[𝓝[≠] y] g) → ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := by
      rintro y hy ⟨g, hg, hge⟩
      have ht : Tendsto (fun t => t - (x - y)) (𝓝[≠] x) (𝓝[≠] y) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' x y
            (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
          simpa [sub_eq_iff_eq_add, Set.mem_compl_iff] using ht⟩
      refine ⟨fun t => g (t - (x - y)), AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop),
        ?_⟩
      filter_upwards [hge.comp_tendsto ht] with t ht'
      have := L.fibreDefect_add_coe w (t - (x - y)) ⟨_, hy⟩
      simp only [sub_add_cancel] at this
      rw [show E t = _ from this]
      exact ht'
    by_cases h0 : x ∈ L.lattice
    · exact shift 0 (by simpa using h0) (L.exists_analytic_fibreDefect_zero hw hd)
    by_cases h1 : x - w ∈ L.lattice
    · exact shift w h1 (L.exists_analytic_fibreDefect_self hw hd)
    by_cases h2 : x + w ∈ L.lattice
    · refine shift (-w) (by simpa using h2) ?_
      obtain ⟨g, hg, hge⟩ := L.exists_analytic_fibreDefect_self hw hd
      have ht : Tendsto Neg.neg (𝓝[≠] (-w)) (𝓝[≠] w) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (-w) w (neg_neg w)).mono_left
            nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ -w)
          simpa [neg_eq_iff_eq_neg] using ht⟩
      refine ⟨fun t => -g (-t), (AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop)).neg,
        ?_⟩
      filter_upwards [hge.comp_tendsto ht] with t ht'
      rw [← neg_neg (E t), ← L.fibreDefect_neg w t]
      exact congrArg Neg.neg ht'
    have hx₁ := L.analyticOnNhd_weierstrassP x h0
    have hx₂ := L.analyticOnNhd_derivWeierstrassP x h0
    have hx₃ : AnalyticAt ℂ (fun t => ℘[L] (t + w)) x :=
      (L.analyticOnNhd_weierstrassP _ h2).comp (f := fun t => t + w) (by fun_prop)
    have hx₄ : AnalyticAt ℂ (fun t => ℘[L] (t - w)) x :=
      (L.analyticOnNhd_weierstrassP _ h1).comp (f := fun t => t - w) (by fun_prop)
    exact ⟨E, ((hx₃.fun_sub hx₄).fun_mul ((hx₁.fun_sub analyticAt_const).fun_pow 2)).fun_add
      (hx₂.fun_mul analyticAt_const), .rfl⟩
  let G := fun x => limUnder (𝓝[≠] x) E
  have hG : ∀ x g, AnalyticAt ℂ g x → E =ᶠ[𝓝[≠] x] g → G x = g x := fun x g hg he =>
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm).limUnder_eq
  have hGa : Differentiable ℂ G := by
    intro x
    obtain ⟨g, hg, he⟩ := hloc x
    refine hg.differentiableAt.congr_of_eventuallyEq ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff] at he
    filter_upwards [he.eventually_nhds, hg.eventually_analyticAt] with y hy hgy
    rcases eq_or_ne y x with rfl | hne
    · exact hG y g hg (eventually_nhdsWithin_iff.2 hy)
    · refine hG y g hgy ?_
      filter_upwards [nhdsWithin_le_nhds hy, nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hne)]
        with t ht ht' using ht ht'
  have hper : ∀ x l, l ∈ L.lattice → G (x + l) = G x := by
    intro x l hl
    obtain ⟨g, hg, he⟩ := hloc x
    rw [hG x g hg he]
    have ht : Tendsto (fun t => t - l) (𝓝[≠] (x + l)) (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' (x + l) x
          (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x + l)
        simpa [sub_eq_iff_eq_add] using ht⟩
    rw [hG (x + l) (fun t => g (t - l)) (AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop))
      ?_]
    · simp
    · filter_upwards [he.comp_tendsto ht] with t ht'
      have := L.fibreDefect_add_coe w (t - l) ⟨l, hl⟩
      simp only [sub_add_cancel] at this
      rw [show E t = _ from this]
      exact ht'
  have hconst := hGa.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice G hGa.continuous hper).isBounded
  have hval : ∀ x, x ∉ L.lattice → x + w ∉ L.lattice → x - w ∉ L.lattice → G x = E x := by
    intro x h0 h2 h1
    have hx₁ := L.analyticOnNhd_weierstrassP x h0
    have hx₂ := L.analyticOnNhd_derivWeierstrassP x h0
    have hx₃ : AnalyticAt ℂ (fun t => ℘[L] (t + w)) x :=
      (L.analyticOnNhd_weierstrassP _ h2).comp (f := fun t => t + w) (by fun_prop)
    have hx₄ : AnalyticAt ℂ (fun t => ℘[L] (t - w)) x :=
      (L.analyticOnNhd_weierstrassP _ h1).comp (f := fun t => t - w) (by fun_prop)
    exact hG x E (((hx₃.fun_sub hx₄).fun_mul ((hx₁.fun_sub analyticAt_const).fun_pow 2)).fun_add
      (hx₂.fun_mul analyticAt_const)) .rfl
  have e₁ := (hval z hz hadd hsub).symm.trans (hconst z (-z))
  rw [hval (-z) (by simpa using hz) (fun h => hsub (by convert neg_mem h using 1; ring))
    (fun h => hadd (by convert neg_mem h using 1; ring))] at e₁
  simp only [E, L.fibreDefect_neg] at e₁
  exact CharZero.eq_neg_self_iff.1 e₁

/-- `℘` takes equal values at two points off the lattice exactly when their classes modulo the
lattice are equal or opposite. -/
theorem weierstrassP_eq_iff {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    ℘[L] u = ℘[L] v ↔ v - u ∈ L.lattice ∨ v + u ∈ L.lattice := by
  constructor
  · intro he
    by_contra! hne
    have key : ∀ u v, u ∉ L.lattice → v ∉ L.lattice → v - u ∉ L.lattice → v + u ∉ L.lattice →
        ℘[L] u = ℘[L] v → L.derivWeierstrassP u = 0 := by
      intro u v hu hv h₁ h₂ he
      by_contra hd
      have h0 := L.weierstrassP_add_sub_sub_identity hu hd hv h₂ h₁
      rw [he, sub_self] at h0
      have hv0 : L.derivWeierstrassP v = 0 := by simpa [hd] using h0
      have := L.derivWeierstrassP_sq u hu
      rw [he, ← L.derivWeierstrassP_sq v hv, hv0] at this
      exact hd (by simpa using this)
    have hopen : ∀ᶠ p : ℂ × ℂ in 𝓝 (u, v), (p.1 ∉ L.lattice ∧ p.2 ∉ L.lattice) ∧
        p.2 - p.1 ∉ L.lattice ∧ p.2 + p.1 ∉ L.lattice := by
      have hc := L.isClosed_lattice.isOpen_compl
      have ev : ∀ f : ℂ × ℂ → ℂ, Continuous f → f (u, v) ∉ L.lattice →
          ∀ᶠ p in 𝓝 (u, v), f p ∉ L.lattice := fun f hf h =>
        hf.continuousAt.preimage_mem_nhds (hc.mem_nhds h)
      exact ((ev _ continuous_fst hu).and (ev _ continuous_snd hv)).and
        ((ev _ (continuous_snd.sub continuous_fst) hne.1).and
          (ev _ (continuous_snd.add continuous_fst) hne.2))
    rw [nhds_prod_eq, eventually_prod_iff] at hopen
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hopen
    have hU : ℘[L] '' {x | P x} ∈ 𝓝 (℘[L] u) :=
      ((L.analyticOnNhd_weierstrassP u hu).eventually_constant_or_nhds_le_map_nhds.resolve_left
        (L.not_eventually_weierstrassP_eq hu _)) (image_mem_map hP)
    have hV : ℘[L] '' {x | Q x} ∈ 𝓝 (℘[L] v) :=
      ((L.analyticOnNhd_weierstrassP v hv).eventually_constant_or_nhds_le_map_nhds.resolve_left
        (L.not_eventually_weierstrassP_eq hv _)) (image_mem_map hQ)
    rw [← he] at hV
    let p : Polynomial ℂ :=
      Polynomial.C 4 * Polynomial.X ^ 3 - Polynomial.C L.g₂ * Polynomial.X - Polynomial.C L.g₃
    have hp : p ≠ 0 := fun h => by
      have := congrArg (fun q => Polynomial.coeff q 3) h
      simp [p] at this
    have hfin : {x : ℂ | 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0}.Finite := by
      refine (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx => ?_
      simpa [p] using hx
    obtain ⟨a, ⟨⟨u', hu', rfl⟩, ⟨v', hv', hvu⟩⟩, ha⟩ :=
      ((infinite_of_mem_nhds _ (inter_mem hU hV)).sdiff hfin).nonempty
    obtain ⟨⟨hu0, hv0⟩, h₁, h₂⟩ := hPQ hu' hv'
    refine ha ?_
    have hd := key u' v' hu0 hv0 h₁ h₂ hvu.symm
    show 4 * ℘[L] u' ^ 3 - L.g₂ * ℘[L] u' - L.g₃ = 0
    rw [← L.derivWeierstrassP_sq u' hu0, hd, zero_pow two_ne_zero]
  · rintro (h | h)
    · rw [← L.weierstrassP_add_coe u ⟨_, h⟩, add_sub_cancel]
    · rw [← L.weierstrassP_neg u, ← L.weierstrassP_add_coe (-u) ⟨_, h⟩]
      simp

/-- Off the lattice `℘'` vanishes exactly at the half-periods. -/
theorem derivWeierstrassP_eq_zero_iff {u : ℂ} (hu : u ∉ L.lattice) :
    L.derivWeierstrassP u = 0 ↔ u + u ∈ L.lattice := by
  constructor
  · intro hd
    have hroot : ∀ x ∉ L.lattice, x + x ∈ L.lattice →
        4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃ = 0 := fun x hx h => by
      have := L.derivWeierstrassP_add_coe (-x) ⟨_, h⟩
      simp only [neg_add_cancel_left, derivWeierstrassP_neg] at this
      rw [← L.derivWeierstrassP_sq x hx, CharZero.eq_neg_self_iff.1 this, zero_pow two_ne_zero]
    have hq : ∀ α β : ℚ, (α.den ≠ 1 ∨ β.den ≠ 1) →
        (α : ℂ) * L.ω₁ + β * L.ω₂ ∉ L.lattice := fun α β h => by
      rw [mul_ω₁_add_mul_ω₂_mem_lattice]; tauto
    have e₃ : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
      have := hq (1 / 2) (1 / 2) (.inl (by norm_num))
      push_cast at this
      convert this using 2
      ring
    have e₄ : L.ω₂ / 2 - L.ω₁ / 2 ∉ L.lattice := by
      have := hq (-1 / 2) (1 / 2) (.inr (by norm_num))
      push_cast at this
      convert this using 2
      ring
    have e₁ := L.ω₁_div_two_notMem_lattice
    have e₂ := L.ω₂_div_two_notMem_lattice
    have d₁ : ∀ x y, x ∉ L.lattice → y ∉ L.lattice → y - x ∉ L.lattice → y + x ∉ L.lattice →
        ℘[L] x ≠ ℘[L] y := fun x y hx hy h h' e =>
      ((L.weierstrassP_eq_iff hx hy).1 e).elim h h'
    have h12 : ℘[L] (L.ω₁ / 2) ≠ ℘[L] (L.ω₂ / 2) := by
      refine d₁ _ _ e₁ e₂ e₄ ?_
      rwa [← add_div, add_comm]
    have h13 : ℘[L] (L.ω₁ / 2) ≠ ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
      refine d₁ _ _ e₁ e₃ (by rwa [← sub_div, add_sub_cancel_left]) fun h => e₂ ?_
      convert sub_mem h L.ω₁_mem_lattice using 1; ring
    have h23 : ℘[L] (L.ω₂ / 2) ≠ ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
      refine d₁ _ _ e₂ e₃ (by rwa [← sub_div, add_sub_cancel_right]) fun h => e₁ ?_
      convert sub_mem h L.ω₂_mem_lattice using 1; ring
    have r₁ := hroot _ e₁ (by rw [add_halves]; exact L.ω₁_mem_lattice)
    have r₂ := hroot _ e₂ (by rw [add_halves]; exact L.ω₂_mem_lattice)
    have r₃ := hroot _ e₃ (by rw [add_halves]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
    have r₀ := (L.derivWeierstrassP_sq u hu).symm.trans (by rw [hd, zero_pow two_ne_zero])
    set a := ℘[L] (L.ω₁ / 2)
    set b := ℘[L] (L.ω₂ / 2)
    set c := ℘[L] ((L.ω₁ + L.ω₂) / 2)
    set x := ℘[L] u
    have k₁₂ : 4 * (a ^ 2 + a * b + b ^ 2) = L.g₂ :=
      mul_left_cancel₀ (sub_ne_zero.2 h12) (by linear_combination r₁ - r₂)
    have k₁₃ : 4 * (a ^ 2 + a * c + c ^ 2) = L.g₂ :=
      mul_left_cancel₀ (sub_ne_zero.2 h13) (by linear_combination r₁ - r₃)
    have hs : a + b + c = 0 :=
      mul_left_cancel₀ (sub_ne_zero.2 h23) (by linear_combination (k₁₂ - k₁₃) / 4)
    have hc : c = -a - b := by linear_combination hs
    have hprod : (x - a) * (x - b) * (x - c) = 0 := by
      rw [hc]
      linear_combination r₀ / 4 - r₁ / 4 - (x - a) * k₁₂ / 4
    have dbl : ∀ h, h ∉ L.lattice → h + h ∈ L.lattice → x = ℘[L] h → u + u ∈ L.lattice := by
      intro h hh h2 e
      rcases (L.weierstrassP_eq_iff hu hh).1 e with h' | h'
      · convert sub_mem h2 (add_mem h' h') using 1; ring
      · convert sub_mem (add_mem h' h') h2 using 1; ring
    rcases mul_eq_zero.1 hprod with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact dbl _ e₁ (by rw [add_halves]; exact L.ω₁_mem_lattice) (sub_eq_zero.1 h)
      · exact dbl _ e₂ (by rw [add_halves]; exact L.ω₂_mem_lattice) (sub_eq_zero.1 h)
    · exact dbl _ e₃ (by rw [add_halves]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
        (sub_eq_zero.1 h)
  · intro h
    have := L.derivWeierstrassP_add_coe (-u) ⟨_, h⟩
    simp only [neg_add_cancel_left, derivWeierstrassP_neg] at this
    exact CharZero.eq_neg_self_iff.1 this

end PeriodPair
