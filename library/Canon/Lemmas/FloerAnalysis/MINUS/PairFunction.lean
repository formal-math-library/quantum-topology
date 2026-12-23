/-
The degree one coordinate on the pairs of points of a torus with a given sum.
-/
import Canon.Lemmas.Elliptic.Fibres
import Canon.Lemmas.SymmetricProduct.RootSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The pencil of pairs of points with a given centre on a torus

Let `L` be a period pair and `a` a point that is no half period.  The pairs of points `a + w`,
`a - w` of the torus `ℂ / L` with centre `a` form a projective line, on which
`w ↦ - ℘' a / (℘ w - ℘ a)` is a coordinate: it is periodic and even, takes every value, takes it
at one pair only, and has simple poles at `w = ± a`, that is, at the pair containing the origin.
These lines are the spheres that appear in the stabilisation of Heegaard Floer homology.

## Main definitions

* `FloerAnalysis.PairFunction.value L a w`: that coordinate, `0` at the pair `w ∈ L`.

## Main results

* `FloerAnalysis.PairFunction.analyticAt`: it is analytic in `(a, w)` off its poles.
* `FloerAnalysis.PairFunction.eq_iff`, `FloerAnalysis.PairFunction.exists_eq`: it takes every
  value, at one pair only.
* `FloerAnalysis.PairFunction.hasDerivAt`: its derivative at a pair of distinct points.
* `FloerAnalysis.PairFunction.exists_reciprocal`: the reciprocal near the pole has derivative one.
* `FloerAnalysis.PairFunction.exists_descent`: near a double pair it is an analytic function of
  `(a, t²)` with non-zero derivative in the second variable.
-/

open Filter Topology PeriodPair

noncomputable section

namespace FloerAnalysis.PairFunction

variable (L : PeriodPair)

open Classical in
/-- The coordinate on the pairs `a + w`, `a - w` of centre `a`: it is `- ℘' a / (℘ w - ℘ a)`,
read as `0` where `℘` has its poles. -/
def value (a w : ℂ) : ℂ :=
  if w ∈ L.lattice then 0 else -L.derivWeierstrassP a / (℘[L] w - ℘[L] a)

/-- The value at a pair off the pole of `℘`. -/
theorem value_of_notMem {w : ℂ} (hw : w ∉ L.lattice) (a : ℂ) :
    value L a w = -L.derivWeierstrassP a / (℘[L] w - ℘[L] a) := if_neg hw

/-- The value at the pair `w ∈ L`. -/
theorem value_of_mem {w : ℂ} (hw : w ∈ L.lattice) (a : ℂ) : value L a w = 0 := if_pos hw

/-- The coordinate is periodic. -/
theorem value_add_coe (a w : ℂ) (l : L.lattice) : value L a (w + l) = value L a w := by
  by_cases hw : w ∈ L.lattice
  · rw [value_of_mem L hw, value_of_mem L (add_mem hw l.2)]
  · have hw' : w + l ∉ L.lattice := fun h => hw (by simpa using sub_mem h l.2)
    rw [value_of_notMem L hw, value_of_notMem L hw', weierstrassP_add_coe]

/-- The coordinate depends on the unordered pair only. -/
theorem value_neg (a w : ℂ) : value L a (-w) = value L a w := by
  by_cases hw : w ∈ L.lattice
  · rw [value_of_mem L hw, value_of_mem L (neg_mem hw)]
  · have hw' : -w ∉ L.lattice := fun h => hw (neg_mem_iff.1 h)
    rw [value_of_notMem L hw, value_of_notMem L hw', weierstrassP_neg]

variable {L}

/-- A point that is no half period is no period. -/
theorem notMem_of_add_self {a : ℂ} (ha : a + a ∉ L.lattice) : a ∉ L.lattice :=
  fun h => ha (add_mem h h)

/-- The derivative of `℘` at a point that is no half period is not zero. -/
theorem derivWeierstrassP_ne_zero {a : ℂ} (ha : a + a ∉ L.lattice) :
    L.derivWeierstrassP a ≠ 0 :=
  fun h => ha ((L.derivWeierstrassP_eq_zero_iff (notMem_of_add_self ha)).1 h)

/-- Off the poles the denominator does not vanish. -/
theorem weierstrassP_sub_ne_zero {a w : ℂ} (ha : a + a ∉ L.lattice) (hw : w ∉ L.lattice)
    (h₁ : w - a ∉ L.lattice) (h₂ : w + a ∉ L.lattice) : ℘[L] w - ℘[L] a ≠ 0 := by
  intro h
  rcases (L.weierstrassP_eq_iff (notMem_of_add_self ha) hw).1 (sub_eq_zero.1 h).symm with h' | h'
  · exact h₁ h'
  · exact h₂ h'

/-- Off the poles the coordinate is analytic in the centre and the difference. -/
theorem analyticAt {a w : ℂ} (ha : a + a ∉ L.lattice) (h₁ : w - a ∉ L.lattice)
    (h₂ : w + a ∉ L.lattice) : AnalyticAt ℂ (fun p : ℂ × ℂ => value L p.1 p.2) (a, w) := by
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => L.derivWeierstrassP p.1) (a, w) :=
    AnalyticAt.comp (g := L.derivWeierstrassP) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_derivWeierstrassP a (notMem_of_add_self ha)) analyticAt_fst
  have hP : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.1) (a, w) :=
    AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_weierstrassP a (notMem_of_add_self ha)) analyticAt_fst
  by_cases hw : w ∈ L.lattice
  · have hq : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 - w) (a, w) := analyticAt_snd.sub analyticAt_const
    have hE : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L - (0 : ℂ)] (p.2 - w)) (a, w) :=
      AnalyticAt.comp (g := ℘[L - (0 : ℂ)]) (f := fun p : ℂ × ℂ => p.2 - w)
        (by simpa using L.analyticAt_weierstrassPExcept 0) hq
    have hden : AnalyticAt ℂ
        (fun p : ℂ × ℂ => 1 + (p.2 - w) ^ 2 * (℘[L - (0 : ℂ)] (p.2 - w) - ℘[L] p.1)) (a, w) :=
      analyticAt_const.add ((hq.pow 2).mul (hE.sub hP))
    refine ((hd.neg.mul (hq.pow 2)).div hden (by simp)).congr ?_
    have hev : ∀ᶠ p in 𝓝 (a, w), p.2 ∈ ((L.lattice : Set ℂ) \ {w})ᶜ :=
      continuousAt_snd.preimage_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds w)
    filter_upwards [hev] with p hp
    by_cases hpw : p.2 = w
    · simp [hpw, value_of_mem L hw]
    · have hpl : p.2 ∉ L.lattice := fun h => hp ⟨h, hpw⟩
      have hne : p.2 - w ≠ 0 := sub_ne_zero.2 hpw
      have hexp : ℘[L] p.2 = ℘[L - (0 : ℂ)] (p.2 - w) + 1 / (p.2 - w) ^ 2 := by
        have h0 := L.weierstrassPExcept_add 0 (p.2 - w)
        have h1 := L.weierstrassP_sub_coe p.2 ⟨w, hw⟩
        simp at h0 h1
        rw [← h1, ← h0]
        simp
      rw [value_of_notMem L hpl, hexp]
      have hrew : ℘[L - (0 : ℂ)] (p.2 - w) + 1 / (p.2 - w) ^ 2 - ℘[L] p.1 =
          (1 + (p.2 - w) ^ 2 * (℘[L - (0 : ℂ)] (p.2 - w) - ℘[L] p.1)) / (p.2 - w) ^ 2 := by
        field_simp
        ring
      rw [hrew, div_div_eq_mul_div]
      simp
  · have hQ : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.2) (a, w) :=
      AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.2)
        (L.analyticOnNhd_weierstrassP w hw) analyticAt_snd
    refine (hd.neg.div (hQ.sub hP) (weierstrassP_sub_ne_zero ha hw h₁ h₂)).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds (show (a, w).2 ∈ (L.lattice : Set ℂ)ᶜ from hw))]
      with p hp
    exact (value_of_notMem L hp p.1).symm

/-- Two differences off the poles have the same value exactly when they give the same pair. -/
theorem eq_iff {a w w' : ℂ} (ha : a + a ∉ L.lattice) (h₁ : w - a ∉ L.lattice)
    (h₂ : w + a ∉ L.lattice) (h₁' : w' - a ∉ L.lattice) (h₂' : w' + a ∉ L.lattice) :
    value L a w = value L a w' ↔ w' - w ∈ L.lattice ∨ w' + w ∈ L.lattice := by
  have hd := neg_ne_zero.2 (derivWeierstrassP_ne_zero ha)
  constructor
  · intro he
    by_cases hw : w ∈ L.lattice <;> by_cases hw' : w' ∈ L.lattice
    · exact Or.inl (sub_mem hw' hw)
    · rw [value_of_mem L hw, value_of_notMem L hw'] at he
      exact absurd he.symm (div_ne_zero hd (weierstrassP_sub_ne_zero ha hw' h₁' h₂'))
    · rw [value_of_mem L hw', value_of_notMem L hw] at he
      exact absurd he (div_ne_zero hd (weierstrassP_sub_ne_zero ha hw h₁ h₂))
    · rw [value_of_notMem L hw, value_of_notMem L hw',
        div_eq_div_iff (weierstrassP_sub_ne_zero ha hw h₁ h₂)
          (weierstrassP_sub_ne_zero ha hw' h₁' h₂')] at he
      exact (L.weierstrassP_eq_iff hw hw').1 (by simpa using (mul_left_cancel₀ hd he).symm)
  · rintro (h | h)
    · rw [← value_add_coe L a w ⟨_, h⟩, add_sub_cancel]
    · rw [← value_neg L a w, ← value_add_coe L a (-w) ⟨_, h⟩]
      simp

/-- Every value is taken off the poles. -/
theorem exists_eq {a : ℂ} (ha : a + a ∉ L.lattice) (h : ℂ) :
    ∃ w, w - a ∉ L.lattice ∧ w + a ∉ L.lattice ∧ value L a w = h := by
  have hd := derivWeierstrassP_ne_zero ha
  by_cases hh : h = 0
  · exact ⟨0, by simpa using notMem_of_add_self ha, by simpa using notMem_of_add_self ha,
      by rw [value_of_mem L (zero_mem _), hh]⟩
  · obtain ⟨w, hw, he⟩ := L.exists_weierstrassP_eq (℘[L] a - L.derivWeierstrassP a / h)
    have hne : ℘[L] w ≠ ℘[L] a := by
      rw [he, Ne, sub_eq_self]
      exact div_ne_zero hd hh
    refine ⟨w, fun hm => hne ?_, fun hm => hne ?_, ?_⟩
    · exact ((L.weierstrassP_eq_iff (notMem_of_add_self ha) hw).2 (Or.inl hm)).symm
    · exact ((L.weierstrassP_eq_iff (notMem_of_add_self ha) hw).2 (Or.inr hm)).symm
    · rw [value_of_notMem L hw, he, sub_sub_cancel_left, neg_div_neg_eq, div_div_cancel₀ hd]

/-- The derivative in the difference, where `℘` is finite. -/
theorem hasDerivAt {a w : ℂ} (ha : a + a ∉ L.lattice) (hw : w ∉ L.lattice)
    (h₁ : w - a ∉ L.lattice) (h₂ : w + a ∉ L.lattice) :
    HasDerivAt (fun v => value L a v)
      (L.derivWeierstrassP a * L.derivWeierstrassP w / (℘[L] w - ℘[L] a) ^ 2) w := by
  have hP : HasDerivAt ℘[L] (L.derivWeierstrassP w) w := by
    simpa using (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
  refine (((hasDerivAt_const w (-L.derivWeierstrassP a)).div (hP.sub_const (℘[L] a))
    (weierstrassP_sub_ne_zero ha hw h₁ h₂)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with v hv
  exact value_of_notMem L hv a

/-- At a pair of two points that differ by no period the derivative in the difference is not
zero. -/
theorem deriv_ne_zero {a w : ℂ} (ha : a + a ∉ L.lattice) (hw : w + w ∉ L.lattice)
    (h₁ : w - a ∉ L.lattice) (h₂ : w + a ∉ L.lattice) : deriv (fun v => value L a v) w ≠ 0 := by
  rw [(hasDerivAt ha (notMem_of_add_self hw) h₁ h₂).deriv]
  exact div_ne_zero (mul_ne_zero (derivWeierstrassP_ne_zero ha) (derivWeierstrassP_ne_zero hw))
    (pow_ne_zero _ (weierstrassP_sub_ne_zero ha (notMem_of_add_self hw) h₁ h₂))

/-- Near the pole `w = - a` the reciprocal is analytic, vanishes on `w = - a` and has derivative
one there. -/
theorem exists_reciprocal {a : ℂ} (ha : a + a ∉ L.lattice) :
    ∃ K : ℂ × ℂ → ℂ, AnalyticAt ℂ K (a, -a) ∧
      (∀ᶠ p in 𝓝 (a, -a), K p = (value L p.1 p.2)⁻¹) ∧
      (∀ᶠ b in 𝓝 a, K (b, -b) = 0) ∧ HasDerivAt (fun w => K (a, w)) 1 (-a) := by
  have han := notMem_of_add_self ha
  have hna : -a ∉ L.lattice := fun h => han (neg_mem_iff.1 h)
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => L.derivWeierstrassP p.1) (a, -a) :=
    AnalyticAt.comp (g := L.derivWeierstrassP) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_derivWeierstrassP a han) analyticAt_fst
  have hP : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.1) (a, -a) :=
    AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_weierstrassP a han) analyticAt_fst
  have hQ : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.2) (a, -a) :=
    AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.2)
      (L.analyticOnNhd_weierstrassP (-a) hna) analyticAt_snd
  have hd0 := derivWeierstrassP_ne_zero ha
  refine ⟨fun p => (℘[L] p.2 - ℘[L] p.1) / (-L.derivWeierstrassP p.1),
    (hQ.sub hP).div hd.neg (neg_ne_zero.2 hd0), ?_, ?_, ?_⟩
  · filter_upwards [continuousAt_snd.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds
        (show (a, -a).2 ∈ (L.lattice : Set ℂ)ᶜ from hna))] with p hp
    rw [value_of_notMem L hp, inv_div]
  · exact Eventually.of_forall fun b => by simp
  · have hQ' : HasDerivAt ℘[L] (L.derivWeierstrassP (-a)) (-a) := by
      simpa using (L.analyticOnNhd_weierstrassP (-a) hna).differentiableAt.hasDerivAt
    refine ((hQ'.sub_const (℘[L] a)).div_const (-L.derivWeierstrassP a)).congr_deriv ?_
    rw [derivWeierstrassP_neg, div_self (neg_ne_zero.2 hd0)]

open Polynomial SymmetricProductSpace in
/-- An even analytic function is an analytic function of the square. -/
theorem exists_comp_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (heven : ∀ᶠ t in 𝓝 0, f (-t) = f t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = f 0 ∧ (∀ᶠ t in 𝓝 0, g (t ^ 2) = f t) ∧
      2 * deriv g 0 = deriv (deriv f) 0 := by
  obtain ⟨Ω, hΩs, hΩ, hΩ0⟩ := eventually_nhds_iff.1 hf.eventually_analyticAt
  have hg : DifferentiableOn ℂ f Ω := fun z hz =>
    (hΩs z hz).differentiableAt.differentiableWithinAt
  have hroots : ∀ t : ℂ, (monicPolynomial ![-(t ^ 2), 0]).roots = {t, -t} := fun t => by
    have : monicPolynomial ![-(t ^ 2), 0] = (X - C t) * (X - C (-t)) := by
      simp only [monicPolynomial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, map_neg, map_pow, map_zero]
      ring
    rw [this, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have he0 : ∀ z ∈ (monicPolynomial (![-((0 : ℂ) ^ 2), 0])).roots, z ∈ Ω := fun z hz => by
    rw [hroots] at hz
    simpa using (show z = 0 by simpa using hz).symm ▸ hΩ0
  have hA := analyticAt_sum_roots hΩ hg he0
  have hlin : AnalyticAt ℂ (fun u : ℂ => (![-u, 0] : Fin 2 → ℂ)) 0 := by
    refine AnalyticAt.pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  let g : ℂ → ℂ := fun u =>
    (((monicPolynomial ![-u, 0]).roots.map f).sum) / 2
  have hga : AnalyticAt ℂ g 0 :=
    (AnalyticAt.comp (g := fun e : Fin 2 → ℂ => ((monicPolynomial e).roots.map f).sum)
      (f := fun u : ℂ => (![-u, 0] : Fin 2 → ℂ)) (by simpa using hA) hlin).div_const
  have hval : ∀ᶠ t in 𝓝 0, g (t ^ 2) = f t := by
    filter_upwards [heven] with t ht
    simp [g, hroots, ht]
  refine ⟨g, hga, by simpa using hval.self_of_nhds, hval, ?_⟩
  have hd1 : deriv f =ᶠ[𝓝 0] fun t => deriv g (t ^ 2) * (2 * t) := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ g (t ^ 2) :=
      ((continuous_pow 2).tendsto' (0 : ℂ) 0 (by simp)).eventually hga.eventually_analyticAt
    filter_upwards [hval.eventually_nhds, hev] with t ht hgt
    rw [← (show (fun s => g (s ^ 2)) =ᶠ[𝓝 t] f from ht).deriv_eq]
    have h := HasDerivAt.comp t hgt.differentiableAt.hasDerivAt (hasDerivAt_pow 2 t)
    simpa [Function.comp_def] using h.deriv
  rw [hd1.deriv_eq]
  have hdg : HasDerivAt (fun t : ℂ => deriv g (t ^ 2)) (deriv (deriv g) 0 * 0) 0 := by
    have h1 : HasDerivAt (deriv g) (deriv (deriv g) 0) ((0 : ℂ) ^ 2) := by
      simpa using hga.deriv.differentiableAt.hasDerivAt
    simpa [Function.comp_def] using h1.comp (0 : ℂ) (hasDerivAt_pow 2 (0 : ℂ))
  have h2 := hdg.mul ((hasDerivAt_id (0 : ℂ)).const_mul 2)
  simpa [Pi.mul_def, mul_comm] using h2.deriv.symm

/-- At a half period off the lattice the second derivative of `℘` is not zero. -/
theorem deriv_derivWeierstrassP_ne_zero {h : ℂ} (hh : h ∉ L.lattice)
    (h2 : h + h ∈ L.lattice) : deriv L.derivWeierstrassP h ≠ 0 := by
  have hd0 : L.derivWeierstrassP h = 0 := (L.derivWeierstrassP_eq_zero_iff hh).2 h2
  have hana := L.analyticOnNhd_derivWeierstrassP h hh
  have hnz : ∀ᶠ z in 𝓝[≠] h, z ∉ L.lattice ∧ L.derivWeierstrassP z ≠ 0 := by
    have hmem : ∀ᶠ z in 𝓝 h, z ∈ (L.lattice : Set ℂ)ᶜ :=
      L.isClosed_lattice.isOpen_compl.mem_nhds hh
    have hsum : ∀ᶠ z in 𝓝 h, z + z ∈ ((L.lattice : Set ℂ) \ {h + h})ᶜ :=
      (continuous_id.add continuous_id).continuousAt.preimage_mem_nhds
        (L.compl_lattice_sdiff_singleton_mem_nhds (h + h))
    filter_upwards [nhdsWithin_le_nhds hmem, nhdsWithin_le_nhds hsum, self_mem_nhdsWithin]
      with z hz hzz (hne : z ≠ h)
    refine ⟨hz, fun h0 => hzz ⟨(L.derivWeierstrassP_eq_zero_iff hz).1 h0, fun he => hne ?_⟩⟩
    have he' : z + z = h + h := he
    linear_combination he' / 2
  have hval : deriv L.derivWeierstrassP h = 6 * ℘[L] h ^ 2 - L.g₂ / 2 := by
    refine tendsto_nhds_unique (l := 𝓝[≠] h) ((hana.deriv.continuousAt).mono_left
      nhdsWithin_le_nhds) ?_
    refine Tendsto.congr' ?_ ((((L.analyticOnNhd_weierstrassP h hh).continuousAt.pow 2).const_mul
      (6 : ℂ)).sub_const (L.g₂ / 2) |>.mono_left nhdsWithin_le_nhds)
    filter_upwards [hnz] with z hz
    exact (L.deriv_derivWeierstrassP hz.1 hz.2).symm
  rw [hval]
  intro he
  have h3 := L.derivWeierstrassP_sq h hh
  rw [hd0] at h3
  have hg3 : L.g₃ = -8 * ℘[L] h ^ 3 := by linear_combination h3 + 2 * ℘[L] h * he
  have hg2 : L.g₂ = 12 * ℘[L] h ^ 2 := by linear_combination -2 * he
  apply L.g₂_cube_sub_g₃_sq_ne_zero
  rw [hg2, hg3]
  ring

/-- Near a double pair the coordinate is an analytic function of the centre and the square of
half the difference, with non-zero derivative in the square. -/
theorem exists_descent {a w₀ : ℂ} (ha : a + a ∉ L.lattice) (hw : w₀ + w₀ ∈ L.lattice) :
    ∃ Φ : ℂ × ℂ → ℂ, AnalyticAt ℂ Φ (a, 0) ∧
      (∀ᶠ p in 𝓝 (a, (0 : ℂ)), value L p.1 (w₀ + p.2) = Φ (p.1, p.2 ^ 2)) ∧
      deriv (fun u => Φ (a, u)) 0 ≠ 0 := by
  have han := notMem_of_add_self ha
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => L.derivWeierstrassP p.1) (a, 0) :=
    AnalyticAt.comp (g := L.derivWeierstrassP) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_derivWeierstrassP a han) analyticAt_fst
  have hP : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.1) (a, 0) :=
    AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_weierstrassP a han) analyticAt_fst
  have hd0 := derivWeierstrassP_ne_zero ha
  have hsnd : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 (a, (0 : ℂ))) (𝓝 (0 : ℂ)) := continuousAt_snd
  by_cases hl : w₀ ∈ L.lattice
  · obtain ⟨g, hga, -, hgv, -⟩ := exists_comp_sq (f := ℘[L - (0 : ℂ)])
      (L.analyticAt_weierstrassPExcept 0) (Eventually.of_forall fun t => by
        simpa using L.weierstrassPExcept_neg 0 t)
    have hG : AnalyticAt ℂ (fun p : ℂ × ℂ => g p.2) (a, 0) :=
      AnalyticAt.comp (g := g) (f := fun p : ℂ × ℂ => p.2) hga analyticAt_snd
    have hden : AnalyticAt ℂ (fun p : ℂ × ℂ => 1 + p.2 * (g p.2 - ℘[L] p.1)) (a, 0) :=
      analyticAt_const.add (analyticAt_snd.mul (hG.sub hP))
    refine ⟨fun p => -L.derivWeierstrassP p.1 * p.2 / (1 + p.2 * (g p.2 - ℘[L] p.1)),
      (hd.neg.mul analyticAt_snd).div hden (by simp), ?_, ?_⟩
    · have h1 : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), p.2 ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
        hsnd.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [h1, hsnd.eventually hgv] with p hp hg
      have hv : value L p.1 (w₀ + p.2) = value L p.1 p.2 := by
        rw [add_comm]
        exact value_add_coe L p.1 p.2 ⟨w₀, hl⟩
      rw [hv]
      by_cases h0 : p.2 = 0
      · simp [h0, value_of_mem L (zero_mem L.lattice)]
      · have hpl : p.2 ∉ L.lattice := fun h => hp ⟨h, h0⟩
        have hexp : ℘[L] p.2 = ℘[L - (0 : ℂ)] p.2 + 1 / p.2 ^ 2 := by
          have := L.weierstrassPExcept_add 0 p.2
          simpa using this.symm
        rw [value_of_notMem L hpl, hexp, hg]
        have hrew : ℘[L - (0 : ℂ)] p.2 + 1 / p.2 ^ 2 - ℘[L] p.1 =
            (1 + p.2 ^ 2 * (℘[L - (0 : ℂ)] p.2 - ℘[L] p.1)) / p.2 ^ 2 := by
          field_simp
          ring
        rw [hrew, div_div_eq_mul_div]
    · have hnum : HasDerivAt (fun u : ℂ => -L.derivWeierstrassP a * u)
          (-L.derivWeierstrassP a) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-L.derivWeierstrassP a)
      have hden' : HasDerivAt (fun u : ℂ => 1 + u * (g u - ℘[L] a))
          (g 0 - ℘[L] a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul
          (hga.differentiableAt.hasDerivAt.sub_const (℘[L] a))).const_add 1
      rw [(hnum.fun_div hden' (by simp)).deriv]
      simpa using hd0
  · have hfa : AnalyticAt ℂ (fun t => ℘[L] (w₀ + t)) 0 :=
      AnalyticAt.comp (g := ℘[L]) (f := fun t => w₀ + t)
        (by simpa using L.analyticOnNhd_weierstrassP w₀ hl) (by fun_prop)
    obtain ⟨g, hga, hg0, hgv, hg2⟩ := exists_comp_sq hfa (Eventually.of_forall fun t => by
      have h := L.weierstrassP_add_coe (-(w₀ + t)) ⟨_, hw⟩
      rw [weierstrassP_neg] at h
      rw [← h]
      congr 1
      simp only
      ring)
    have hG : AnalyticAt ℂ (fun p : ℂ × ℂ => g p.2) (a, 0) :=
      AnalyticAt.comp (g := g) (f := fun p : ℂ × ℂ => p.2) hga analyticAt_snd
    have hne : g 0 - ℘[L] a ≠ 0 := by
      rw [hg0, add_zero]
      refine weierstrassP_sub_ne_zero ha hl (fun h => ha ?_) (fun h => ha ?_)
      · convert sub_mem hw (add_mem h h) using 1; ring
      · convert sub_mem (add_mem h h) hw using 1; ring
    refine ⟨fun p => -L.derivWeierstrassP p.1 / (g p.2 - ℘[L] p.1),
      hd.neg.div (hG.sub hP) hne, ?_, ?_⟩
    · have h1 : ∀ᶠ p in 𝓝 (a, (0 : ℂ)), w₀ + p.2 ∈ (L.lattice : Set ℂ)ᶜ :=
        (tendsto_const_nhds.add hsnd).eventually
          (by rw [add_zero]; exact L.isClosed_lattice.isOpen_compl.mem_nhds hl)
      filter_upwards [h1, hsnd.eventually hgv] with p hp hg
      rw [value_of_notMem L hp, hg]
    · have hgd : deriv g 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hg2
        refine deriv_derivWeierstrassP_ne_zero hl hw ?_
        have hd1 : deriv (fun t => ℘[L] (w₀ + t)) = fun t => L.derivWeierstrassP (w₀ + t) := by
          funext t
          rw [deriv_comp_const_add, deriv_weierstrassP]
        rw [hd1, deriv_comp_const_add, add_zero] at hg2
        exact hg2.symm
      have h := (hasDerivAt_const (0 : ℂ) (-L.derivWeierstrassP a)).fun_div
        (hga.differentiableAt.hasDerivAt.sub_const (℘[L] a)) hne
      rw [h.deriv]
      refine div_ne_zero ?_ (pow_ne_zero _ hne)
      simpa using mul_ne_zero (neg_ne_zero.2 hd0) hgd

end FloerAnalysis.PairFunction
