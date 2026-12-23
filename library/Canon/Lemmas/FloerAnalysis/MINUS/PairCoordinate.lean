/-
The coordinate on the pairs of points of a torus with a given sum, normalised at the origin.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PairFunction
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DSlope

/-!
# The coordinate on the pairs of points with a given sum

Let `L` be a period pair and `s` a point off the lattice.  The coordinate
`PairFunction.value L a` on the pairs of centre `a`, `s = a + a`, depends on the choice of the
half `a` by an additive constant.  Normalised so that at the pole `η = 0` it is `1 / η` plus a
remainder that vanishes at `η = 0` it depends on `s` modulo the lattice only: off the poles it is
the quotient `- (℘' η + ℘' s) / (2 (℘ η - ℘ s))`.

## Main definitions

* `FloerAnalysis.PairFunction.coordinate L s η`: the normalised coordinate at the pair `η`,
  `s - η`.
* `FloerAnalysis.PairFunction.remainder L s η`: the remainder at the pole `η = 0`.

## Main results

* `FloerAnalysis.PairFunction.analyticAt_remainder`: the remainder is analytic.
* `FloerAnalysis.PairFunction.coordinate_eq_inv_add_remainder`: the coordinate at the pole.
* `FloerAnalysis.PairFunction.coordinate_add_coe_left`: it is periodic in the sum.
* `FloerAnalysis.PairFunction.coordinate_eq_iff`: it tells the pairs apart.
-/

open Filter Topology PeriodPair

noncomputable section

namespace FloerAnalysis.PairFunction

/-- The reciprocal of a function with a simple zero, with the value of the bounded part. -/
theorem exists_inv_eq_pole_add {f : ℂ → ℂ} {x c : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (hc : HasDerivAt f c x) (hne : c ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x = -deriv (deriv f) x / (2 * c ^ 2) ∧
      ∀ᶠ t in 𝓝[≠] x, (f t)⁻¹ = (c * (t - x))⁻¹ + g t := by
  have hsh : AnalyticAt ℂ (fun u => f (u + x)) 0 :=
    AnalyticAt.comp (g := f) (f := fun u => u + x) (by simpa using hf) (by fun_prop)
  obtain ⟨R₀, hR₀, hA⟩ := hsh.exists_eq_sum_add_pow_mul 3
  set R : ℂ → ℂ := fun t => R₀ (t - x) with hRdef
  have hR : AnalyticAt ℂ R x :=
    AnalyticAt.comp (g := R₀) (f := fun t => t - x) (by simpa using hR₀) (by fun_prop)
  set b : ℂ := deriv (deriv f) x / 2 with hb
  set den : ℂ → ℂ := fun t => c + b * (t - x) + (t - x) ^ 2 * R t with hden
  have hexp : ∀ t, f t = (t - x) * den t := fun t => by
    have h := hA (t - x)
    rw [sub_add_cancel] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDeriv_comp_add_const]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hc.deriv, h0, smul_eq_mul, zero_add,
      Nat.factorial, hden, hb, hRdef]
    push_cast
    ring
  have hda : AnalyticAt ℂ den x := by fun_prop
  have hdx : den x = c := by simp [hden]
  refine ⟨fun t => -(b + (t - x) * R t) / (c * den t),
    ((analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hR)).neg).div
      (analyticAt_const.mul hda) (by rw [hdx]; exact mul_ne_zero hne hne),
    by simp only [hdx, sub_self, zero_mul, add_zero, hb]; field_simp, ?_⟩
  have hev : ∀ᶠ t in 𝓝[≠] x, den t ≠ 0 :=
    nhdsWithin_le_nhds (hda.continuousAt.eventually_ne (by rw [hdx]; exact hne))
  filter_upwards [hev, self_mem_nhdsWithin] with t ht (htx : t ≠ x)
  have hu : t - x ≠ 0 := sub_ne_zero.2 htx
  rw [hexp t]
  field_simp
  simp only [hden]
  ring

variable {L : PeriodPair}

/-- Near every point the other lattice points are missed. -/
theorem eventually_notMem_lattice (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x),
    self_mem_nhdsWithin] with z hz hne h
  exact hz ⟨h, hne⟩

/-- Near every point an affine image misses the lattice off that point. -/
theorem eventually_add_notMem_lattice (x b : ℂ) : ∀ᶠ z in 𝓝[≠] x, z + b ∉ L.lattice := by
  have ht : Tendsto (fun z => z + b) (𝓝[≠] x) (𝓝[≠] (x + b)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto' x _ rfl).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
        simpa using ht⟩
  exact ht.eventually (eventually_notMem_lattice (x + b))

/-- A periodic function that agrees near every point with an analytic one is constant. -/
theorem exists_eq_of_periodic_of_extends {E : ℂ → ℂ} (hper : ∀ x, ∀ l ∈ L.lattice, E (x + l) = E x)
    (hloc : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g) :
    ∃ C, ∀ x g, AnalyticAt ℂ g x → E =ᶠ[𝓝[≠] x] g → g x = C := by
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
      filter_upwards [nhdsWithin_le_nhds hy,
        nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hne)] with t ht ht' using ht ht'
  have hGper : ∀ x l, l ∈ L.lattice → G (x + l) = G x := by
    intro x l hl
    obtain ⟨g, hg, he⟩ := hloc x
    rw [hG x g hg he]
    have ht : Tendsto (fun t => t - l) (𝓝[≠] (x + l)) (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' (x + l) x
          (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x + l)
        simpa [sub_eq_iff_eq_add] using ht⟩
    rw [hG (x + l) (fun t => g (t - l))
      (AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop)) ?_]
    · simp
    · filter_upwards [he.comp_tendsto ht] with t ht'
      have := hper (t - l) l hl
      rw [sub_add_cancel] at this
      rw [this]
      exact ht'
  exact ⟨G 0, fun x g hg he => (hG x g hg he).symm.trans (hGa.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice G hGa.continuous hGper).isBounded x 0)⟩

variable (L)

/-- The coordinate on the pairs of sum `s`, at the pair `η`, `s - η`. -/
def coordinate (s η : ℂ) : ℂ :=
  value L (s / 2) (η - s / 2) -
    deriv L.derivWeierstrassP (s / 2) / (2 * L.derivWeierstrassP (s / 2))

/-- The remainder of the coordinate at the pole `η = 0`. -/
def remainder (s η : ℂ) : ℂ :=
  -(η * (η * (L.derivWeierstrassPExcept 0 η + L.derivWeierstrassP s) / 2 +
      (℘[L - (0 : ℂ)] η - ℘[L] s))) / (1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s))

/-- The remainder vanishes at the pole. -/
theorem remainder_zero (s : ℂ) : remainder L s 0 = 0 := by simp [remainder]

/-- The remainder is periodic in the sum. -/
theorem remainder_add_coe (s η : ℂ) (l : L.lattice) :
    remainder L (s + l) η = remainder L s η := by
  simp only [remainder, weierstrassP_add_coe, derivWeierstrassP_add_coe]

/-- The coordinate is periodic in the point. -/
theorem coordinate_add_coe (s η : ℂ) (l : L.lattice) :
    coordinate L s (η + l) = coordinate L s η := by
  simp only [coordinate, show η + l - s / 2 = η - s / 2 + l by ring, value_add_coe]

/-- The coordinate depends on the pair only. -/
theorem coordinate_sub_self (s η : ℂ) : coordinate L s (s - η) = coordinate L s η := by
  simp only [coordinate, show s - η - s / 2 = -(η - s / 2) by ring, value_neg]

variable {L}

/-- Off the lattice the denominator of the remainder is that of the quotient. -/
theorem one_add_sq_mul_eq (s : ℂ) {η : ℂ} (hη : η ≠ 0) :
    1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s) = η ^ 2 * (℘[L] η - ℘[L] s) := by
  have h := L.weierstrassPExcept_add 0 η
  simp at h
  rw [← h]
  field_simp
  ring

/-- The quotient is `1 / η` plus the remainder. -/
theorem quotient_eq_inv_add_remainder {s η : ℂ} (hη : η ≠ 0) (hP : ℘[L] η ≠ ℘[L] s) :
    -(L.derivWeierstrassP η + L.derivWeierstrassP s) / (2 * (℘[L] η - ℘[L] s)) =
      η⁻¹ + remainder L s η := by
  have h := L.derivWeierstrassPExcept_sub 0 η
  have h1 := L.weierstrassPExcept_add 0 η
  simp at h h1
  have hden : 1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s) ≠ 0 := by
    rw [one_add_sq_mul_eq s hη]; exact mul_ne_zero (pow_ne_zero _ hη) (sub_ne_zero.2 hP)
  have hsum : ℘[L - (0 : ℂ)] η + (η ^ 2)⁻¹ - ℘[L] s =
      (1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s)) / η ^ 2 := by
    field_simp
    ring
  rw [remainder, ← h, ← h1, hsum]
  generalize 1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s) = Z at hden hsum ⊢
  have hZ : Z = 1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s) := by
    rw [eq_div_iff (pow_ne_zero _ hη)] at hsum
    rw [← hsum]
    field_simp
    ring
  field_simp
  rw [hZ]
  ring

/-- The remainder is analytic off the other poles. -/
theorem analyticAt_remainder {s η : ℂ} (hs : s ∉ L.lattice) (h0 : η ∈ L.lattice → η = 0)
    (h₁ : η - s ∉ L.lattice) (h₂ : η + s ∉ L.lattice) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => remainder L p.1 p.2) (s, η) := by
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ => L.derivWeierstrassP p.1) (s, η) :=
    AnalyticAt.comp (g := L.derivWeierstrassP) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_derivWeierstrassP s hs) analyticAt_fst
  have hP : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L] p.1) (s, η) :=
    AnalyticAt.comp (g := ℘[L]) (f := fun p : ℂ × ℂ => p.1)
      (L.analyticOnNhd_weierstrassP s hs) analyticAt_fst
  have hmem : η ∈ ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ := fun h => h.2 (h0 h.1)
  have hE : AnalyticAt ℂ (fun p : ℂ × ℂ => ℘[L - (0 : ℂ)] p.2) (s, η) :=
    AnalyticAt.comp (g := ℘[L - (0 : ℂ)]) (f := fun p : ℂ × ℂ => p.2)
      (L.analyticOnNhd_weierstrassPExcept 0 η hmem) analyticAt_snd
  have hE' : AnalyticAt ℂ (fun p : ℂ × ℂ => L.derivWeierstrassPExcept 0 p.2) (s, η) :=
    AnalyticAt.comp (g := L.derivWeierstrassPExcept 0) (f := fun p : ℂ × ℂ => p.2)
      (L.analyticOnNhd_derivWeierstrassPExcept 0 η hmem) analyticAt_snd
  have hne : 1 + η ^ 2 * (℘[L - (0 : ℂ)] η - ℘[L] s) ≠ 0 := by
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    · rw [one_add_sq_mul_eq s hη]
      refine mul_ne_zero (pow_ne_zero _ hη) (sub_ne_zero.2 fun h => ?_)
      rcases (L.weierstrassP_eq_iff (fun hm => hη (h0 hm)) hs).1 h with h' | h'
      · exact h₁ (by simpa using neg_mem h')
      · exact h₂ (by rwa [add_comm])
  exact ((analyticAt_snd.mul (((analyticAt_snd.mul (hE'.add hd)).div_const).add
    (hE.sub hP))).neg).div (analyticAt_const.add ((analyticAt_snd.pow 2).mul (hE.sub hP))) hne

/-- Off its poles the coordinate is analytic in the sum and the point. -/
theorem analyticAt_coordinate {s η : ℂ} (hs : s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => coordinate L p.1 p.2) (s, η) := by
  have ha : s / 2 + s / 2 ∉ L.lattice := by simpa using hs
  have hd := L.analyticOnNhd_derivWeierstrassP _ (notMem_of_add_self ha)
  have hhalf : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 / 2) (s, η) := analyticAt_fst.div_const
  refine (AnalyticAt.comp (g := fun p : ℂ × ℂ => value L p.1 p.2)
    (f := fun p : ℂ × ℂ => (p.1 / 2, p.2 - p.1 / 2)) (analyticAt ha ?_ ?_)
    (hhalf.prod (analyticAt_snd.sub hhalf))).sub ?_
  · show η - s / 2 - s / 2 ∉ L.lattice
    rwa [sub_sub, add_halves]
  · show η - s / 2 + s / 2 ∉ L.lattice
    rwa [sub_add_cancel]
  · exact (AnalyticAt.comp (g := deriv L.derivWeierstrassP) (f := fun p : ℂ × ℂ => p.1 / 2)
      hd.deriv hhalf).div (analyticAt_const.mul (AnalyticAt.comp (g := L.derivWeierstrassP)
        (f := fun p : ℂ × ℂ => p.1 / 2) hd hhalf))
      (mul_ne_zero two_ne_zero (derivWeierstrassP_ne_zero ha))

/-- For a sum that is no half period the coordinate is the quotient. -/
theorem coordinate_eq_quotient {s η : ℂ} (hs : s + s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) (h₂ : η + s ∉ L.lattice) :
    coordinate L s η =
      -(L.derivWeierstrassP η + L.derivWeierstrassP s) / (2 * (℘[L] η - ℘[L] s)) := by
  have hs0 : s ∉ L.lattice := notMem_of_add_self hs
  have ha : s / 2 + s / 2 ∉ L.lattice := by simpa using hs0
  set a := s / 2 with haa
  have han := notMem_of_add_self ha
  have hsd := derivWeierstrassP_ne_zero hs
  have had := derivWeierstrassP_ne_zero ha
  set k := deriv L.derivWeierstrassP a / (2 * L.derivWeierstrassP a) with hk
  set F : ℂ → ℂ := fun z =>
    -(L.derivWeierstrassP z + L.derivWeierstrassP s) / (2 * (℘[L] z - ℘[L] s)) with hF
  set E : ℂ → ℂ := fun z => coordinate L s z - F z with hE
  have hper : ∀ x, ∀ l ∈ L.lattice, E (x + l) = E x := fun x l hl => by
    simp only [hE, hF, coordinate_add_coe L s x ⟨l, hl⟩, weierstrassP_add_coe L x ⟨l, hl⟩,
      derivWeierstrassP_add_coe L x ⟨l, hl⟩]
  have hPd : ∀ z ∉ L.lattice, HasDerivAt ℘[L] (L.derivWeierstrassP z) z := fun z hz => by
    simpa using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  -- the reciprocal of the value near the two poles
  set f : ℂ → ℂ := fun z => (℘[L] (z - a) - ℘[L] a) / (-L.derivWeierstrassP a) with hf
  have hfa : ∀ x, x - a ∉ L.lattice → AnalyticAt ℂ f x := fun x hx =>
    ((AnalyticAt.comp (g := ℘[L]) (f := fun z => z - a) (L.analyticOnNhd_weierstrassP _ hx)
      (by fun_prop)).sub analyticAt_const).div_const
  have hfd : ∀ x, x - a ∉ L.lattice →
      HasDerivAt f (L.derivWeierstrassP (x - a) / (-L.derivWeierstrassP a)) x := fun x hx =>
    (((hPd _ hx).comp_sub_const x a).sub_const (℘[L] a)).div_const _
  have hfc : ∀ x, x - a ∉ L.lattice → ∀ᶠ z in 𝓝[≠] x, coordinate L s z = (f z)⁻¹ - k := by
    intro x hx
    filter_upwards [nhdsWithin_le_nhds ((continuous_id.sub continuous_const).continuousAt
      |>.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hx))] with z hz
    have hz' : z - a ∉ L.lattice := hz
    simp only [coordinate, ← haa, value_of_notMem L hz', hf, inv_div, hk]
  -- the local extensions
  have hzero : ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ E =ᶠ[𝓝[≠] 0] g := by
    have hna : (0 : ℂ) - a ∉ L.lattice := by simpa using han
    have hc : HasDerivAt f 1 0 := by
      refine (hfd 0 hna).congr_deriv ?_
      rw [zero_sub, derivWeierstrassP_neg, div_self (neg_ne_zero.2 had)]
    obtain ⟨g, hg, hg0, hge⟩ := exists_inv_eq_pole_add (hfa 0 hna) (by simp [hf]) hc one_ne_zero
    have hR : AnalyticAt ℂ (fun z => remainder L s z) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ => remainder L p.1 p.2) (f := fun z => (s, z))
        (analyticAt_remainder hs0 (fun _ => rfl) (by simpa using hs0) (by simpa using hs0))
        (analyticAt_const.prod analyticAt_id)
    have hk0 : g 0 = k := by
      rw [hg0, hk]
      have hder : deriv f =ᶠ[𝓝 0] fun z =>
          L.derivWeierstrassP (z - a) / (-L.derivWeierstrassP a) := by
        filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (L.isClosed_lattice.isOpen_compl.mem_nhds hna)] with z hz
        exact (hfd z hz).deriv
      have heven : deriv L.derivWeierstrassP (-a) = deriv L.derivWeierstrassP a := by
        have h := deriv_comp_neg (f := L.derivWeierstrassP) a
        rw [show (fun z => L.derivWeierstrassP (-z)) = fun z => -L.derivWeierstrassP z from
          funext L.derivWeierstrassP_neg, deriv.fun_neg] at h
        exact (neg_inj.1 h).symm
      rw [hder.deriv_eq, deriv_div_const, deriv_comp_sub_const, zero_sub, heven]
      field_simp
    refine ⟨fun z => g z - k - remainder L s z, (hg.sub analyticAt_const).sub hR,
      by simp [hk0, remainder_zero], ?_⟩
    filter_upwards [hge, hfc 0 hna, eventually_notMem_lattice (0 : ℂ),
      eventually_add_notMem_lattice (0 : ℂ) s, eventually_add_notMem_lattice (0 : ℂ) (-s)]
      with z h1 h2 hz hzs hzs'
    have hP : ℘[L] z ≠ ℘[L] s := fun h => ((L.weierstrassP_eq_iff hz hs0).1 h).elim
      (fun h' => hzs' (by simpa [sub_eq_add_neg] using neg_mem h'))
      fun h' => hzs (by rwa [add_comm])
    have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
    simp only [hE, hF, h2, h1, quotient_eq_inv_add_remainder hz0 hP, one_mul, sub_zero]
    ring
  have hat : ∀ x, x ∉ L.lattice → x - s ∉ L.lattice → x + s ∉ L.lattice → AnalyticAt ℂ E x := by
    intro x hx hx1 hx2
    refine (AnalyticAt.comp (g := fun p : ℂ × ℂ => coordinate L p.1 p.2) (f := fun z => (s, z))
      (analyticAt_coordinate hs0 hx hx1) (analyticAt_const.prod analyticAt_id)).sub
      (((L.analyticOnNhd_derivWeierstrassP x hx).add analyticAt_const).neg.div
        (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP x hx).sub analyticAt_const)) ?_)
    exact mul_ne_zero two_ne_zero (sub_ne_zero.2 fun h => ((L.weierstrassP_eq_iff hx hs0).1 h).elim
      (fun h' => hx1 (by simpa using neg_mem h')) fun h' => hx2 (by rwa [add_comm]))
  have hpole : ∃ g, AnalyticAt ℂ g s ∧ E =ᶠ[𝓝[≠] s] g := by
    have hsa : s - a = a := by rw [haa]; ring
    have hna : s - a ∉ L.lattice := by rw [hsa]; exact han
    have hc : HasDerivAt f (-1) s := by
      refine (hfd s hna).congr_deriv ?_
      rw [hsa, div_neg, div_self had]
    obtain ⟨g, hg, -, hge⟩ :=
      exists_inv_eq_pole_add (hfa s hna) (by simp [hf, hsa]) hc (by norm_num)
    set e : ℂ → ℂ := fun z =>
      -(2 * (℘[L] z - ℘[L] s)) / (L.derivWeierstrassP z + L.derivWeierstrassP s) with he
    have h2d : L.derivWeierstrassP s + L.derivWeierstrassP s ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero two_ne_zero hsd
    have hDd : HasDerivAt (fun z => L.derivWeierstrassP z + L.derivWeierstrassP s)
        (deriv L.derivWeierstrassP s) s :=
      (L.analyticOnNhd_derivWeierstrassP s hs0).differentiableAt.hasDerivAt.add_const _
    have hec : HasDerivAt e (-1) s := by
      refine ((((hPd s hs0).sub_const (℘[L] s)).const_mul 2).fun_neg.fun_div hDd
        h2d).congr_deriv ?_
      field_simp
      ring
    have hea : AnalyticAt ℂ e s :=
      ((analyticAt_const.mul ((L.analyticOnNhd_weierstrassP s hs0).sub analyticAt_const)).neg).div
        ((L.analyticOnNhd_derivWeierstrassP s hs0).add analyticAt_const) h2d
    obtain ⟨g', hg', -, hge'⟩ := exists_inv_eq_pole_add hea (by simp [he]) hec (by norm_num)
    refine ⟨fun z => g z - k - g' z, (hg.sub analyticAt_const).sub hg', ?_⟩
    filter_upwards [hge, hge', hfc s hna] with z h1 h2 h3
    have hFe : F z = (e z)⁻¹ := by
      simp only [hF, he, neg_div, inv_neg, inv_div]
    simp only [hE, h3, h1, hFe, h2]
    ring
  have hremov : ∃ g, AnalyticAt ℂ g (-s) ∧ E =ᶠ[𝓝[≠] (-s)] g := by
    have hns : -s ∉ L.lattice := fun h => hs0 (neg_mem_iff.1 h)
    have h3 : -s - s ∉ L.lattice := fun h => hs (by simpa using neg_mem h)
    have hnum := (L.analyticOnNhd_derivWeierstrassP _ hns).hasFPowerSeriesAt
      |>.has_fpower_series_dslope_fslope |>.analyticAt
    have hden := (L.analyticOnNhd_weierstrassP _ hns).hasFPowerSeriesAt
      |>.has_fpower_series_dslope_fslope |>.analyticAt
    refine ⟨fun z => coordinate L s z -
      -dslope L.derivWeierstrassP (-s) z / (2 * dslope ℘[L] (-s) z),
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => coordinate L p.1 p.2) (f := fun z => (s, z))
        (analyticAt_coordinate hs0 hns h3) (analyticAt_const.prod analyticAt_id)).sub
        (hnum.neg.div (analyticAt_const.mul hden) ?_), ?_⟩
    · rw [dslope_same, (hPd _ hns).deriv, derivWeierstrassP_neg]
      exact mul_ne_zero two_ne_zero (neg_ne_zero.2 hsd)
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ -s)
      have e1 := sub_smul_dslope L.derivWeierstrassP (-s) z
      have e2 := sub_smul_dslope ℘[L] (-s) z
      rw [derivWeierstrassP_neg, sub_neg_eq_add, sub_neg_eq_add, smul_eq_mul] at e1
      rw [weierstrassP_neg, sub_neg_eq_add, smul_eq_mul] at e2
      have hzne : z + s ≠ 0 := fun h => hz (by linear_combination h)
      simp only [hE, hF, ← e1, ← e2]
      rw [show 2 * ((z + s) * dslope ℘[L] (-s) z) = (z + s) * (2 * dslope ℘[L] (-s) z) by ring,
        neg_mul_eq_mul_neg, mul_div_mul_left _ _ hzne]
  have hloc : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := by
    intro x
    have shift : ∀ y : ℂ, x - y ∈ L.lattice →
        (∃ g, AnalyticAt ℂ g y ∧ E =ᶠ[𝓝[≠] y] g) →
          ∃ g, AnalyticAt ℂ g x ∧ E =ᶠ[𝓝[≠] x] g := by
      rintro y hy ⟨g, hg, hge⟩
      have ht : Tendsto (fun t => t - (x - y)) (𝓝[≠] x) (𝓝[≠] y) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' x y
            (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
          simpa [sub_eq_iff_eq_add, Set.mem_compl_iff] using ht⟩
      refine ⟨fun t => g (t - (x - y)), AnalyticAt.comp (g := g) (by simpa using hg) (by fun_prop),
        ?_⟩
      filter_upwards [hge.comp_tendsto ht] with t ht'
      have := hper (t - (x - y)) _ hy
      rw [sub_add_cancel] at this
      rw [this]
      exact ht'
    by_cases hx : x ∈ L.lattice
    · obtain ⟨g, hg, -, hge⟩ := hzero
      exact shift 0 (by simpa using hx) ⟨g, hg, hge⟩
    by_cases hx1 : x - s ∈ L.lattice
    · exact shift s hx1 hpole
    by_cases hx2 : x + s ∈ L.lattice
    · exact shift (-s) (by simpa using hx2) hremov
    exact ⟨E, hat x hx hx1 hx2, EventuallyEq.rfl⟩
  obtain ⟨C, hC⟩ := exists_eq_of_periodic_of_extends hper hloc
  obtain ⟨g, hg, hg0, hge⟩ := hzero
  have hη := (hC η E (hat η h₀ h₁ h₂) EventuallyEq.rfl).trans (hC 0 g hg hge).symm
  rw [hg0] at hη
  exact sub_eq_zero.1 hη

/-- **Near the pole the coordinate is `1 / η` plus the remainder.** -/
theorem coordinate_eq_inv_add_remainder {s η : ℂ} (hs : s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) (h₂ : η + s ∉ L.lattice) :
    coordinate L s η = η⁻¹ + remainder L s η := by
  have hc1 : ContinuousAt (fun t => coordinate L t η) s :=
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => coordinate L p.1 p.2) (f := fun t => (t, η))
      (analyticAt_coordinate hs h₀ h₁) (analyticAt_id.prod analyticAt_const)).continuousAt
  have hc2 : ContinuousAt (fun t => η⁻¹ + remainder L t η) s :=
    (analyticAt_const.add (AnalyticAt.comp (g := fun p : ℂ × ℂ => remainder L p.1 p.2)
      (f := fun t => (t, η)) (analyticAt_remainder hs (fun h => absurd h h₀) h₁ h₂)
      (analyticAt_id.prod analyticAt_const))).continuousAt
  refine tendsto_nhds_unique (l := 𝓝[≠] s) (hc1.mono_left nhdsWithin_le_nhds) ?_
  refine (hc2.mono_left nhdsWithin_le_nhds).congr' ?_
  have hopen := L.isClosed_lattice.isOpen_compl
  have hhalf : ∀ᶠ t in 𝓝[≠] s, t + t ∉ L.lattice := by
    have ht : Tendsto (fun t : ℂ => t + t) (𝓝[≠] s) (𝓝[≠] (s + s)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_id).tendsto' s _ rfl).mono_left
        nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ s) (he : t + t = s + s)
          exact ht (by linear_combination he / 2)⟩
    exact ht.eventually (eventually_notMem_lattice _)
  filter_upwards [hhalf,
    nhdsWithin_le_nhds ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds h₁)),
    nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds h₂))] with t ht (ht1 : η - t ∉ L.lattice) (ht2 : η + t ∉ L.lattice)
  have hP : ℘[L] η ≠ ℘[L] t := fun h =>
    ((L.weierstrassP_eq_iff h₀ (notMem_of_add_self ht)).1 h).elim
    (fun h' => ht1 (by simpa using neg_mem h')) fun h' => ht2 (by rwa [add_comm])
  rw [coordinate_eq_quotient ht h₀ ht1 ht2,
    quotient_eq_inv_add_remainder (fun h => h₀ (by rw [h]; exact zero_mem _)) hP]

/-- **The coordinate depends on the sum modulo the lattice only.** -/
theorem coordinate_add_coe_left {s η : ℂ} (hs : s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) (l : L.lattice) : coordinate L (s + l) η = coordinate L s η := by
  have hmem : ∀ z : ℂ, z + l ∈ L.lattice ↔ z ∈ L.lattice := fun z =>
    ⟨fun h => by simpa using sub_mem h l.2, fun h => add_mem h l.2⟩
  have hmem' : ∀ z : ℂ, z - l ∈ L.lattice ↔ z ∈ L.lattice := fun z =>
    ⟨fun h => by simpa using add_mem h l.2, fun h => sub_mem h l.2⟩
  have hc : ∀ t ∉ L.lattice, η - t ∉ L.lattice →
      ContinuousAt (fun z => coordinate L t z) η := fun t ht ht1 =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => coordinate L p.1 p.2) (f := fun z => (t, z))
      (analyticAt_coordinate ht h₀ ht1) (analyticAt_const.prod analyticAt_id)).continuousAt
  have hs' : s + l ∉ L.lattice := mt (hmem s).1 hs
  have h₁' : η - (s + l) ∉ L.lattice := by rw [← sub_sub]; exact mt (hmem' _).1 h₁
  refine tendsto_nhds_unique (l := 𝓝[≠] η) ((hc _ hs' h₁').mono_left nhdsWithin_le_nhds)
    (((hc _ hs h₁).mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [eventually_notMem_lattice η, eventually_add_notMem_lattice η s,
    eventually_add_notMem_lattice η (-s)] with z hz hzp hzm
  rw [← sub_eq_add_neg] at hzm
  rw [coordinate_eq_inv_add_remainder hs' hz (by rw [← sub_sub]; exact mt (hmem' _).1 hzm)
      (by rw [← add_assoc]; exact mt (hmem _).1 hzp),
    coordinate_eq_inv_add_remainder hs hz hzm hzp, remainder_add_coe]

/-- Two points off the poles have the same coordinate exactly when they give the same pair. -/
theorem coordinate_eq_iff {s η η' : ℂ} (hs : s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) (h₀' : η' ∉ L.lattice) (h₁' : η' - s ∉ L.lattice) :
    coordinate L s η = coordinate L s η' ↔ η' - η ∈ L.lattice ∨ η' + η - s ∈ L.lattice := by
  rw [coordinate, coordinate, sub_left_inj, eq_iff (by rwa [add_halves]) ?_ ?_ ?_ ?_]
  · rw [show η' - s / 2 - (η - s / 2) = η' - η by ring,
      show η' - s / 2 + (η - s / 2) = η' + η - s by ring]
  · rwa [sub_sub, add_halves]
  · rwa [sub_add_cancel]
  · rwa [sub_sub, add_halves]
  · rwa [sub_add_cancel]

/-- The coordinate takes every value off its poles. -/
theorem exists_coordinate_eq {s : ℂ} (hs : s ∉ L.lattice) (h : ℂ) :
    ∃ η, η ∉ L.lattice ∧ η - s ∉ L.lattice ∧ coordinate L s η = h := by
  obtain ⟨w, h₁, h₂, he⟩ := exists_eq (L := L) (show s / 2 + s / 2 ∉ L.lattice by simpa using hs)
    (h + deriv L.derivWeierstrassP (s / 2) / (2 * L.derivWeierstrassP (s / 2)))
  refine ⟨w + s / 2, h₂, by rwa [show w + s / 2 - s = w - s / 2 by ring], ?_⟩
  simp [coordinate, he]

end FloerAnalysis.PairFunction
