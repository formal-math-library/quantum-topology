/-
The energy of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveEnds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TamingForm

/-!
# The energy of a holomorphic curve

The integral of the differential of `f α` over a holomorphic curve, for a function `f` of the height
which is constant far up and far down, is given by the periods of the closed orbits at the ends.

## Main results

* `EmbeddedContact.IsChartPartition.pieceIntegral_tamingDensity_eq`: the energy of a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- Smooth functions that fall from one to zero. -/
private theorem exists_cutOff : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s ≤ 0, θ s = 1) ∧
    (∀ s, 1 ≤ s → θ s = 0) ∧ ∀ s, θ s ∈ Icc (0 : ℝ) 1 :=
  ⟨fun s => Real.smoothTransition (1 - s), Real.smoothTransition.contDiff.comp (by fun_prop),
    fun s hs => Real.smoothTransition.one_of_one_le (by linarith),
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- **Fatou's lemma** for integrable functions. -/
private theorem integrable_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → ℝ} {f : Ω → ℝ} (hG : ∀ n, Integrable (G n) μ)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (f x))) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ x, ‖G n x‖ ∂μ ≤ C) : Integrable f μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hG n).1) hf, ?_⟩
  refine ((lintegral_congr_ae (hf.mono fun x hx => hx.enorm.liminf_eq.symm)).trans_le
    (lintegral_liminf_le' fun n => (hG n).1.enorm)).trans_lt
      ((liminf_le_of_frequently_le' (hC.mono fun n hn => ?_).frequently).trans_lt
        (ENNReal.ofReal_lt_top (r := C)))
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hG n)]
  exact ENNReal.ofReal_le_ofReal hn

namespace IsChartPartition

variable {N : ℕ} {b : Fin N → u.Domain} {A : Fin N → Set u.Domain} (hA : IsChartPartition b A)
include hA

/-- The energy of the parts of a holomorphic curve at heights in long intervals. -/
private theorem tendsto_pieceIntegral_cutOff (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ} (he : u.HasEnds α p m) {f : ℝ → ℝ} {a' b' : ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ᶠ s in atBot, f s = a') (hb : ∀ᶠ s in atTop, f s = b')
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ s ≤ 0, θ s = 1) (hθ0 : ∀ s, 1 ≤ s → θ s = 0) :
    Tendsto (fun R => pieceIntegral 1 (fun j => chartAt ℂ (b j) '' (A j \ u.punctures))
      (fun j => u.map ∘ (chartAt ℂ (b j)).symm) fun ψ ζ =>
        θ ((ψ ζ).1 - R) * θ (-(ψ ζ).1 - R) *
          tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) ψ ζ) atTop
      (𝓝 (b' * action α p - a' * action α m)) := by
  have h0 (s : ℝ) (hs : s < 0 ∨ 1 < s) : deriv θ s = 0 := by
    rcases hs with hs | hs
    · have h : θ =ᶠ[𝓝 s] fun _ => 1 := (eventually_lt_nhds hs).mono fun t ht => hθ1 t ht.le
      rw [h.deriv_eq, deriv_const]
    · have h : θ =ᶠ[𝓝 s] fun _ => 0 := (eventually_gt_nhds hs).mono fun t ht => hθ0 t ht.le
      rw [h.deriv_eq, deriv_const]
  have hθc : HasCompactSupport (deriv θ) :=
    .intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs =>
      h0 s (or_iff_not_imp_left.2 fun h => not_le.1 fun h' => hs ⟨not_lt.1 h, h'⟩)
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hI : ∫ s, deriv θ s = -1 := by
    rw [integral_of_hasDerivAt_of_tendsto (m := 1) (n := 0)
      (fun s => (hθ.differentiable (by simp) s).hasDerivAt)
      (hθ'.integrable_of_hasCompactSupport hθc)
      (tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun s hs => (hθ1 s hs).symm))
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun s hs => (hθ0 s hs).symm))]
    norm_num
  have hp := hA.tendsto_pieceIntegral_end hα hX hu he 1 hθ' hθc
  have hm := hA.tendsto_pieceIntegral_end hα hX hu he (-1) hθ' hθc
  rw [hI, if_pos rfl] at hp
  rw [hI, if_neg (by decide)] at hm
  have hlim := (hm.const_mul a').sub (hp.const_mul b')
  have hlim' : a' * (action α m * -1) - b' * (action α p * -1) =
      b' * action α p - a' * action α m := by ring
  rw [hlim'] at hlim
  obtain ⟨Ra, hRa⟩ := eventually_atBot.1 ha
  obtain ⟨Rb, hRb⟩ := eventually_atTop.1 hb
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop Rb, eventually_ge_atTop (-Ra)]
    with R hR0 hRb' hRa'
  let c (s : ℝ) : ℝ := θ (s - R) * θ (-s - R) * f s
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hR (s : ℝ) (hs : R + 1 < |s|) : (s - R < 0 ∨ 1 < s - R) ∧ (-s - R < 0 ∨ 1 < -s - R) ∧
      θ (s - R) * θ (-s - R) = 0 := by
    rcases lt_abs.1 hs with h | h
    · exact ⟨.inr (by linarith), .inl (by linarith), by rw [hθ0 _ (by linarith), zero_mul]⟩
    · exact ⟨.inl (by linarith), .inr (by linarith), by rw [hθ0 (-s - R) (by linarith), mul_zero]⟩
  have hcc : HasCompactSupport c := by
    refine .intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun s hs => ?_
    rw [show c s = _ * f s from rfl, (hR s (not_le.1 fun h => hs (abs_le.1 h))).2.2, zero_mul]
  have hc' (s : ℝ) : deriv c s = θ (s - R) * θ (-s - R) * deriv f s + b' * deriv θ (s - R) -
      a' * deriv θ (-s - R) := by
    have h1 : HasDerivAt (fun s => θ (s - R)) (deriv θ (s - R)) s :=
      ((hθ.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).sub_const R)
        ).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun s => θ (-s - R)) (-deriv θ (-s - R)) s :=
      ((hθ.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).neg.sub_const R)
        ).congr_deriv (mul_neg_one _)
    have h3 := (h1.mul h2).mul (hf.differentiable (by simp) s).hasDerivAt
    have h4 : deriv θ (s - R) * (θ (-s - R) * f s) = deriv θ (s - R) * b' := by
      rcases lt_or_ge (s - R) 0 with h | h
      · rw [h0 _ (.inl h), zero_mul, zero_mul]
      · rw [hθ1 (-s - R) (by linarith), hRb s (by linarith), one_mul]
    have h5 : deriv θ (-s - R) * (θ (s - R) * f s) = deriv θ (-s - R) * a' := by
      rcases lt_or_ge (-s - R) 0 with h | h
      · rw [h0 _ (.inl h), zero_mul, zero_mul]
      · rw [hθ1 (s - R) (by linarith), hRa s (by linarith), one_mul]
    refine h3.deriv.trans ?_
    simp only [Pi.mul_apply]
    linear_combination h4 - h5
  let D (σ : ℤˣ) (x : ℝ × M) : ℝ := deriv θ ((σ : ℤ) * x.1 - R)
  have hD (σ : ℤˣ) (j : Fin N) := hA.integrableOn_tamingDensity hα hu (g := D σ) (h := 0)
    (R := R + 1) (by fun_prop) continuous_zero (fun x hx => ⟨h0 _ (by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using (hR _ hx).1
      · simpa using (hR _ hx).2.1), rfl⟩) j
  have hC (j : Fin N) := hA.integrableOn_tamingDensity hα hu (g := fun x => deriv c x.1)
    (h := fun x => c x.1) (R := R + 1) ((hc.continuous_deriv (by simp)).comp continuous_fst)
    (hc.continuous.comp continuous_fst) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hR _ hx
      simp only [hc', c, h0 _ h1, h0 _ h2, h3, zero_mul, mul_zero, add_zero, sub_zero, and_self]) j
  have h6 (ψ : ℂ → ℝ × M) (ζ : ℂ) : θ ((ψ ζ).1 - R) * θ (-(ψ ζ).1 - R) *
      tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) ψ ζ =
        tamingDensity α (fun x => deriv c x.1) (fun x => c x.1) ψ ζ +
          (a' * tamingDensity α (D (-1)) 0 ψ ζ - b' * tamingDensity α (D 1) 0 ψ ζ) := by
    simp [tamingDensity, tamingForm, hc', D, c]
    ring
  have h7 := hA.pieceIntegral_tamingDensity_eq_zero hα hu hc hcc
  have h8 (j : Fin N) :=
    (integral_add (hC j) (((hD (-1) j).const_mul a').sub ((hD 1 j).const_mul b'))).trans
      (congrArg _ (integral_sub ((hD (-1) j).const_mul a') ((hD 1 j).const_mul b')))
  simp only [pieceIntegral, Pi.one_apply, Nat.cast_one, one_mul] at h7 ⊢
  simp only [h6]
  refine ((Finset.sum_congr rfl fun j _ => h8 j).trans ?_).symm
  simp only [Finset.sum_add_distrib, h7, zero_add, Finset.sum_sub_distrib, integral_const_mul,
    Finset.mul_sum, D]

/-- **The energy of a curve** is given by its ends. -/
theorem pieceIntegral_tamingDensity_eq (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hu : u.IsTamedCurve α X) {p m : Set M →₀ ℕ} (he : u.HasEnds α p m) {f : ℝ → ℝ} {a' b' : ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ᶠ s in atBot, f s = a') (hb : ∀ᶠ s in atTop, f s = b') :
    let φ j := u.map ∘ (chartAt ℂ (b j)).symm
    let A' j := chartAt ℂ (b j) '' (A j \ u.punctures)
    (∀ j, IntegrableOn (tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) (φ j)) (A' j)) ∧
      pieceIntegral 1 A' φ (tamingDensity α (fun x => deriv f x.1) fun x => f x.1) =
        b' * action α p - a' * action α m := by
  intro φ A'
  obtain ⟨θ, hθ, hθ1, hθ0, hθI⟩ := exists_cutOff
  have hm (j : Fin N) : MeasurableSet (A' j) := hA.measurableSet_sdiff_punctures j
  -- the cut-off functions tend to one
  have h1 (s : ℝ) : ∀ᶠ n : ℕ in atTop, θ (s - n) * θ (-s - n) = 1 := by
    filter_upwards [eventually_ge_atTop ⌈|s|⌉₊] with n hn
    have h2 := Nat.ceil_le.1 hn
    rw [hθ1 _ (by linarith [le_abs_self s]), hθ1 _ (by linarith [neg_abs_le s]), mul_one]
  have h2 (s t : ℝ) : θ s * θ t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hθI s).1 (hθI t).1, mul_le_one₀ (hθI s).2 (hθI t).1 (hθI t).2⟩
  have hk {k : ℝ → ℝ} (hk : Continuous k) (j : Fin N) :
      AEStronglyMeasurable (fun ζ => k (φ j ζ).1) (MeasureTheory.volume.restrict (A' j)) :=
    (hk.comp_continuousOn ((hu.isHolomorphicMap_chart (b j)).1.continuousOn.mono
      (hA.image_sdiff_punctures_subset j)).fst).aestronglyMeasurable (hm j)
  -- the energy is finite
  have h3 (j : Fin N) : IntegrableOn (tamingDensity α 0 1 (φ j)) (A' j) := by
    have h4 := (hA.tendsto_pieceIntegral_cutOff hα hX hu he (f := 1) (a' := 1) (b' := 1)
      contDiff_const (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) hθ hθ1 hθ0).comp
        tendsto_natCast_atTop_atTop
    have h5 (i : Fin N) (ζ : ℂ) (hζ : ζ ∈ A' i) : 0 ≤ tamingDensity α 0 1 (φ i) ζ :=
      (hu.isHolomorphicMap_chart (b i)).tamingDensity_nonneg hX
        (hA.image_sdiff_punctures_subset i hζ)
    have h6 (n : ℕ) (i : Fin N) : IntegrableOn (fun ζ => θ ((φ i ζ).1 - n) * θ (-(φ i ζ).1 - n) *
        tamingDensity α 0 1 (φ i) ζ) (A' i) := by
      refine (hA.integrableOn_tamingDensity hα hu (g := 0)
        (h := fun x => θ (x.1 - n) * θ (-x.1 - n)) (R := n + 1) continuous_zero (by fun_prop)
        (fun x hx => ⟨rfl, ?_⟩) i).congr_fun
          (fun ζ _ => by simp [tamingDensity, tamingForm, φ]) (hm i)
      rcases lt_abs.1 hx with h | h
      · rw [hθ0 _ (by linarith), zero_mul]
      · rw [hθ0 (-x.1 - n) (by linarith), mul_zero]
    refine integrable_of_tendsto (h6 · j) (.of_forall fun ζ => ?_)
      ((h4.eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => le_trans ?_ hn)
    · exact tendsto_const_nhds.congr' ((h1 (φ j ζ).1).mono fun n hn => by simp only [hn, one_mul])
    · have h7 (i : Fin N) : 0 ≤ ∫ ζ in A' i, θ ((φ i ζ).1 - n) * θ (-(φ i ζ).1 - n) *
          tamingDensity α 0 1 (φ i) ζ :=
        setIntegral_nonneg (hm i) fun ζ hζ => mul_nonneg (h2 _ _).1 (h5 i ζ hζ)
      have h8 : (fun x : ℝ × M => deriv (1 : ℝ → ℝ) x.1) = 0 := by
        ext x
        simp
      simp only [pieceIntegral, Function.comp_def, h8, Pi.one_apply, Nat.cast_one, one_mul]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => h7 i) (Finset.mem_univ j))
      exact setIntegral_congr_fun (hm j) fun ζ hζ =>
        Real.norm_of_nonneg (mul_nonneg (h2 _ _).1 (h5 j ζ hζ))
  have h4 (j : Fin N) : IntegrableOn (tamingDensity α (fun x => deriv f x.1) (fun x => f x.1) (φ j))
      (A' j) := by
    obtain ⟨Ra, hRa⟩ := eventually_atBot.1 ha
    obtain ⟨Rb, hRb⟩ := eventually_atTop.1 hb
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc Ra Rb)
      hf.continuous.continuousOn
    have h5 (s : ℝ) : ‖f s‖ ≤ max B (max ‖a'‖ ‖b'‖) := by
      rcases le_or_gt s Ra with h | h
      · rw [hRa s h]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · rcases le_or_gt Rb s with h' | h'
        · rw [hRb s h']
          exact (le_max_right _ _).trans (le_max_right _ _)
        · exact (hB s ⟨h.le, h'.le⟩).trans (le_max_left _ _)
    have h6 (s : ℝ) (hs : max |Ra| |Rb| < |s|) : deriv f s = 0 := by
      rcases lt_abs.1 hs with h | h
      · have h7 : f =ᶠ[𝓝 s] fun _ => b' := (eventually_gt_nhds
          ((le_abs_self Rb).trans_lt ((le_max_right _ _).trans_lt h))).mono fun t ht => hRb t ht.le
        rw [h7.deriv_eq, deriv_const]
      · have h7 : f =ᶠ[𝓝 s] fun _ => a' := (eventually_lt_nhds (by
          linarith [neg_abs_le Ra, le_max_left |Ra| |Rb|])).mono fun t ht => hRa t ht.le
        rw [h7.deriv_eq, deriv_const]
    have h7 := hA.integrableOn_tamingDensity hα hu (g := fun x => deriv f x.1) (h := 0)
      ((hf.continuous_deriv (by simp)).comp continuous_fst) continuous_zero
      (fun x hx => ⟨h6 _ hx, rfl⟩) j
    refine (h7.add ((h3 j).bdd_mul (hk hf.continuous j) (.of_forall fun ζ => h5 _))).congr
      (.of_forall fun ζ => ?_)
    simp [tamingDensity, tamingForm, φ]
  refine ⟨h4, tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => ?_)
    ((hA.tendsto_pieceIntegral_cutOff hα hX hu he hf ha hb hθ hθ1 hθ0).comp
      tendsto_natCast_atTop_atTop)⟩
  refine (tendsto_integral_of_dominated_convergence _ (fun n => ?_) (h4 j).norm (fun n => ?_) ?_
    ).const_mul _
  · exact (hk (k := fun s => θ (s - n) * θ (-s - n)) (by fun_prop) j).mul (h4 j).1
  · refine .of_forall fun ζ => ?_
    rw [norm_mul, Real.norm_of_nonneg (h2 _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h2 _ _).2
  · exact .of_forall fun ζ => tendsto_const_nhds.congr' ((h1 (φ j ζ).1).mono fun n hn =>
      ((congrArg (· * _) hn).trans (one_mul _)).symm)

end IsChartPartition

end EmbeddedContact
