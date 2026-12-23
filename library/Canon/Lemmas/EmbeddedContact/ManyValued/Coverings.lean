/-
Near a singular point a many-valued function is a finite union of graphs over coverings.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.FiniteSets
import Canon.Lemmas.EmbeddedContact.ManyValued.PowerMap
import Canon.Lemmas.EmbeddedContact.ManyValued.Sheets

/-!
# Branches near a singular point

If the number of values of a many-valued holomorphic function is constant off a point, its values
near the point are those of finitely many functions of roots of the variable.

## Main results

* `EmbeddedContact.IsManyValued.exists_branches`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology Function
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K : ℝ} {D : Set ℂ} {W : Set (ℂ × ℂ)} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ}
  {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

namespace IsManyValued

/-- A continuous choice of a value is locally a smooth sheet. -/
private theorem exists_sheet (h : IsManyValued K D g a c y y') (hD : IsOpen D) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ W)
    {u f : ℂ → ℂ} {t : ℂ} (ht : u t ∈ D) {n : ℕ} (hn : ∀ᶠ x in 𝓝 (u t), (range (y x)).ncard = n)
    (hu : ContinuousAt u t) (hf : ContinuousAt f t) (hfy : ∀ᶠ t in 𝓝 t, f t ∈ range (y (u t))) :
    ∃ (φ : ℂ → ℂ) (k : ℕ), 0 < k ∧ (∀ᶠ t in 𝓝 t, f t = φ (u t)) ∧ ContDiffAt ℝ ∞ φ (u t) ∧
      (∀ᶠ x in 𝓝 (u t), φ x ∈ range (y x) ∧ Nat.card {i // y x i = φ x} = k) ∧
      ∀ v, fderiv ℝ φ (u t) (a (u t) (φ (u t)) v) =
        I * fderiv ℝ φ (u t) v + c (u t) (φ (u t)) v := by
  obtain ⟨s, hs, hsD, φ, k, hφ, -, hφy⟩ := h.exists_sheets hD hW ha hc hy ht hn
  have hB : ball (u t) s ∈ 𝓝 (u t) := ball_mem_nhds _ hs
  obtain ⟨j, hj⟩ := exists_eventuallyEq (ψ := fun j t => φ j (u t)) (f := f) (x := t)
    (fun j => ((hφ j).continuousOn.continuousAt hB).comp hu) (hφy _ (mem_ball_self hs)).1 hf (by
      filter_upwards [hfy, hu.eventually hB] with t h1 h2
      rwa [(hφy _ h2).2.1] at h1)
  refine ⟨φ j, k j, ((hφy _ (mem_ball_self hs)).2.2 j).1, hj, (hφ j).contDiffAt hB, ?_,
    ((hφy _ (mem_ball_self hs)).2.2 j).2.2⟩
  filter_upwards [hB] with x hx
  exact ⟨(hφy x hx).2.1 ▸ mem_range_self j, ((hφy x hx).2.2 j).2.1⟩

/-- The derivatives of all sheets are bounded at almost every point. -/
private theorem ae_norm_fderiv_le (h : IsManyValued K D g a c y y') (hD : IsOpen D) (hW : IsOpen W)
    (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ W)
    {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) {n : ℕ} (hn : ∀ x ∈ U, (range (y x)).ncard = n) :
    ∀ᵐ x, x ∈ U → ∀ φ : ℂ → ℂ, ContinuousAt φ x → (∀ᶠ x in 𝓝 x, φ x ∈ range (y x)) →
      ‖fderiv ℝ φ x‖ ≤ g x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x₁ hx₁ => ?_
  have hx : x₁ ∈ U := by
    by_contra hx
    exact hx₁ fun hx' => absurd hx' hx
  obtain ⟨s, hs, hsD, φ, k, hφ, hφg, hφy⟩ := h.exists_sheets hD hW ha hc hy (hUD hx)
    (n := n) (eventually_of_mem (hU.mem_nhds hx) hn)
  have h0 := ae_iff.1 (ae_all_iff.2 hφg)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x₁ hs), measure_mono_null (fun x hx => ?_) h0⟩
  refine fun hb => hx.1 fun _ ψ hψ hψy => ?_
  have hB : ball x₁ s ∈ 𝓝 x := isOpen_ball.mem_nhds hx.2
  obtain ⟨j, hj⟩ := exists_eventuallyEq (ψ := φ) (fun j => (hφ j).continuousOn.continuousAt hB)
    (hφy x hx.2).1 hψ (by
      filter_upwards [hψy, hB] with x h1 h2
      rwa [(hφy x h2).2.1] at h1)
  rw [hj.fderiv_eq]
  exact hb j hx.2

/-- The energy of a function that is a sheet over a power of the variable. -/
private theorem integrableOn_sq_norm_fderiv {d : ℕ} (hd : d ≠ 0) {C : Set ℂ} {x₀ : ℂ} {ρ : ℝ}
    {f : ℂ → ℂ} (hC : ∫⁻ x in C, ENNReal.ofReal (g x ^ 2) < ⊤) (hρ : ∀ t ∈ ball 0 ρ, x₀ + t ^ d ∈ C)
    (hf : ∀ᵐ t, t ∈ ball 0 ρ → ‖fderiv ℝ f t‖ ≤ ‖d * t ^ (d - 1)‖ * g (x₀ + t ^ d)) :
    IntegrableOn (fun t => ‖fderiv ℝ f t‖ ^ 2) (ball 0 ρ) := by
  refine ⟨((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
  calc ∫⁻ t in ball 0 ρ, ENNReal.ofReal (‖fderiv ℝ f t‖ ^ 2)
    _ ≤ ∫⁻ t in ball (0 : ℂ) ρ, ENNReal.ofReal (‖d * t ^ (d - 1)‖ ^ 2) *
        ENNReal.ofReal (g (x₀ + t ^ d) ^ 2) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hf] with t ht h1
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      gcongr
      exact h1 ht
    _ ≤ d * ∫⁻ x in (x₀ + ·) ⁻¹' C, ENNReal.ofReal (g (x₀ + x) ^ 2) :=
      lintegral_comp_pow_le hd (fun x => ENNReal.ofReal (g (x₀ + x) ^ 2)) measurableSet_ball hρ
    _ < ⊤ := by
      rw [(measurePreserving_add_left volume x₀).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addLeft x₀).measurableEmbedding fun x => ENNReal.ofReal (g x ^ 2)]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC

/-- **Branches** near a singular point are graphs over coverings of a punctured disc. -/
theorem exists_branches (h : IsManyValued K D g a c y y') (hD : IsOpen D)
    (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => a p.1 p.2) W)
    (hc : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c p.1 p.2) W) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ W)
    {x₀ : ℂ} (hx : x₀ ∈ D) {n : ℕ} (hn : ∀ᶠ x in 𝓝[≠] x₀, (range (y x)).ncard = n) :
    ∃ ρ > 0, ∃ (l : ℕ) (d k : Fin l → ℕ) (f : Fin l → ℂ → ℂ),
      InjOn (fun q : Fin l × ℂ => (x₀ + q.2 ^ d q.1, f q.1 q.2)) {q | q.2 ∈ ball 0 ρ \ {0}} ∧
      (∀ᶠ x in 𝓝[≠] x₀, ∀ i, ∃ j, ∃ t ∈ ball (0 : ℂ) ρ, x₀ + t ^ d j = x ∧ f j t = y x i) ∧
      ∀ j, 0 < d j ∧ 0 < k j ∧ ContinuousOn (f j) (ball 0 ρ) ∧
        ContDiffOn ℝ ∞ (f j) (ball 0 ρ \ {0}) ∧
        IntegrableOn (fun t => ‖fderiv ℝ (f j) t‖ ^ 2) (ball 0 ρ) ∧
        (∃ i, f j 0 = y x₀ i) ∧ ∀ t ∈ ball (0 : ℂ) ρ \ {0}, x₀ + t ^ d j ∈ D ∧
          Nat.card {i // y (x₀ + t ^ d j) i = f j t} = k j ∧
          ∀ v w : ℂ, a (x₀ + t ^ d j) (f j t) (d j * t ^ (d j - 1) * v) = d j * t ^ (d j - 1) * w →
            fderiv ℝ (f j) t w = I * fderiv ℝ (f j) t v +
              c (x₀ + t ^ d j) (f j t) (d j * t ^ (d j - 1) * v) := by
  obtain ⟨r, hr, hrD⟩ : ∃ r > 0, ∀ x ∈ ball x₀ r \ {x₀}, x ∈ D ∧ (range (y x)).ncard = n := by
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
      ((hD.eventually_mem hx).and (eventually_nhdsWithin_iff.1 hn))
    exact ⟨r, hr, fun x hx => ⟨(h1 x hx.1).1, (h1 x hx.1).2 hx.2⟩⟩
  have hB : IsOpen (ball x₀ r \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hring : ∀ x ∈ ring 0 r, x₀ + x ∈ ball x₀ r \ {x₀} := fun x hx => by
    simpa [ring, and_comm] using hx
  have hnD : ∀ x ∈ ball x₀ r \ {x₀}, ∀ᶠ x in 𝓝 x, (range (y x)).ncard = n := fun x hx =>
    eventually_of_mem (hB.mem_nhds hx) fun x hx => (hrD x hx).2
  obtain ⟨l, d, f₀, hd, hinj, hsurj⟩ := exists_root_functions (ι := Fin n)
    (S := {p | p.2 ∈ range (y (x₀ + p.1))}) hr fun x hx => by
      obtain ⟨s, hs, -, φ, k, hφ, -, hφy⟩ := h.exists_sheets hD hW ha hc hy
        (hrD _ (hring x hx)).1 (hnD _ (hring x hx))
      have h1 : MapsTo (x₀ + ·) (ball x s) (ball (x₀ + x) s) := fun x' hx' => by simpa using hx'
      refine ⟨ball x s, isOpen_ball, mem_ball_self hs, fun j x' => φ j (x₀ + x'), fun j =>
        (hφ j).continuousOn.comp (by fun_prop) h1, fun x' hx' => ⟨(hφy _ (h1 hx')).1, fun z => ?_⟩⟩
      rw [mem_ofPred, (hφy _ (h1 hx')).2.1, mem_range]
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hpow : ∀ j, ∀ t ∈ ball (0 : ℂ) ρ \ {0}, t ^ d j ∈ ring 0 r := fun j t ht => by
    have h1 := mem_ball_zero_iff.1 ht.1
    refine ⟨norm_pos_iff.2 (pow_ne_zero _ ht.2), ?_⟩
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg t) (h1.le.trans (min_le_right r 1)) (hd j).1.ne').trans_lt
      (h1.trans_le (min_le_left r 1))
  have hu : ∀ j, Continuous fun t : ℂ => x₀ + t ^ d j := fun j => by fun_prop
  have hlim : ∀ j, ∃ z ∈ range (y x₀), Tendsto (f₀ j) (𝓝[≠] 0) (𝓝 z) := fun j => by
    refine exists_tendsto_of_finite (finite_range _) (fun s hs => ?_) ?_
    · obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hs
      have hε' : 0 < min ε ρ := lt_min hε hρ
      exact ⟨ball 0 (min ε ρ) \ {0}, sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hε') _,
        fun t ht => hεs ⟨ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩,
        CauchyTransform.isPreconnected_ball_diff_center 0 hε', (hd j).2.1.mono fun t ht =>
          hpow j t ⟨ball_subset_ball (min_le_right _ _) ht.1, ht.2⟩⟩
    · refine (hasBasis_nhdsSet_thickening (finite_range _).isCompact).tendsto_right_iff.2
        fun ε hε => ?_
      have h0 : Tendsto (fun t : ℂ => x₀ + t ^ d j) (𝓝[≠] 0) (𝓝 x₀) :=
        ((hu j).tendsto' 0 x₀ (by simp [(hd j).1.ne'])).mono_left nhdsWithin_le_nhds
      filter_upwards [h0.eventually (h.eventually_exists_norm_lt hD hx hε),
        sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hρ) {0}] with t h1 ht
      obtain ⟨i, hi : y (x₀ + t ^ d j) i = f₀ j t⟩ := (hd j).2.2 t (hpow j t ht)
      obtain ⟨i', hi'⟩ := h1 i
      exact mem_thickening_iff.2 ⟨_, mem_range_self i', hi ▸ (dist_eq_norm _ _).trans_lt hi'⟩
  choose z hz hlim using hlim
  have hopen : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsheet := fun j t (ht : t ∈ ball (0 : ℂ) ρ \ {0}) => h.exists_sheet hD hW ha hc hy
    (u := fun t => x₀ + t ^ d j) (f := f₀ j) (t := t) (hrD _ (hring _ (hpow j t ht))).1
    (hnD _ (hring _ (hpow j t ht))) (hu j).continuousAt
    (((hd j).2.1.mono (hpow j)).continuousAt (hopen.mem_nhds ht))
    (eventually_of_mem (hopen.mem_nhds ht) fun t ht => (hd j).2.2 t (hpow j t ht))
  set f : Fin l → ℂ → ℂ := fun j => update (f₀ j) 0 (z j)
  have hf0 : ∀ j, ∀ t ≠ 0, f j t = f₀ j t := fun j t ht => update_of_ne ht _ _
  have hf : ∀ j, ∀ t ≠ 0, f j =ᶠ[𝓝 t] f₀ j := fun j t ht => by
    filter_upwards [isOpen_ne.mem_nhds ht] with t ht using hf0 j t ht
  have hderiv : ∀ j t (φ : ℂ → ℂ), t ≠ 0 → (∀ᶠ t in 𝓝 t, f₀ j t = φ (x₀ + t ^ d j)) →
      ContDiffAt ℝ ∞ φ (x₀ + t ^ d j) → ∀ v,
        fderiv ℝ (f j) t v = fderiv ℝ φ (x₀ + t ^ d j) (d j * t ^ (d j - 1) * v) := by
    intro j t φ ht h1 h2 v
    have h3 : HasFDerivAt (fun t => φ (x₀ + t ^ d j)) _ t :=
      (h2.differentiableAt (by simp)).hasFDerivAt.comp t
        ((hasDerivAt_pow (d j) t).const_add x₀).complexToReal_fderiv
    rw [((hf j t ht).trans h1).fderiv_eq, h3.fderiv]
    rfl
  have hρ2 : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ?_, ofReal_ne_zero.2 (half_pos hρ).ne'⟩
    rw [norm_real, Real.norm_of_nonneg (half_pos hρ).le]
    exact half_lt_self hρ
  have hcard : ∀ j, ∃ k, ∀ t ∈ ball (0 : ℂ) ρ \ {0},
      Nat.card {i // y (x₀ + t ^ d j) i = f j t} = k := fun j => by
    refine ⟨_, fun t ht => (CauchyTransform.isPreconnected_ball_diff_center 0 hρ).constant
      (f := fun t => Nat.card {i // y (x₀ + t ^ d j) i = f j t}) (fun t ht => ?_) ht hρ2⟩
    obtain ⟨φ, k, -, h1, -, h2, -⟩ := hsheet j t ht
    refine (continuousAt_const (y := k)).congr ?_ |>.continuousWithinAt
    filter_upwards [h1, (hu j).continuousAt.eventually h2, hf j t ht.2] with t h3 h4 h5
    rw [h5, h3, h4.2]
  choose k hk using hcard
  refine ⟨ρ, hρ, l, d, k, f, fun q hq q' hq' h1 => ?_, ?_, fun j => ⟨(hd j).1, ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, (hz j).imp fun i hi => by rw [hi, ← update_self (f := f₀ j) 0 (z j)],
    fun t ht => ⟨(hrD _ (hring _ (hpow j t ht))).1, hk j t ht, fun v w hvw => ?_⟩⟩⟩
  · simp only [Prod.mk.injEq, add_right_inj, hf0 _ _ hq.2, hf0 _ _ hq'.2] at h1
    exact hinj (hpow _ _ hq) (hpow _ _ hq') (Prod.ext h1.1 h1.2)
  · have h1 : ∀ᶠ x in 𝓝[≠] x₀, ∀ j, x ∈ ball x₀ (ρ ^ d j) := eventually_all.2 fun j =>
      nhdsWithin_le_nhds (ball_mem_nhds x₀ (pow_pos hρ _))
    filter_upwards [h1, sdiff_mem_nhdsWithin_compl (ball_mem_nhds x₀ hr) {x₀}] with x h1 hx i
    obtain ⟨j, t, ht, hti⟩ := hsurj (x - x₀)
      ⟨norm_pos_iff.2 (sub_ne_zero.2 hx.2), by simpa [dist_eq_norm] using hx.1⟩ (y x i) ⟨i, by simp⟩
    have h0 : t ≠ 0 := fun h0 => sub_ne_zero.2 hx.2 (by rw [← ht, h0, zero_pow (hd j).1.ne'])
    refine ⟨j, t, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ (d j) hρ.le ?_), ?_,
      (hf0 j t h0).trans hti⟩
    · rw [← norm_pow, ht, ← dist_eq_norm]
      exact h1 j
    · rw [ht, add_sub_cancel]
  · obtain ⟨i, hi⟩ := (hd j).2.2 _ (hpow j _ hρ2)
    have : Nonempty {i // y (x₀ + ((ρ / 2 : ℝ) : ℂ) ^ d j) i = f j (ρ / 2 : ℝ)} :=
      ⟨i, hi.trans (hf0 j _ hρ2.2).symm⟩
    exact hk j _ hρ2 ▸ Nat.card_pos
  · obtain rfl | h0 := eq_or_ne t 0
    · exact (continuousAt_update_same.2 (hlim j)).continuousWithinAt
    · exact (((hd j).2.1.mono (hpow j)).continuousAt (hopen.mem_nhds ⟨ht, h0⟩)).congr
        (hf j t h0).symm |>.continuousWithinAt
  · obtain ⟨φ, k, -, h1, h2, -⟩ := hsheet j t ht
    exact ((h2.comp t (contDiff_const.add (contDiff_id.pow _)).contDiffAt).congr_of_eventuallyEq
      ((hf j t ht.2).trans h1)).contDiffWithinAt
  · obtain ⟨δ, -, hδ⟩ := h.exists_integral_le
    refine integrableOn_sq_norm_fderiv (x₀ := x₀) (hd j).1.ne'
      ((hδ x₀ r hr).trans_lt ENNReal.ofReal_lt_top) (fun t ht => ?_) ?_
    · obtain rfl | h0 := eq_or_ne t 0
      · simpa [(hd j).1.ne', hr] using hx
      · exact ⟨(hrD _ (hring _ (hpow j t ⟨ht, h0⟩))).1, (hring _ (hpow j t ⟨ht, h0⟩)).1⟩
    have h1 := ((measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_pow (hd j).1.ne')).ae (h.ae_norm_fderiv_le hD hW ha hc hy hB
        (fun x hx => (hrD x hx).1) fun x hx => (hrD x hx).2)
    filter_upwards [h1, compl_mem_ae_iff.2 (measure_singleton 0)] with t h2 h0 ht
    obtain ⟨φ, k', -, h3, h4, h5, -⟩ := hsheet j t ⟨ht, h0⟩
    have h6 : ‖fderiv ℝ φ (x₀ + t ^ d j)‖ ≤ g (x₀ + t ^ d j) :=
      h2 (hring _ (hpow j t ⟨ht, h0⟩)) φ h4.continuousAt (h5.mono fun x hx => hx.1)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans h6)) fun v => ?_
    rw [hderiv j t φ h0 h3 h4]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h6 _).trans_eq ?_
    rw [norm_mul _ v]
    ring
  · obtain ⟨φ, k, -, h1, h2, -, h3⟩ := hsheet j t ht
    have h4 : f j t = φ (x₀ + t ^ d j) := (hf0 j t ht.2).trans h1.self_of_nhds
    rw [hderiv j t φ ht.2 h1 h2, hderiv j t φ ht.2 h1 h2, ← hvw, h4, h3]

end IsManyValued

end EmbeddedContact
