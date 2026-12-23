/-
Contact forms flattened near closed orbits have the same short Reeb orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Flat.SmallSolutions
import Canon.Lemmas.EmbeddedContact.Flat.Trajectories

/-!
# Flattening keeps the short Reeb orbits

Let a contact form with nondegenerate Reeb dynamics be flattened near finitely many closed Reeb
orbits, among which are all those of period less than `L`.  If the flattening takes place close
enough to them, then the new form has the same Reeb orbits of period less than `L`.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_eq_axis`: short orbits that come close to the axis of a
  contact tube are the axis, if there are no small periodic solutions.
* `EmbeddedContact.Flat.IsContactTube.eventually_eq_axis`: short orbits of the new form that come
  close to one of the given orbits are that orbit.
* `EmbeddedContact.Flat.isReebOrbit_iff_of_forall`: then the short orbits are the same.
* `EmbeddedContact.Flat.eventually_isReebOrbit_iff`: the short orbits are the same.
-/

open Complex Filter Topology Set Manifold3
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A Reeb trajectory shifted in time is a Reeb trajectory. -/
theorem isReebTrajectory_comp_add {γ : ℝ → M} (hγ : IsReebTrajectory α γ) (s : ℝ) :
    IsReebTrajectory α fun t => γ (t + s) := by
  have h1 (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => γ (t + s)) t _ :=
    (hγ.1 (t + s)).hasMFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).add_const s).hasMFDerivAt
  refine ⟨fun t => (h1 t).mdifferentiableAt, fun t => ?_⟩
  rw [(h1 t).mfderiv]
  exact hγ.2 (t + s)

/-- Two Reeb trajectories of a contact form that meet at one time are equal. -/
theorem reebTrajectory_eq [T2Space M] (hα : IsContactForm o α) {γ γ' : ℝ → M}
    (hγ : IsReebTrajectory α γ) (hγ' : IsReebTrajectory α γ') {t : ℝ} (h : γ t = γ' t) : γ = γ' :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless ((Reeb.contMDiff_reebField hα).of_le (by simp))
    (Reeb.isMIntegralCurve_field hα hγ) (Reeb.isMIntegralCurve_field hα hγ') h

/-- A short orbit that comes close to the axis of a contact tube runs on the axis, if the equation
`z' = i ∇H(t, z)` has no small periodic solutions. -/
theorem IsContactTube.exists_eq_axis [T2Space M] (hα : IsContactForm o α) {T ρ : ℝ} (hT : 0 < T)
    {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ} (h : IsContactTube α T ρ Ψ H) {K r : ℝ} (hr : r ≤ ρ)
    (hK0 : 0 ≤ K)
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → ‖gradient (fun w => H (p.1, w)) p.2‖ ≤ K * ‖p.2‖)
    (hc : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r →
      1 / 2 ≤ 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) {L : ℝ} {N : ℕ}
    (hN : 2 * L ≤ N * T) {γ : ℝ → M} {T' : ℝ} (hγ : IsReebOrbit α γ T') (hT' : T' < L) {u : ℝ}
    {p : ℝ × ℂ} (hup : γ u = Ψ p) (hp : ‖p.2‖ * Real.exp (K * ((N + 2) * T)) < r)
    (hz0 : ∀ z : ℝ → ℂ, (∀ t ∈ Icc 0 (N * T),
        HasDerivWithinAt z (I * gradient (fun w => H (t, w)) (z t)) (Icc 0 (N * T)) t) →
      (∀ t ∈ Icc 0 (N * T), ‖z t‖ ≤ ‖p.2‖ * Real.exp (K * ((N + 2) * T))) →
      ∀ k : ℕ, 0 < k → k ≤ N → z (k * T) = z 0 → z 0 = 0) :
    ∃ s, ∀ t, γ t = Ψ (t + s, 0) := by
  set b : ℝ := (N + 2) * T
  have hb : 0 < b := by positivity
  have hpρ : ‖p.2‖ < ρ := ((le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by positivity))).trans_lt hp).trans_le hr
  obtain ⟨s, hs, hsp⟩ := h.exists_mem_Ioc hT hpρ
  obtain ⟨z, σ, hσ, hz⟩ := h.exists_solution hα hr hK0 hb hK hc hγ.2.1 (p := (s, p.2))
    (hup.trans hsp.symm) hp
  have hz' (t : ℝ) (ht : t ∈ Icc 0 (N * T)) := hz t <| by
    rw [abs_lt]
    constructor <;> simp only [b] <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have h0 := hz' 0 ⟨le_rfl, by positivity⟩
  -- the time of return
  set t := σ.symm (σ 0 + T') with ht
  have ht0 : 0 < t := σ.lt_symm_apply.2 (lt_add_of_pos_right _ hγ.1)
  have htN : t ≤ N * T := by
    have := hσ 0 t ht0.le
    rw [ht, σ.apply_symm_apply, ← ht] at this
    linarith
  have hret : Ψ (0, z 0) = Ψ (t, z t) := by
    rw [← h0.2.2, ← (hz' t ⟨ht0.le, htN⟩).2.2, ht, σ.apply_symm_apply, hγ.2.2.1]
  have hzρ (t : ℝ) (ht : t ∈ Icc 0 (N * T)) : ‖z t‖ < ρ := ((hz' t ht).1.trans_lt hp).trans_le hr
  obtain ⟨h1, k, hk⟩ := (h.eq_iff _ _ (hzρ 0 ⟨le_rfl, by positivity⟩)
    (hzρ t ⟨ht0.le, htN⟩)).1 hret
  change t = 0 + k * T at hk
  rw [zero_add] at hk
  have hk0 : 0 < k := by
    rw [hk] at ht0
    exact_mod_cast pos_of_mul_pos_left ht0 hT.le
  lift k to ℕ using hk0.le
  rw [Int.cast_natCast] at hk
  have h2 := hz0 z (fun t ht => (hz' t ht).2.1.hasDerivWithinAt) (fun t ht => (hz' t ht).1) k
    (by exact_mod_cast hk0)
    (by rw [hk] at htN; exact_mod_cast le_of_mul_le_mul_right htN hT) (by rw [← hk]; exact h1.symm)
  refine ⟨-σ 0, congrFun (reebTrajectory_eq hα hγ.2.1
    (isReebTrajectory_comp_add h.isReebTrajectory _) (t := σ 0) ?_)⟩
  rw [h0.2.2, h2, add_neg_cancel]

/-- A short orbit of a flattened form that comes close to the axis of a contact tube runs on the
axis. -/
theorem IsContactTube.eventually_eq_axis [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {T ρ : ℝ} (hT : 0 < T) {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (L : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ α', IsContactForm o α' → IsContactTube α' T ρ Ψ (flattened δ H) →
      ∀ γ T', IsReebOrbit α' γ T' → T' < L → ∀ u p, γ u = Ψ p → ‖p.2‖ ≤ 2 * δ →
        ∃ s, ∀ t, γ t = Ψ (t + s, 0) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_linearFlow h.contDiff
  obtain ⟨K, hK0, -, hK⟩ := exists_bounds hT h.contDiff h.periodic h.apply_zero h.fderiv_zero
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * L / T)
  rw [div_le_iff₀ hT] at hN
  obtain ⟨r, ⟨⟨hr1, hrρ⟩, hrK⟩, hr⟩ : ∃ r : ℝ, ((r < 1 ∧ r < ρ) ∧ K * r ^ 2 < 1 / 4) ∧
      r ∈ Ioi 0 := by
    have h1 : Tendsto (fun x : ℝ => K * x ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun x : ℝ => K * x ^ 2).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact ((((eventually_lt_nhds one_pos).and (eventually_lt_nhds h.radius_pos)).filter_mono
      nhdsWithin_le_nhds).and (h1.eventually_lt_const (by norm_num))).and
        self_mem_nhdsWithin |>.exists
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ * Real.exp (K * ((N + 2) * T)) < r :=
    (((by fun_prop : Continuous fun δ : ℝ => 2 * δ * Real.exp (K * ((N + 2) * T))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hr
  filter_upwards [hsmall, self_mem_nhdsWithin, eventually_eq_zero_of_periodic hT h.contDiff
    h.periodic h.apply_zero h.fderiv_zero hΦ0 hΦ (fun k hk v hv =>
      h.eq_zero_of_isNondegenerateReeb hα hn hT hΦ0 hΦ hk hv) N
        (2 * Real.exp (K * ((N + 2) * T)))] with δ hδ hδ0 hz0 α' hα' h' γ T' hγ hT' u p hup hp
  replace hK (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ r) := hK δ hδ0 p.1 p.2 (hp.trans hr1.le)
  refine h'.exists_eq_axis hα' hT hrρ.le hK0.le (fun p hp => (hK p hp).2.1) (fun p hp => ?_) hN hγ
    hT' hup ((by gcongr : _ ≤ 2 * δ * Real.exp (K * ((N + 2) * T))).trans_lt hδ)
    fun z hz hz' => hz0 z hz ((hz' 0 ⟨le_rfl, by positivity⟩).trans ?_)
  · obtain ⟨h1, h2, -⟩ := hK p hp
    have h3 : K * ‖p.2‖ ^ 2 ≤ K * r ^ 2 := by gcongr
    have h4 := (abs_real_inner_le_norm p.2 _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg p.2))
    have h5 := neg_abs_le ⟪p.2, gradient (fun w => flattened δ H (p.1, w)) p.2⟫
    have h6 := le_abs_self (flattened δ H p)
    linarith
  · rw [mul_right_comm]
    gcongr

/-- **The short Reeb orbits are the same** for contact forms which differ only near closed orbits,
if the short orbits of the new form that come close to them are these orbits. -/
theorem isReebOrbit_iff_of_forall [T2Space M]
    {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) {L r : ℝ} {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
    {H K : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i) (h : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (h' : ∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (K i)) (hr : ∀ i, r < ρ i)
    (heq : ∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ r}) → α' x = α x)
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0))
    (hax : ∀ i γ T', IsReebOrbit α' γ T' → T' < L → ∀ u p, γ u = Ψ i p → ‖p.2‖ ≤ r →
      ∃ s, ∀ t, γ t = Ψ i (t + s, 0)) {γ : ℝ → M} {T' : ℝ} (hT' : T' < L) :
    IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T' := by
  refine ⟨fun hγ => ?_, fun hγ => ?_⟩
  · by_cases hmeet : ∃ i u p, γ u = Ψ i p ∧ ‖p.2‖ ≤ r
    · obtain ⟨i, u, p, hu, hp⟩ := hmeet
      obtain ⟨s, hs⟩ := hax i γ T' hγ hT' u p hu hp
      refine ⟨hγ.1, ?_, hγ.2.2⟩
      rw [funext hs]
      exact isReebTrajectory_comp_add (h i).isReebTrajectory s
    · refine ⟨hγ.1, ⟨hγ.2.1.1, fun t => ?_⟩, hγ.2.2⟩
      have h1 : ∀ᶠ x in 𝓝 (γ t), α' x = α x := by
        have h2 (i : ι) : ∀ᶠ x in 𝓝 (γ t), x ∉ Ψ i '' {p | ‖p.2‖ ≤ r} :=
          ((h i).isClosed_image (hT i) (hr i)).isOpen_compl.mem_nhds fun ⟨p, hp, hpt⟩ =>
            hmeet ⟨i, t, p, hpt.symm, hp⟩
        filter_upwards [eventually_all.2 h2] with x hx using heq x hx
      have h3 := hγ.2.1.2 t
      refine ⟨?_, fun w => ?_⟩
      · rw [← h1.self_of_nhds]
        exact h3.1
      · rw [← Manifold.extDeriv_congr_of_eventuallyEq h1]
        exact h3.2 w
  · obtain ⟨i, hi⟩ := hL γ T' hγ hT'
    obtain ⟨s, hs⟩ : γ 0 ∈ range fun t => Ψ i (t, 0) := hi ▸ mem_range_self 0
    refine ⟨hγ.1, ?_, hγ.2.2⟩
    rw [reebTrajectory_eq hα hγ.2.1 (isReebTrajectory_comp_add (h i).isReebTrajectory s) (t := 0)
      (by simpa using hs.symm)]
    exact isReebTrajectory_comp_add (h' i).isReebTrajectory s

/-- **Flattening keeps the short Reeb orbits.** -/
theorem eventually_isReebOrbit_iff [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {L : ℝ} {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}
    {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i) (h : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hL : ∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ α', IsContactForm o α' →
      (∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (flattened δ (H i))) →
      (∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}) → α' x = α x) →
      ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  have hsmall (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < ρ i :=
    (((by fun_prop : Continuous fun δ : ℝ => 2 * δ).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (h i).radius_pos
  filter_upwards [eventually_all.2 fun i => (h i).eventually_eq_axis hα hn (hT i) L,
    eventually_all.2 hsmall] with δ hδ hδρ α' hα' h' heq γ T' hT'
  exact isReebOrbit_iff_of_forall hα hT h h' hδρ heq hL (fun i => hδ i α' hα' (h' i)) hT'

end EmbeddedContact.Flat
