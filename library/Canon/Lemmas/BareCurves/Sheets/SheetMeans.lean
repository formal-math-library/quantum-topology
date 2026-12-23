/-
Functions that label the sheets of one limit of bare maps.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Sheets.Levels
import Canon.Lemmas.BareCurves.Sheets.LocalMean
import Canon.Lemmas.BareCurves.Sheets.MapClusters
import Canon.Lemmas.BareCurves.Sheets.Mass
import Canon.Lemmas.BareCurves.Sheets.Score
import Canon.Lemmas.BareCurves.Sheets.SheetKernel
import Canon.Lemmas.BareCurves.Sheets.Weight
import Canon.Lemmas.BareCurves.Sheets.Window

/-!
# Clusters and sheets

Near a limit of nearly holomorphic maps the points of the domains fall into clusters, which are the
sheets of the limit over a small ball.

## Main results

* `BareCurves.Sheets.exists_weightedAreas`: areas over a part of the target.
* `BareCurves.Sheets.exists_isLabelled`: local means of clusters label the sheets.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **The areas of nearly holomorphic maps** where a weight `κ` is not zero depend continuously on
the map.  They are positive on the sheets of limits. -/
theorem exists_weightedAreas (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {κ : X → ℝ}
    (hκ : Continuous κ) (hκ' : ∀ x, κ x ∈ Icc (0 : ℝ) 1) :
    ∃ ν : ℝ → ∀ u : BareMap (range i), Measure u.carrier, HasLimits σ J ν ∧
      (∀ t v, (ν t v).real univ ≤ 1) ∧ (∀ t v, ∀ᵐ z ∂ν t v, κ (v.toFun z) ≠ 0) ∧
        ∀ t (u : BareMap (range i)) P, (nearly (σ t) (J t) u P).NeBot → ∀ p, ∀ r > 0,
          (∀ x, ‖w x - w (u.toFun p)‖ < r → κ x ≠ 0) → ∀ f : u.carrier → ℝ, Continuous f → 0 ≤ f →
            (∀ z ∈ connectedComponentIn {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p, f z ≠ 0) →
              0 < ∫ z, f z ∂ν t u := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  obtain ⟨ν, hν, hν'⟩ := hμ.exists_weight hκ hκ'
  refine ⟨ν, hν, fun t v => (hν' t v).1, fun t v => (hν' t v).2.1, fun t u P hu p r hr h f hf hf0
    hfz => ?_⟩
  have := hν.1 t u
  rw [integral_pos_iff_support_of_nonneg hf0 (hf.integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  refine (pos_iff_ne_zero.2 fun h1 => ?_).trans_le (measure_mono (s := connectedComponentIn
    {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p) hfz)
  exact (hμ.measure_pos hμ' hw hJ hσ hi hc hu p hr).ne' ((hν' t u).2.2 _ (fun z hz => h _
    (connectedComponentIn_subset {x | ‖w (u.toFun x) - w (u.toFun p)‖ < r} p hz)) h1)

/-- **Local means of clusters** label the sheets of the limit `u` over a small ball round `x₀`, if
the fibre of `u` over `x₀` is totally disconnected. -/
theorem exists_isLabelled (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {t : ℝ}
    {u : BareMap (range i)} {P₀ : Finset u.carrier} (hu : (nearly (σ t) (J t) u P₀).NeBot) {x₀ : X}
    (hx₀ : x₀ ∉ range i) (hfib : IsTotallyDisconnected (u.toFun ⁻¹' {x₀}))
    {Q : Set (u.carrier × u.carrier)} (hQ : IsOpen Q) (hQ' : ∀ p, (p, p) ∈ Q) :
    ∃ a κ : X → ℝ, IsWeight a κ ∧
      (∀ t (u : BareMap (range i)) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun)) ∧
      (∃ c > 0, ∀ x y, |a x - a y| ≤ c * ‖w x - w y‖) ∧
      ∃ (ν : ℝ → ∀ v : BareMap (range i), Measure v.carrier) (n : ℕ)
        (φ : ℝ → ∀ v : BareMap (range i), Fin n → v.carrier → ℝ), HasLimits σ J ν ∧
        IsUnordered σ J φ ∧
        (∃ s > 0, IsLabelled (fun x => ‖w x - w x₀‖) s s u fun k =>
          localMean a κ u (ν t u) (φ t u k)) ∧
        ∀ k p q, localMean a κ u (ν t u) (φ t u k) p ≠ 0 →
          localMean a κ u (ν t u) (φ t u k) q ≠ 0 → (p, q) ∈ Q := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  have hwc : Continuous w := hw.isEmbedding.continuous
  -- the sheets of `u`
  have hJ' (t : ℝ) : IsAlmostComplexStructure (J t) :=
    let ⟨_, hO, h, _⟩ := hJ t
    h t (mem_of_mem_nhds hO)
  obtain ⟨R, hR, hwin⟩ := exists_forall_isWindow hw hJ' hσ hi hc hx₀
  set b : X → ℝ := fun x => ‖w x - w x₀‖ with hb
  have hbc : Continuous b := (hwc.sub continuous_const).norm
  have hb0 (x : X) : 0 ≤ b x := norm_nonneg _
  have hgc : Continuous fun p => b (u.toFun p) := hbc.comp u.continuous_toFun
  have hfib' : {p | b (u.toFun p) = 0} = u.toFun ⁻¹' {x₀} := by
    ext p
    simp [hb, sub_eq_zero, hw.isEmbedding.injective.eq_iff]
  obtain ⟨a₀, b₀, ρ, hρ, hρa, hab, hba, hbR, hQs, hs⟩ :=
    exists_levels hgc (fun p => hb0 _) (hfib' ▸ hfib) hQ hQ' hR
  have hab' : 0 < b₀ - a₀ := sub_pos.2 hab
  replace hwin := hwin a₀ b₀ hab hbR
  set a : X → ℝ := fun x => 4 * (b x - a₀) / (b₀ - a₀) with ha
  have ha4 {x : X} : a x < 4 ↔ b x < b₀ := by
    simp only [ha, div_lt_iff₀ hab']
    constructor <;> intro h <;> linarith
  have ha0 {x : X} : a x < 0 ↔ b x < a₀ := by
    simp only [ha, div_lt_iff₀ hab']
    constructor <;> intro h <;> linarith
  have ha2 {x : X} (hx : b x ≤ ρ) : a x ≤ -2 := by
    simp only [ha, div_le_iff₀ hab']
    linarith
  -- the weight of the poles
  set κ : X → ℝ := fun x => max 0 (1 - b x / ρ) with hκ
  have hκ0 {x : X} : κ x ≠ 0 ↔ b x < ρ := by
    rw [hκ, ne_comm, ← (le_max_left _ _).lt_iff_ne, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos,
      div_lt_one hρ]
  have hw' : IsWeight a κ := by
    refine ⟨by fun_prop, by fun_prop, fun x => ⟨le_max_left _ _, max_le zero_le_one ?_⟩, fun x hx =>
      ha2 (hκ0.1 hx).le⟩
    linarith [div_nonneg (hb0 x) hρ.le]
  obtain ⟨ν, hν, hν1, hνκ, hpos⟩ :=
    exists_weightedAreas hw hJ hσ hσ' hi hc hw'.continuous hw'.mem_Icc
  have hfin := hν.1
  replace hpos {p : u.carrier} {r : ℝ} := hpos t u P₀ hu p r
  -- a function that tells the sheets apart
  have hA := hwin t u P₀ hu
  set Z : Set u.carrier := {p | b (u.toFun p) ≤ ρ}
  set e : u.carrier → Set u.carrier := connectedComponentIn {p | b (u.toFun p) < b₀}
  obtain ⟨φ₀, hφ₀, hφ₀', hH⟩ := exists_kernel_eq (κ := κ) hA
    (isClosed_le hgc continuous_const : IsClosed Z) (fun p hp => (ha2 hp).trans_lt (by norm_num))
    (fun p hp => not_not.1 fun h => hp (hκ0.1 h).le) <| by
      simp only [ha4, ha0]
      exact fun y hy z hz => hs y z hy hz
  simp only [ha4] at hH
  set H : u.carrier → u.carrier → ℝ := kernel a κ φ₀ u
  have hHc : Continuous fun x : u.carrier × u.carrier => H x.1 x.2 :=
    hw'.continuous_kernel hφ₀.continuous u
  have hZb {p : u.carrier} (hp : b (u.toFun p) ≤ ρ) : b (u.toFun p) < b₀ := by linarith
  have hee {y z : u.carrier} (hy : y ∈ Z) : e y = e z ↔ z ∈ e y := by
    refine ⟨fun h => ?_, fun h => connectedComponentIn_eq h⟩
    have h1 : y ∈ e z := h ▸ mem_connectedComponentIn (hZb hy)
    rw [h]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h1⟩)
  have hHpos {y : u.carrier} (hy : b (u.toFun y) < ρ) : 0 < ∫ z, H y z ∂ν t u := by
    have h1 {x : X} (hx : ‖w x - w (u.toFun y)‖ < ρ - b (u.toFun y)) : b x < ρ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (w (u.toFun y)) _).trans_lt (lt_sub_iff_add_lt.1 hx)
    refine hpos (sub_pos.2 hy) (fun x hx => hκ0.2 (h1 hx)) _ (hHc.comp (.prodMk_right y))
      (fun z => ?_) fun z hz => ?_
    · by_cases h3 : z ∈ e y
      · exact ((hH y hy.le z).1 h3).symm ▸ (hw'.mem_Icc _).1
      · exact ((hH y hy.le z).2 h3).ge
    · rw [(hH y hy.le z).1 (connectedComponentIn_mono y (fun x hx => hZb (h1 hx).le) hz)]
      exact hκ0.2 (h1 (connectedComponentIn_subset {x | ‖w (u.toFun x) - w (u.toFun y)‖ < _} y hz))
  obtain ⟨θ, hθ, c, hc0, hscore⟩ := exists_score (ν := ν t u) hHc
    (fun y => hw'.mem_Icc (u.toFun y)) (e := e) (Z := Z)
    (K := {p | b (u.toFun p) ≤ ρ / 2}) (fun y hy z h => (hH y hy z).1 ((hee hy).1 h))
    (fun y hy z h => (hH y hy z).2 fun h1 => h ((hee hy).2 h1))
    ((hνκ t u).mono fun y hy => (hκ0.1 hy).le) ((hνκ t u).mono fun y hy => hHpos (hκ0.1 hy))
    (isClosed_le hgc continuous_const).isCompact
    (fun p (hp : _ ≤ _) => hp.trans (half_le_self hρ.le))
    fun p (hp : _ ≤ _) => hHpos (hp.trans_lt (half_lt_self hρ))
  -- the clusters
  obtain ⟨n, φ, hφ, hφ1⟩ := exists_isUnordered hν hν1 (isStable_kernel hw' hwin hφ₀ hφ₀') hc0 hθ
  obtain ⟨hsc, hsc'⟩ := hscore n n.cast_nonneg
  obtain ⟨hφ2, hφ3⟩ := hφ1 t u
  -- the local means
  have hC := isStable_cutoff hw' hwin
  set C : u.carrier → u.carrier → ℝ := kernel a κ (fun _ => cutoff) u with hC_def
  have hC1 (p y : u.carrier) : C p y = κ (u.toFun y) * closeness (a ∘ u.toFun) y p := if_pos hA
  have hC0 {p y : u.carrier} (h : C p y ≠ 0) : y ∈ Z ∧ p ∈ e y := by
    rw [hC1] at h
    have h1 : b (u.toFun y) ≤ ρ := (hκ0.1 (left_ne_zero_of_mul h)).le
    exact ⟨h1, connectedComponentIn_mono y (fun x hx => ha4.1 (hx.trans (by norm_num)))
      (mem_connectedComponentIn_of_closeness_ne_zero hA ((ha2 h1).trans_lt (by norm_num))
        (right_ne_zero_of_mul h))⟩
  have hCp (p : u.carrier) : Continuous (C p) := (hC.continuous t u).comp (.prodMk_right p)
  have hM {p : u.carrier} (hp : b (u.toFun p) = 0) : 0 < ∫ y, C p y ∂ν t u := by
    have h1 : C p p ≠ 0 := by
      rw [hC1, closeness_self hA ((ha2 (hp.trans_le hρ.le)).trans_lt (by norm_num)), mul_one]
      exact hκ0.2 (hp.trans_lt hρ)
    obtain ⟨r, ⟨h2, hrρ⟩, hr⟩ := ((((eventually_notMem_connectedComponentIn hgc (fun p => hb0 _)
      (hfib' ▸ hfib) (Q := {x | x.1 ≠ p ∨ C p x.2 ≠ 0}) ((isOpen_ne.preimage continuous_fst).union
        (isOpen_ne.preimage ((hCp p).comp continuous_snd))) fun y => (ne_or_eq y p).imp_right
          fun h => by rwa [h]).and (eventually_le_nhds hρ)).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have h3 : w (u.toFun p) = w x₀ := sub_eq_zero.1 (norm_eq_zero.1 hp)
    refine hpos (p := p) hr (fun x hx => hκ0.2 ?_) _ (hCp p) (fun y => ?_) fun y hy h => ?_
    · exact (h3 ▸ hx).trans_le hrρ
    · exact (hC1 p y).symm ▸ mul_nonneg (hw'.mem_Icc _).1 closeness_nonneg
    · rw [h3] at hy
      exact h2 (p, y) (by simp [h]) hy
  obtain ⟨s, hs0, hsρ, hMs⟩ : ∃ s > 0, s ≤ ρ / 2 ∧ ∀ p, b (u.toFun p) ≤ s →
      3 * s < ∫ y, C p y ∂ν t u := by
    have hMc : Continuous fun p => ∫ y, C p y ∂ν t u := by
      simpa using continuous_parametric_integral_of_continuous (μ := ν t u) (hC.continuous t u)
        isCompact_univ
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set u.carrier), b (u.toFun p) ≤ s →
        3 * s < ∫ y, C p y ∂ν t u := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
      rcases (hb0 (u.toFun p)).lt_or_eq with h1 | h1
      · filter_upwards [(isOpen_lt continuous_fst (hgc.comp continuous_snd)).mem_nhds
          (show (0, p).1 < b (u.toFun (0, p).2) from h1)] with z hz hz'
        exact (hz'.not_gt hz).elim
      · filter_upwards [(isOpen_lt (continuous_const.mul continuous_fst)
          (hMc.comp continuous_snd)).mem_nhds
            (show 3 * (0, p).1 < ∫ y, C (0, p).2 y ∂ν t u by simpa using hM h1.symm)] with z hz _
        exact hz
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((h1.and (eventually_le_nhds (half_pos hρ))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨s, h3, h2, fun p => h1 p (mem_univ p)⟩
  refine ⟨a, κ, hw', hwin, ⟨4 / (b₀ - a₀), by positivity, fun x y => ?_⟩, ν, n, φ, hν, hφ,
    ⟨s, hs0, fun p hp => ?_⟩, fun k p q hp hq => ?_⟩
  · have h1 : a x - a y = 4 / (b₀ - a₀) * (b x - b y) := by
      simp only [ha]
      ring
    have h2 := abs_norm_sub_norm_le (w x - w x₀) (w y - w x₀)
    rw [sub_sub_sub_cancel_right] at h2
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · have hp' : b (u.toFun p) ≤ ρ / 2 := le_trans hp hsρ
    obtain ⟨k, hk⟩ := hφ3 p (hsc p hp')
    have h1 (k' : Fin n) (y : u.carrier) : C p y * φ t u k' y = if k' = k then C p y else 0 := by
      by_cases h2 : C p y = 0
      · simp [h2]
      · obtain ⟨hy, hpy⟩ := hC0 h2
        have h3 : e y = e p := connectedComponentIn_eq hpy
        have h4 (z : u.carrier) : H y z = H p z := by
          have h5 := hH y hy z
          have h6 := hH p (hp'.trans (half_le_self hρ.le)) z
          by_cases h7 : z ∈ e y
          · exact (h5.1 h7).trans (h6.1 (show z ∈ e p from h3 ▸ h7)).symm
          · exact (h5.2 h7).trans (h6.2 (show z ∉ e p from h3 ▸ h7)).symm
        rw [congrFun (hk y h4) k', Pi.single_apply, mul_ite, mul_one, mul_zero]
    refine ⟨k, ?_, fun k' hk' => ?_⟩
    · simpa only [localMean, ← hC_def, h1, if_pos] using hMs p hp
    · simpa only [localMean, ← hC_def, h1, if_neg hk', integral_zero] using hs0
  · have h1 {p : u.carrier} (hp : localMean a κ u (ν t u) (φ t u k) p ≠ 0) :
        ∃ y ∈ Z, p ∈ e y ∧ φ t u k y ≠ 0 := by
      by_contra! h
      refine hp (integral_eq_zero_of_ae (.of_forall fun y => ?_))
      by_contra h2
      obtain ⟨hy, hpy⟩ := hC0 (left_ne_zero_of_mul h2)
      exact right_ne_zero_of_mul h2 (h y hy hpy)
    obtain ⟨y, hy, hpy, hy'⟩ := h1 hp
    obtain ⟨z, hz, hqz, hz'⟩ := h1 hq
    obtain ⟨h2, h3⟩ := hφ2 k y z hy' hz'
    have h4 : e p = e z := (connectedComponentIn_eq hpy).symm.trans (hsc' y hy h2 z hz h3)
    exact hQs p q (h4 ▸ hqz)

end BareCurves.Sheets
