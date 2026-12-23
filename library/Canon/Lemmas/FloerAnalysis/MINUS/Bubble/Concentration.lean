/-
Subsequences whose energy concentrates at finitely many points of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Points of concentration

Of maps of the strip with bounded Dirichlet integral a subsequence has finitely many points at
which every small square eventually carries a given amount of it, while every other point of the
strip has a square that eventually carries less.  The convergence off finitely many points is
recorded for the use in compactness.

## Main definitions

* `FloerAnalysis.squareIntegral f z r`: the Dirichlet integral over the part of a square in the
  strip.
* `FloerAnalysis.IsPuncturedLimit f q B w`: convergence off the finite set `B` of concentration.

## Main results

* `FloerAnalysis.exists_subseq_concentration`: the subsequence and the points.
* `FloerAnalysis.exists_subseq_forall`: diagonal subsequences.
* `FloerAnalysis.IsPuncturedLimit.dirichletIntegral_le_liminf`: lower semicontinuity.
-/

open Filter Set Metric MeasureTheory
open scoped ENNReal Topology

namespace FloerAnalysis

/-- **Diagonal subsequence.**  If along every subsequence each of countably many properties holds
along a further one, and each passes to sequences that eventually run through a subsequence of
one that has it, then one subsequence has all of them. -/
theorem exists_subseq_forall {Q : ℕ → (ℕ → ℕ) → Prop}
    (h : ∀ i φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q i (φ ∘ ψ))
    (hsub : ∀ i φ φ' (χ : ℕ → ℕ), Q i φ → Tendsto χ atTop atTop →
      (∀ᶠ n in atTop, φ' n = φ (χ n)) → Q i φ') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Q i φ := by
  choose ψ hψ hQ using h
  let P : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun i =>
    Nat.rec ⟨id, strictMono_id⟩ (fun j φ => ⟨φ.1 ∘ ψ j φ.1 φ.2, φ.2.comp (hψ j φ.1 φ.2)⟩) i
  have hstep : ∀ j, (P (j + 1)).1 = (P j).1 ∘ ψ j (P j).1 (P j).2 := fun j => rfl
  -- a later sequence runs through an earlier one
  have hfac : ∀ i j, i ≤ j → ∃ χ : ℕ → ℕ, StrictMono χ ∧ (P j).1 = (P i).1 ∘ χ := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ j _ ih =>
      obtain ⟨χ, hχ, hj⟩ := ih
      exact ⟨χ ∘ ψ j (P j).1 (P j).2, hχ.comp (hψ _ _ _), by rw [hstep]; funext n; simp [hj]⟩
  refine ⟨fun n => (P n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun i => ?_⟩
  · rw [hstep]
    exact (P n).2 ((Nat.lt_succ_self n).trans_le (hψ n _ (P n).2).le_apply)
  · choose χ hχ hP using fun n => hfac (i + 1) (max n (i + 1)) (le_max_right _ _)
    refine hsub i ((P i).1 ∘ ψ i (P i).1 (P i).2) _ (fun n => χ n n) (hQ _ _ _)
      (tendsto_atTop_mono (fun n => (hχ n).le_apply) tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have := congrFun (hP n) n
    rw [max_eq_left hn] at this
    simpa [hstep] using this

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Dirichlet integral over the part of the open strip in the closed square of half side `r`
about `z`. -/
noncomputable def squareIntegral (f : ℝ × ℝ → W) (z : ℝ × ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)

/-- A larger square carries more. -/
theorem squareIntegral_mono (f : ℝ × ℝ → W) {z z' : ℝ × ℝ} {r r' : ℝ}
    (h : closedBall z r ⊆ closedBall z' r') : squareIntegral f z r ≤ squareIntegral f z' r' :=
  lintegral_mono_set (inter_subset_inter_right _ h)

/-- The square of a translate carries what the translated square carries. -/
theorem squareIntegral_shift (f : ℝ × ℝ → W) (a : ℝ) (z : ℝ × ℝ) (r : ℝ) :
    squareIntegral (fun w => f (w.1, w.2 + a)) z r = squareIntegral f (z.1, z.2 + a) r := by
  have hd : ∀ w, fderiv ℝ (fun w => f (w.1, w.2 + a)) w = fderiv ℝ f (w + (0, a)) := fun w => by
    rw [← fderiv_comp_add_right (f := f) ((0 : ℝ), a)]
    congr 1
    ext ⟨s, t⟩
    simp
  have hpre : (fun w : ℝ × ℝ => w + (0, a)) ⁻¹'
      (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall (z.1, z.2 + a) r) =
        Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z r := by
    ext w
    simp [Prod.dist_eq, mem_closedBall]
  simp only [squareIntegral, hd]
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  rw [← hpre]
  exact (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
    ((0 : ℝ), a)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
    (fun w => ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)) _

/-- The maps `f n` converge to `w` with first derivatives locally uniformly on the strip without
the finite set `B`, and at each point of `B` every square eventually carries at least `q` of the
Dirichlet integral. -/
structure IsPuncturedLimit (f : ℕ → ℝ × ℝ → W) (q : ℝ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → W) :
    Prop where
  /-- There are finitely many points of concentration. -/
  finite : B.Finite
  /-- They lie on the closed strip. -/
  subset : B ⊆ Icc (0 : ℝ) 1 ×ˢ univ
  /-- Off them the maps converge. -/
  tendsto : TendstoLocallyUniformlyOn f w atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B)
  /-- Off them the derivatives converge. -/
  tendsto_fderiv : TendstoLocallyUniformlyOn
    (fun n => fderivWithin ℝ (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (fderivWithin ℝ w (Icc (0 : ℝ) 1 ×ˢ univ)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B)
  /-- The Dirichlet integral concentrates at them. -/
  concentrates : ∀ z ∈ B, ∀ r > 0,
    ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (f n) z r

/-- Small squares about finitely many points share the Dirichlet integral. -/
theorem exists_sum_squareIntegral_le (s : Finset (ℝ × ℝ)) :
    ∃ r > 0, ∀ f : ℝ × ℝ → W,
      ∑ z ∈ s, squareIntegral f z r ≤ dirichletIntegral f univ := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ (s : Set (ℝ × ℝ)) ×ˢ (s : Set (ℝ × ℝ)),
      p.1 = p.2 ∨ 2 * r < dist p.1 p.2 :=
    ((s.finite_toSet.prod s.finite_toSet).eventually_all).2 fun p _ => by
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ => Or.inl hp
      · have : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * r < dist p.1 p.2 :=
          (Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa using dist_pos.2 hp)
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun r hr => Or.inr hr
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun f => ?_⟩
  simp only [squareIntegral]
  rw [← lintegral_biUnion_finset (fun z hz z' hz' hne => ?_)
    fun z _ => (measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall]
  · exact lintegral_mono_set (iUnion₂_subset fun z _ => inter_subset_left)
  · refine Disjoint.mono inter_subset_right inter_subset_right
      (closedBall_disjoint_closedBall ?_)
    have := (hr (z, z') ⟨hz, hz'⟩).resolve_left hne
    simp only at this
    linarith

/-- **Concentration.**  A subsequence of maps with Dirichlet integrals at most `A` has finitely
many points of concentration of the amount `q`, and every other point of the strip has a square
that eventually carries less than `q`. -/
theorem exists_subseq_concentration {f : ℕ → ℝ × ℝ → W} {A q : ℝ} (hq : 0 < q)
    (hA : ∀ n, dirichletIntegral (f n) univ ≤ ENNReal.ofReal A) :
    ∃ (φ : ℕ → ℕ) (B : Set (ℝ × ℝ)), StrictMono φ ∧ B.Finite ∧ B ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧
      (∀ z ∈ B, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (f (φ n)) z r) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B,
        ∃ r > 0, ∀ᶠ n in atTop, squareIntegral (f (φ n)) z r < ENNReal.ofReal q := by
  classical
  let State : ℕ → Prop := fun k => ∃ (φ : ℕ → ℕ) (s : Finset (ℝ × ℝ)), StrictMono φ ∧ s.card = k ∧
    (∀ z ∈ s, z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
    ∀ z ∈ s, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (f (φ n)) z r
  have hbound : ∀ k, State k → k ≤ ⌈A / q⌉₊ := by
    rintro k ⟨φ, s, hφ, rfl, -, hs⟩
    obtain ⟨r, hr, hsum⟩ := exists_sum_squareIntegral_le (W := W) s
    obtain ⟨n, hn⟩ := ((s.finite_toSet.eventually_all).2 fun z hz => hs z hz r hr).exists
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have h1 : ENNReal.ofReal (s.card * q) ≤ ENNReal.ofReal A := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      exact ((Finset.sum_le_sum fun z hz => hn z hz).trans (hsum _)).trans (hA _)
    have h2 : (s.card : ℝ) * q ≤ A := by
      refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h1
      by_contra hneg
      rw [ENNReal.ofReal_eq_zero.2 (not_le.1 hneg).le, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h1
      have : 0 < (s.card : ℝ) * q := mul_pos (Nat.cast_pos.2 hne.card_pos) hq
      linarith
    exact_mod_cast ((le_div_iff₀ hq).2 h2).trans (Nat.le_ceil _)
  have hm := Nat.findGreatest_spec (P := State) (Nat.zero_le ⌈A / q⌉₊)
    ⟨id, ∅, strictMono_id, rfl, by simp, by simp⟩
  have hmax : ¬ State (Nat.findGreatest State ⌈A / q⌉₊ + 1) := fun hs => by
    have h1 := Nat.le_findGreatest (hbound _ hs) hs
    omega
  obtain ⟨φ, s, hφ, hcard, hsS, hs⟩ := hm
  refine ⟨φ, s, hφ, s.finite_toSet, fun z hz => hsS z hz, hs, fun z hz => ?_⟩
  by_contra hno
  push Not at hno
  -- otherwise `z` is a point of concentration along a further subsequence
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_forall_of_frequently
    fun k : ℕ => hno (1 / ((k : ℝ) + 1)) (by positivity)
  refine hmax ⟨φ ∘ ψ, insert z s, hφ.comp hψ, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simpa using hz.2), hcard]
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [hz.1, hsS p hp]
  · intro p hp r hr
    rcases Finset.mem_insert.1 hp with rfl | hp
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr]
        with k hk
      exact (hψ' k).trans (squareIntegral_mono _ (closedBall_subset_closedBall hk.le))
    · exact hψ.tendsto_atTop.eventually (hs p hp r hr)

/-- The Dirichlet integral is lower semicontinuous along a punctured limit. -/
theorem IsPuncturedLimit.dirichletIntegral_le_liminf [FiniteDimensional ℝ W]
    {f : ℕ → ℝ × ℝ → W} {q : ℝ} {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → W}
    (h : IsPuncturedLimit f q B w) {A : Set ℝ} (hA : MeasurableSet A) :
    dirichletIntegral w A ≤ liminf (fun n => dirichletIntegral (f n) A) atTop := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ (f n)).norm.pow_const 2))
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hA),
    compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ B).trans_eq
      (h.finite.measure_zero (volume.prod volume)) |>.antisymm bot_le)] with z hz hzB
  have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) univ_mem
  have := h.tendsto_fderiv.tendsto_at (show z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B from
    ⟨mem_of_mem_nhds hnhds, hzB⟩)
  simp only [fderivWithin_of_mem_nhds hnhds] at this
  exact (((ENNReal.continuous_ofReal.tendsto _).comp (this.norm.pow 2)).liminf_eq).symm

end FloerAnalysis
