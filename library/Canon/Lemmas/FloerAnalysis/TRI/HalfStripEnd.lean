/-
A map of a half strip with finite energy and controlled gradient converges at the end.
-/
import Canon.Lemmas.FloerAnalysis.CPT.GradientBound
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# The end of a half strip of finite energy

Let a map of a half strip `σ t ≥ R` (`σ = ±1`) into a normed space have bounded gradient, whose
norm is uniformly Lipschitz at a small scale, and finite Dirichlet integral, and let its edges lie
in two compact sets with finitely many common points.  Then it converges, uniformly in `s`, to one
of these points as `σ t → ∞`: the energy of the tails tends to zero, so the gradient does, so the
slices are short and stay near one common point.

## Main results

* `FloerAnalysis.exists_forall_gradient_le`: the gradient tends to zero.
* `FloerAnalysis.exists_tendsto_end_of_finite_energy`: the limit.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace FloerAnalysis

/-- The times beyond `T` in the direction `σ`. -/
def halfLine (σ T : ℝ) : Set ℝ :=
  {x | T ≤ σ * x}

/-- A half line is measurable. -/
theorem measurableSet_halfLine (σ T : ℝ) : MeasurableSet (halfLine σ T) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet

/-- A half line is convex. -/
theorem convex_halfLine (σ T : ℝ) : Convex ℝ (halfLine σ T) :=
  (convex_Ici T).linear_preimage (LinearMap.mul ℝ ℝ σ)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × ℝ → W} {R M K δ σ : ℝ}

/-- The energy beyond a time tends to zero when it is finite. -/
theorem exists_dirichletIntegral_tail_lt (hfin : dirichletIntegral f (halfLine σ R) ≠ ⊤) {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ T, R ≤ T ∧ dirichletIntegral f (halfLine σ T) < η := by
  set μ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).withDensity
    fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  have hmeas : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ A) :=
    fun A hA => measurableSet_Ioo.prod hA
  have hμ : ∀ A : Set ℝ, MeasurableSet A → μ (Ioo (0 : ℝ) 1 ×ˢ A) = dirichletIntegral f A :=
    fun A hA => withDensity_apply _ (hmeas A hA)
  have hanti : Antitone fun n : ℕ => Ioo (0 : ℝ) 1 ×ˢ halfLine σ (R + n) := fun m n h =>
    prod_mono subset_rfl (fun x (hx : R + n ≤ σ * x) => by
      have : (m : ℝ) ≤ n := Nat.cast_le.2 h
      show R + m ≤ σ * x
      linarith)
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hmeas _ (measurableSet_halfLine σ _)).nullMeasurableSet) hanti
    ⟨0, by rw [hμ _ (measurableSet_halfLine σ _)]; simpa using hfin⟩
  have he : (⋂ n : ℕ, Ioo (0 : ℝ) 1 ×ˢ halfLine σ (R + n)) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (σ * z.2 - R)
    have := (mem_iInter.1 hz n).2
    simp only [halfLine, mem_ofPred_eq] at this
    linarith
  rw [he, measure_empty] at h
  obtain ⟨n, hn⟩ := ((tendsto_order.1 h).2 η hη).exists
  exact ⟨R + n, by linarith [Nat.cast_nonneg (α := ℝ) n],
    hμ (halfLine σ (R + n)) (measurableSet_halfLine σ _) ▸ hn⟩

/-- With finite energy, bounded gradient and uniformly Lipschitz norm of the gradient, the
gradient tends to zero at the end. -/
theorem exists_forall_gradient_le (hσ : σ = 1 ∨ σ = -1)
    (hcont : ContinuousOn (fun z => ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖)
      (Icc (0 : ℝ) 1 ×ˢ halfLine σ R))
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    (hδ : 0 < δ) (hlip : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z δ,
      |‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) w‖ -
        ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖| ≤ K * dist w z)
    (hfin : dirichletIntegral f (halfLine σ R) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ T, R ≤ T ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ T,
      ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ η := by
  set δ' := min δ 1
  set G := max M 0
  set K' := max K 0
  set c := η ^ 4 * δ' ^ 2 / (4 * (2 * K' + G + 1) ^ 2) with hc
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hc0 : 0 < c := by positivity
  obtain ⟨T, hRT, hT⟩ := exists_dirichletIntegral_tail_lt hfin (ENNReal.ofReal_pos.2 hc0)
  refine ⟨T + 1, by linarith, fun z hz => ?_⟩
  have hz2 : T + 1 ≤ σ * z.2 := hz.2
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set ρ : ℝ × ℝ → ℝ := fun w => ‖fderivWithin ℝ f S w‖
  have hball : ∀ w ∈ closedBall z (1 : ℝ), T ≤ σ * w.2 := fun w hw => by
    have h := abs_le.1 ((le_max_right _ _).trans (Prod.dist_eq.symm.trans_le hw))
    rcases hσ with rfl | rfl <;> linarith [h.1, h.2]
  have hρ : ContinuousOn ρ (S ∩ closedBall z 1) :=
    hcont.mono fun w hw => ⟨hw.1.1, hRT.trans (hball w hw.2)⟩
  have hzR : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R := ⟨hz.1, show R ≤ σ * z.2 by linarith⟩
  have key := pow_four_le_energy hasInnerDiscs_strip (isClosed_Icc.prod isClosed_univ)
    (fun w _ => norm_nonneg _) hδ' (min_le_right _ _) (le_max_right K 0) (le_max_right M 0)
    ⟨hz.1, mem_univ _⟩ hρ ((hb z hzR).trans (le_max_left _ _))
    fun w hw => (hlip z hzR w ⟨hw.1, closedBall_subset_closedBall (min_le_left _ _) hw.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hE : ∫ w in S ∩ closedBall z 1, ρ w ^ 2 ≤ c := by
    rw [setIntegral_sq_norm_fderivWithin_strip f hρ]
    refine ENNReal.toReal_le_of_le_ofReal hc0.le ((lintegral_mono_set ?_).trans hT.le)
    exact fun w hw => ⟨hw.1.1, hball w hw.2⟩
  by_contra hbig
  have h1 : η ^ 4 < ρ z ^ 4 := pow_lt_pow_left₀ (not_le.1 hbig) hη.le (by norm_num)
  have h2 : 4 * (2 * K' + G + 1) ^ 2 * c = η ^ 4 * δ' ^ 2 := by
    rw [hc, mul_div_cancel₀ _ (by positivity)]
  have h3 := mul_lt_mul_of_pos_right h1 (pow_pos hδ' 2)
  have h4 := key.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  linarith

/-- **The end of a half strip of finite energy.** -/
theorem exists_tendsto_end_of_finite_energy (hσ : σ = 1 ∨ σ = -1) {A B : Set W} (hA : IsCompact A) (hB : IsClosed B)
    (hAB : (A ∩ B).Finite) (hf : DifferentiableOn ℝ f (Icc (0 : ℝ) 1 ×ˢ {x | R < σ * x}))
    (hcont : ContinuousOn (fun z => ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖)
      (Icc (0 : ℝ) 1 ×ˢ halfLine σ R))
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M)
    (hδ : 0 < δ) (hlip : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z δ,
      |‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) w‖ -
        ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖| ≤ K * dist w z)
    (hfin : dirichletIntegral f (halfLine σ R) ≠ ⊤)
    (h0 : ∀ t, R < σ * t → f (0, t) ∈ A) (h1 : ∀ t, R < σ * t → f (1, t) ∈ B) :
    ∃ q ∈ A ∩ B, ∀ ε > 0, ∃ T, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ T, dist (f z) q < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  -- slices far out are near a common point
  have hslice : ∀ ε > 0, ∃ T, R < T ∧ ∀ t, T ≤ σ * t →
      ∃ q ∈ A ∩ B, ∀ s ∈ Icc (0 : ℝ) 1, dist (f (s, t)) q < ε := by
    intro ε hε
    obtain ⟨ε', hε', hnear⟩ := exists_near_inter hA hB hε
    obtain ⟨T, hRT, hT⟩ := exists_forall_gradient_le hσ hcont hb hδ hlip hfin hε'
    refine ⟨T + 1, by linarith, fun t ht => ?_⟩
    set C := (fun s : ℝ => f (s, t)) '' Icc (0 : ℝ) 1
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ (T + 1) :=
      fun s hs => ⟨hs, ht⟩
    have hsub : Icc (0 : ℝ) 1 ×ˢ halfLine σ (T + 1) ⊆ Icc (0 : ℝ) 1 ×ˢ {x | R < σ * x} :=
      prod_mono subset_rfl fun x (hx : T + 1 ≤ σ * x) => show R < σ * x by linarith
    have hd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ (T + 1), HasFDerivWithinAt f (fderivWithin ℝ f S z)
        (Icc (0 : ℝ) 1 ×ˢ halfLine σ (T + 1)) z := fun z hz => by
      have hn : Icc (0 : ℝ) 1 ×ˢ {x | R < σ * x} ∈ 𝓝[S] z := by
        refine mem_of_superset (inter_mem_nhdsWithin S
          (((isOpen_lt continuous_const (continuous_const.mul continuous_id)).preimage
            continuous_snd).mem_nhds (hsub hz).2)) ?_
        exact fun w hw => ⟨hw.1.1, hw.2⟩
      exact ((hf z (hsub hz)).mono_of_mem_nhdsWithin hn).hasFDerivWithinAt.mono
        (prod_mono subset_rfl (subset_univ _))
    have hdist : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
      rw [dist_eq_norm]
      refine (((convex_Icc _ _).prod (convex_halfLine _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
        (fun z hz => hT z ⟨hz.1, show T ≤ σ * z.2 by linarith [show T + 1 ≤ σ * z.2 from hz.2]⟩)
        (hmem b hb') (hmem a ha)).trans (mul_le_of_le_one_right hε'.le ?_)
      simp [Prod.norm_def, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2]
    have hl : R < σ * t := by linarith
    obtain ⟨q, hq, hq'⟩ := hnear C _ (h0 t hl) _ (h1 t hl) ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩ hdist
    exact ⟨q, hq, fun s hs => hq' _ ⟨s, hs, rfl⟩⟩
  -- two common points are far apart
  obtain ⟨d, hd₀, hsep⟩ : ∃ d > 0, ∀ q ∈ A ∩ B, ∀ q' ∈ A ∩ B, dist q q' < 2 * d → q = q' := by
    have hP : {p ∈ (A ∩ B) ×ˢ (A ∩ B) | p.1 ≠ p.2}.Finite :=
      (hAB.prod hAB).subset (sep_subset _ _)
    rcases eq_empty_or_nonempty {p ∈ (A ∩ B) ×ˢ (A ∩ B) | p.1 ≠ p.2} with h | h
    · exact ⟨1, one_pos, fun q hq q' hq' _ => by_contra fun hne =>
        (eq_empty_iff_forall_notMem.1 h (q, q') ⟨⟨hq, hq'⟩, hne⟩)⟩
    · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p : W × W => dist p.1 p.2) hP h
      exact ⟨dist p.1 p.2 / 2, half_pos (dist_pos.2 hp.2), fun q hq q' hq' hd => by_contra fun hne =>
        absurd (hmin (q, q') ⟨⟨hq, hq'⟩, hne⟩) (not_le.2 (by simpa [mul_div_cancel₀] using hd))⟩
  obtain ⟨T₀, hRT₀, hT₀⟩ := hslice d hd₀
  have hσT : σ * (σ * T₀) = T₀ := by rcases hσ with rfl | rfl <;> ring
  obtain ⟨q₀, hq₀, hq₀'⟩ := hT₀ (σ * T₀) hσT.ge
  have hfc : ContinuousOn (fun t : ℝ => f (0, t)) (halfLine σ T₀) :=
    hf.continuousOn.comp (by fun_prop) fun t ht => ⟨by simp, show R < σ * t by
      linarith [show T₀ ≤ σ * t from ht]⟩
  have hsame : ∀ t, T₀ ≤ σ * t → dist (f (0, t)) q₀ < d := by
    intro t ht
    have hp : IsPreconnected ((fun t : ℝ => f (0, t)) '' halfLine σ T₀) := (convex_halfLine σ T₀).isPreconnected.image _ hfc
    set V := ⋃ q ∈ (A ∩ B) \ {q₀}, ball q d
    have hd : Disjoint (ball q₀ d) V := by
      simp only [V, disjoint_iUnion_right]
      intro q hq
      refine Set.disjoint_left.2 fun x hx hx' => hq.2 ?_
      exact (hsep q₀ hq₀ q hq.1 (by
        linarith [dist_triangle_left q₀ q x, mem_ball.1 hx, mem_ball.1 hx'])).symm
    refine hp.subset_left_of_subset_union isOpen_ball (isOpen_biUnion fun q _ => isOpen_ball) hd
      ?_ ⟨f (0, σ * T₀), mem_image_of_mem (fun t : ℝ => f (0, t)) (show T₀ ≤ σ * (σ * T₀) from hσT.ge),
        hq₀' 0 (by simp)⟩
      (mem_image_of_mem (fun t : ℝ => f (0, t)) ht)
    rintro _ ⟨t', ht', rfl⟩
    obtain ⟨q, hq, hq'⟩ := hT₀ t' ht'
    by_cases h : q = q₀
    · exact Or.inl (h ▸ hq' 0 (by simp))
    · exact Or.inr (mem_biUnion ⟨hq, h⟩ (hq' 0 (by simp)))
  refine ⟨q₀, hq₀, fun ε hε => ?_⟩
  obtain ⟨T, -, hT⟩ := hslice (min ε d) (lt_min hε hd₀)
  refine ⟨max T T₀, fun z hz => ?_⟩
  have hz2 : max T T₀ ≤ σ * z.2 := hz.2
  obtain ⟨q, hq, hq'⟩ := hT z.2 ((le_max_left _ _).trans hz2)
  obtain rfl : q = q₀ := hsep q hq q₀ hq₀ (by
    linarith [dist_triangle_left q q₀ (f (0, z.2)), hsame z.2 ((le_max_right _ _).trans hz2),
      (hq' 0 (by simp)).trans_le (min_le_right ε d)])
  exact (hq' z.1 hz.1).trans_le (min_le_left _ _)

end FloerAnalysis
