/-
Limits of strip solutions of bounded energy off finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration

/-!
# Punctured limits of solutions

Solutions on the strip with bounded Dirichlet integral, of structures that converge, have a
subsequence which converges, with first derivatives, off finitely many points of concentration,
to a solution of the limit structure there.  The amount that concentrates does not depend on the
solutions, and a square carrying less of it bounds all derivatives on a smaller one.  Both are
also stated for solutions on open parts of the strip that exhaust an open part in the limit.

## Main results

* `FloerAnalysis.exists_quantum_deriv_bound`: the quantum and the bounds, on the strip and
  `FloerAnalysis.exists_quantum_deriv_bound_on` on a part of it.
* `FloerAnalysis.IsStripTarget.exists_subseq_punctured_on`: the subsequence on a part of the
  strip.
* `FloerAnalysis.IsStripTarget.exists_subseq_isPuncturedLimit`: the subsequence on the strip.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ : Set X} {e : X → W}

/-- **The quantum.**  There is a positive amount such that a square carrying less, in the domain
of a solution of the family, bounds all derivatives on the square of a quarter of its size. -/
theorem exists_quantum_deriv_bound_on (hT : IsStripTarget (E := E) T₀ T₁ e) {ι : Type*}
    {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsStructureFamily T₀ T₁ J) :
    ∃ q > 0, ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ i D v, IsStripSolution T₀ T₁ (J i) D v →
      ∀ z, closedBall z r ⊆ D → squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hsu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  -- all solutions as one family
  let κ := {p : ι × Set (ℝ × ℝ) × (ℝ × ℝ → X) // IsStripSolution T₀ T₁ (J p.1) p.2.1 p.2.2}
  have hJ' : IsStructureFamily T₀ T₁ fun a : κ => J a.1.1 :=
    { sq_apply := fun a => hJ.sq_apply a.1.1
      bounded := fun φ hφ y r hr hsub => (hJ.bounded φ hφ y r hr hsub).comp_index fun a : κ => a.1.1
      totallyReal_zero := fun φ L h K hK hKc =>
        (hJ.totallyReal_zero φ L h K hK hKc).imp fun c hc a => hc a.1.1
      totallyReal_one := fun φ L h K hK hKc =>
        (hJ.totallyReal_one φ L h K hK hKc).imp fun c hc a => hc a.1.1 }
  obtain ⟨ρ, hρ, h⟩ := exists_scaled_deriv_bound_center (v := fun a : κ => a.1.2.2)
    (D := fun a : κ => a.1.2.1) hT hJ' (fun a => a.2) isCompact_univ fun a z _ => mem_univ _
  obtain ⟨C₂, hC₂⟩ := h 2
  set m := max ρ 1 with hm
  have hm0 : 0 < m := one_pos.trans_le (le_max_right _ _)
  have hf : ∀ a : κ, ContDiffOn ℝ ∞ (e ∘ a.1.2.2) (S ∩ a.1.2.1) := fun a =>
    a.2.contDiffOn_embedding hT.contMDiff
  have hlip : ∀ a : κ, IsScaleLipschitz S a.1.2.1 (4 * (C₂ * m ^ 2)) 1
      fun w => ‖fderivWithin ℝ (e ∘ a.1.2.2) S w‖ := by
    intro a
    refine isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le
      ((convex_Icc _ _).prod convex_univ) hsu a.2.isOpen
      ((hf a).of_le (WithTop.coe_le_coe.2 le_top)) le_rfl fun z hz M hM hD hgr => ?_
    have hM0 : 0 < M := one_pos.trans_le hM
    have hsub : closedBall z (ρ / (m * M)) ⊆ closedBall z (1 / M) := by
      refine closedBall_subset_closedBall ?_
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      rw [div_le_one hm0]
      exact le_max_left _ _
    have := hC₂ a z hz (m * M) (one_le_mul_of_one_le_of_one_le (le_max_right _ _) hM)
      (hsub.trans hD) fun p hp => (hgr p ⟨hp.1, hsub hp.2⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM0.le (le_max_right _ _)) two_pos.le)
    rw [mul_pow, ← mul_assoc] at this
    exact this
  refine ⟨gradientQuantum (4 * (C₂ * m ^ 2)), gradientQuantum_pos _, fun k r hr => ?_⟩
  obtain ⟨Ck, hCk⟩ := h k
  set s := min (r / 2) 1 with hs
  have hs0 : 0 < s := lt_min (half_pos hr) one_pos
  set M := max (max (4 / s) 1) (4 * ρ / r) with hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hρM : ρ / M ≤ r / 4 := by
    have h1 : 4 * ρ / r ≤ M := le_max_right _ _
    rw [div_le_iff₀ hr] at h1
    rw [div_le_div_iff₀ (one_pos.trans_le hM1) (by norm_num)]
    linarith
  refine ⟨Ck * M ^ k, fun i D v hv z hzD hz p hp => hCk ⟨(i, D, v), hv⟩ p hp.1 M hM1
    ((closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hp.2])).trans hzD)
    fun p' hp' => ?_⟩
  have hρc := continuousOn_norm_fderivWithin_inter hsu hv.isOpen
    ((hf ⟨(i, D, v), hv⟩).of_le (WithTop.coe_le_coe.2 le_top))
  have hsub : closedBall p' s ⊆ closedBall z r := by
    refine closedBall_subset_closedBall' ?_
    have h1 := mem_closedBall.1 hp.2
    have h2 := mem_closedBall.1 hp'.2
    linarith [dist_triangle p' p z, min_le_left (r / 2) 1]
  have hρc' : ContinuousOn (fun w => ‖fderivWithin ℝ (e ∘ v) S w‖) (S ∩ closedBall p' s) :=
    hρc.mono fun w hw => ⟨hw.1, hzD (hsub hw.2)⟩
  refine ((hlip ⟨(i, D, v), hv⟩).le_four_div hasInnerDiscs_strip
    (isClosed_Icc.prod isClosed_univ) (fun w _ => norm_nonneg _) hp'.1
    hρc' (hsub.trans hzD) hs0 (min_le_right _ _)
    (min_le_right _ _) ?_).trans ?_
  · rw [setIntegral_sq_norm_fderivWithin_strip _ hρc']
    have h1 := (squareIntegral_mono (e ∘ v) hsub).trans_lt hz
    have h2 := (ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).2 h1
    rwa [ENNReal.toReal_ofReal (gradientQuantum_pos _).le] at h2
  · have h1 : 4 / s ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    linarith

/-- The quantum for solutions on the whole strip. -/
theorem exists_quantum_deriv_bound (hT : IsStripTarget (E := E) T₀ T₁ e) {ι : Type*}
    {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsStructureFamily T₀ T₁ J) :
    ∃ q > 0, ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ i v, IsStripSolution T₀ T₁ (J i) univ v →
      ∀ z, squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C := by
  obtain ⟨q, hq, h⟩ := exists_quantum_deriv_bound_on hT hJ
  exact ⟨q, hq, fun k r hr => (h k r hr).imp fun C hC i v hv z =>
    hC i univ v hv z (subset_univ _)⟩

omit [CompactSpace X] in
/-- **Punctured limits on a part of the strip.**  Solutions on open sets `D' n` which near each
point of the open set `D` eventually contain a neighbourhood, of converging structures, with
Dirichlet integrals at most `A` and with derivatives bounded on squares next to those carrying
less than `q`, have a subsequence that converges with first derivatives on the strip in `D` off
finitely many points of concentration to a solution of the limit equation there, whose Dirichlet
integral is at most `A`. -/
theorem IsStripTarget.exists_subseq_punctured_on [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} {D' : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D' n) (v n)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hinf : (D ∩ Icc (0 : ℝ) 1 ×ˢ univ).Infinite)
    (hexh : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n)
    {A q : ℝ} (hq : 0 < q) (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ n z, closedBall z r ⊆ D' n →
      squareIntegral (e ∘ v n) z r < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧
      B.Finite ∧ B ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧ IsStripSolution T₀ T₁ J' (D \ B) w ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (ψ n)) (e ∘ w) atTop
        ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v (ψ n)) (Icc (0 : ℝ) 1 ×ˢ univ))
        (fderivWithin ℝ (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        ((D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B) ∧
      (∀ z ∈ B, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral (e ∘ v (ψ n)) z r) ∧
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ D, ENNReal.ofReal (‖fderiv ℝ (e ∘ w) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hsu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  obtain ⟨φ, B, hφ, hBfin, hBS, hBc, hgood⟩ := exists_subseq_concentration hq hA
  have hBo : IsOpen (D \ B) := hD.sdiff hBfin.isClosed
  -- squares that avoid the concentration and lie in the domains
  have hsq : ∀ z ∈ (D ∩ S) \ B, ∃ r > 0, closedBall z r ⊆ D \ B ∧
      ∀ᶠ n in atTop, closedBall z r ⊆ D' (φ n) ∧
        squareIntegral (e ∘ v (φ n)) z r < ENNReal.ofReal q := by
    intro z hz
    obtain ⟨r, hr, hev⟩ := hgood z ⟨hz.1.2, hz.2⟩
    obtain ⟨r', hr', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hBo.mem_nhds ⟨hz.1.1, hz.2⟩)
    obtain ⟨r'', hr'', hev''⟩ := hexh z hz.1
    refine ⟨min r (min r' r''), lt_min hr (lt_min hr' hr''),
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))).trans hsub,
      ((hφ.tendsto_atTop.eventually hev'').and hev).mono fun n hn => ⟨?_,
        (squareIntegral_mono _ (closedBall_subset_closedBall (min_le_left _ _))).trans_lt hn.2⟩⟩
    exact (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))).trans hn.1
  choose! r hr hrB hrq using hsq
  obtain ⟨c, hcsub, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := (D ∩ S) \ B) (f := fun z => ball z (r z / 4))
    fun z hz => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by linarith [hr z hz]))
  have hne : c.Nonempty := by
    obtain ⟨z, hz⟩ := (hinf.sdiff hBfin).nonempty
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hcov hz)
    exact ⟨p, hp⟩
  obtain ⟨ζ, rfl⟩ := hcc.exists_eq_range hne
  set P : ℕ → Set (ℝ × ℝ) := fun i => S ∩ ball (ζ i) (r (ζ i) / 4) with hP
  have hζ : ∀ i, ζ i ∈ (D ∩ S) \ B := fun i => hcsub (mem_range_self i)
  have hball : ∀ i, ball (ζ i) (r (ζ i) / 4) ⊆ closedBall (ζ i) (r (ζ i)) := fun i =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr _ (hζ i)]))
  have hPsub : ∀ i, P i ⊆ (D ∩ S) \ B := fun i p hp =>
    ⟨⟨(hrB _ (hζ i) (hball i hp.2)).1, hp.1⟩, (hrB _ (hζ i) (hball i hp.2)).2⟩
  have hderiv : ∀ (i : ℕ) (f : ℝ × ℝ → W), ∀ p ∈ P i,
      fderivWithin ℝ f (P i) p = fderivWithin ℝ f S p := fun i f p hp =>
    fderivWithin_inter (isOpen_ball.mem_nhds hp.2)
  -- one subsequence for all pieces
  obtain ⟨χ, hχ, hlim⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, ∃ g : ℝ × ℝ → W,
      ContDiffOn ℝ ∞ g (P i) ∧
      TendstoLocallyUniformlyOn (fun n => e ∘ v (φ (χ n))) g atTop (P i) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v (φ (χ n))) S)
        (fderivWithin ℝ g S) atTop (P i) := by
    refine exists_subseq_forall (fun i χ hχ => ?_) fun i χ χ' τ hQ hτ hev => ?_
    · have hu : UniqueDiffOn ℝ (P i) := hsu.inter isOpen_ball
      have hiter : ∀ (k : ℕ) (f : ℝ × ℝ → W), ∀ p ∈ P i,
          iteratedFDerivWithin ℝ k f (P i) p = iteratedFDerivWithin ℝ k f S p := fun k f p hp =>
        iteratedFDerivWithin_inter_open isOpen_ball hp.2
      have hevi := hχ.tendsto_atTop.eventually (hrq _ (hζ i))
      obtain ⟨σ, g, hσ, hg, hval, hders⟩ := exists_subseq_contDiffOn_tendsto
        (((convex_Icc (0 : ℝ) 1).prod convex_univ).inter (convex_ball _ _)) hu
        (f := fun n => e ∘ v (φ (χ n))) fun x hx => ⟨1, one_pos,
          hevi.mono fun n hn => ((hv _).contDiffOn_embedding T.contMDiff).mono
            fun p hp => ⟨hp.1.1, hn.1 (hball i hp.1.2)⟩,
          fun k => by
            obtain ⟨C, hC⟩ := hbd k (r (ζ i)) (hr _ (hζ i))
            refine ⟨C, hevi.mono fun n hn p hp => ?_⟩
            rw [hiter k _ p hp.1]
            exact hC _ _ hn.1 hn.2 p ⟨hp.1.1, ball_subset_closedBall hp.1.2⟩⟩
      refine ⟨σ, hσ, g, hg, hval, ?_⟩
      have hone : ∀ (f : ℝ × ℝ → W), ∀ p ∈ P i, fderivWithin ℝ f S p =
          continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W (iteratedFDerivWithin ℝ 1 f (P i) p) := by
        intro f p hp
        rw [← hderiv i f p hp]
        ext <;> simp [iteratedFDerivWithin_one_apply (hu p hp)]
      exact (((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).lipschitz.uniformContinuous
        |>.comp_tendstoLocallyUniformlyOn (hders 1)).congr
          fun n p hp => (hone _ p hp).symm).congr_right fun p hp => (hone g p hp).symm
    · obtain ⟨g, hg, h1, h2⟩ := hQ
      refine ⟨g, hg, fun U hU p hp => ?_, fun U hU p hp => ?_⟩
      · obtain ⟨t, ht, hn⟩ := h1 U hU p hp
        exact ⟨t, ht, ((hτ.eventually hn).and hev).mono fun n hn => by
          beta_reduce; rw [hn.2]; exact hn.1⟩
      · obtain ⟨t, ht, hn⟩ := h2 U hU p hp
        exact ⟨t, ht, ((hτ.eventually hn).and hev).mono fun n hn => by
          beta_reduce; rw [hn.2]; exact hn.1⟩
  choose g hg hval hder using hlim
  -- the pieces glue
  let G : ℝ × ℝ → W := fun p => limUnder atTop fun n => e (v (φ (χ n)) p)
  have hG : ∀ i, EqOn G (g i) (P i) := fun i p hp => ((hval i).tendsto_at hp).limUnder_eq
  have hPn : ∀ p ∈ (D ∩ S) \ B, ∃ i, p ∈ P i ∧ P i ∈ 𝓝[S] p := by
    intro p hp
    obtain ⟨_, ⟨i, rfl⟩, hpi⟩ := mem_iUnion₂.1 (hcov hp)
    exact ⟨i, ⟨hp.1.2, hpi⟩,
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hpi))⟩
  have hSB : ∀ {p}, p ∈ (D \ B) ∩ S → p ∈ (D ∩ S) \ B := fun hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩
  have hGd : ContDiffOn ℝ ∞ G ((D \ B) ∩ S) := fun p hp => by
    obtain ⟨i, hi, hn⟩ := hPn p (hSB hp)
    refine (((hg i).congr (hG i)) p hi).mono_of_mem_nhdsWithin ?_
    exact nhdsWithin_mono _ inter_subset_right hn
  have hGder : ∀ i, EqOn (fderivWithin ℝ G S) (fderivWithin ℝ (g i) S) (P i) := fun i p hp => by
    rw [← hderiv i _ p hp, ← hderiv i _ p hp]
    exact fderivWithin_congr (hG i) (hG i hp)
  obtain ⟨w, hw, hwG⟩ := T.exists_isStripSolution_of_tendsto (J := fun n => J (φ (χ n)))
    (fun x z hz y hy => (hJ x z hz y hy).comp
      (((hφ.comp hχ).tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
    (fun n => hv (φ (χ n))) hBo
    (fun z hz => (hχ.tendsto_atTop.eventually (hrq z (hSB hz))).mono fun n hn =>
      hn.1 (mem_closedBall_self (hr z (hSB hz)).le)) hGd
    (fun z hz => by
      obtain ⟨i, hi, -⟩ := hPn z (hSB hz)
      rw [hG i hi]
      exact (hval i).tendsto_at hi)
    fun z hz => by
      have hn : S ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hz.2.1.1 hz.2.1.2) univ_mem
      obtain ⟨i, hi, -⟩ := hPn z ⟨⟨hz.1.1, mem_of_mem_nhds hn⟩, hz.1.2⟩
      have := (hder i).tendsto_at hi
      rw [← hGder i hi] at this
      simp only [fderivWithin_of_mem_nhds hn] at this
      exact this
  have hwG' : EqOn G (e ∘ w) ((D ∩ S) \ B) := fun p hp =>
    (hwG p ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩).1.symm
  have htder : TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (e ∘ v (φ (χ n))) S)
      (fderivWithin ℝ (e ∘ w) S) atTop ((D ∩ S) \ B) := fun U hU p hp => by
    obtain ⟨i, hi, hn⟩ := hPn p hp
    have hn' : P i ∈ 𝓝[(D ∩ S) \ B] p :=
      nhdsWithin_mono _ (fun y hy => hy.1.2) hn
    obtain ⟨t, ht, hev⟩ := hder i U hU p hi
    refine ⟨t ∩ P i, inter_mem (nhdsWithin_le_of_mem hn' ht) hn',
      hev.mono fun n hn y hy => ?_⟩
    have heq : fderivWithin ℝ (e ∘ w) S y = fderivWithin ℝ (g i) S y := by
      rw [← hGder i hy.2, ← hderiv i _ y hy.2, ← hderiv i _ y hy.2]
      exact fderivWithin_congr (fun x hx => (hwG' (hPsub i hx)).symm)
        (hwG' (hPsub i hy.2)).symm
    rw [heq]
    exact hn y hy.1
  refine ⟨φ ∘ χ, B, w, hφ.comp hχ, hBfin, hBS, hw, fun U hU p hp => ?_, htder,
    fun z hz r hr => hχ.tendsto_atTop.eventually (hBc z hz r hr), ?_⟩
  · obtain ⟨i, hi, hn⟩ := hPn p hp
    have hn' : P i ∈ 𝓝[(D ∩ S) \ B] p :=
      nhdsWithin_mono _ (fun y hy => hy.1.2) hn
    obtain ⟨t, ht, hev⟩ := hval i U hU p hi
    refine ⟨t ∩ P i, inter_mem (nhdsWithin_le_of_mem hn' ht) hn',
      hev.mono fun n hn y hy => ?_⟩
    rw [← hwG' (hPsub i hy.2), hG i hy.2]
    exact hn y hy.1
  · -- the Dirichlet integral is lower semicontinuous
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le (μ := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ ∩ D)) (u := atTop) fun n =>
      ENNReal.measurable_ofReal.comp
        ((measurable_fderiv ℝ (e ∘ v (φ (χ n)))).norm.pow_const 2)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)))
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem ((measurableSet_Ioo.prod MeasurableSet.univ).inter
          hD.measurableSet),
        compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ B).trans_eq
          (hBfin.measure_zero (volume.prod volume)) |>.antisymm bot_le)] with z hz hzB
      have hnhds : S ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hz.1.1.1 hz.1.1.2) univ_mem
      have := htder.tendsto_at (show z ∈ (D ∩ S) \ B from
        ⟨⟨hz.2, mem_of_mem_nhds hnhds⟩, hzB⟩)
      simp only [fderivWithin_of_mem_nhds hnhds] at this
      exact (((ENNReal.continuous_ofReal.tendsto _).comp (this.norm.pow 2)).liminf_eq).symm
    · exact (lintegral_mono_set inter_subset_left).trans (hA _)

omit [CompactSpace X] in
/-- **Punctured limits.**  Solutions of converging structures with Dirichlet integrals at most
`A`, whose derivatives are bounded on squares next to those carrying less than `q`, have a
subsequence with a punctured limit, which solves the limit equation off the concentration. -/
theorem IsStripTarget.exists_subseq_isPuncturedLimit [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) univ (v n)) {A q : ℝ}
    (hq : 0 < q) (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ n z, squareIntegral (e ∘ v n) z r < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧
      IsStripSolution T₀ T₁ J' Bᶜ w ∧
      IsPuncturedLimit (fun n => e ∘ v (ψ n)) q B (e ∘ w) := by
  obtain ⟨ψ, B, w, hψ, hBf, hBS, hw, hval, hder, hconc, -⟩ := T.exists_subseq_punctured_on hJ hv
    isOpen_univ (by rw [univ_inter]; exact Infinite.prod_right infinite_univ ⟨0, by simp⟩)
    (fun z _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩) hq hA
    fun k r hr => (hbd k r hr).imp fun C hC n z _ => hC n z
  rw [univ_inter] at hval hder
  rw [← compl_eq_univ_sdiff] at hw
  exact ⟨ψ, B, w, hψ, hw, hBf, hBS, hval, hder, hconc⟩

end FloerAnalysis
