/-
The corners of the domain of a curve.
-/
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition

/-!
# The corners of the domain of a curve

The curve may be simple only: double points inside and points of no immersion are allowed.
At a crossing the jumps of the domain across the β-circle on the two sides are read from one lift
of the line of the curve over the circle.  Their difference is the difference at the two limits of
the winding of the quotient of the two nearby points about the point of the limit: one turn at the
crossing and none elsewhere.  So the alternating sum at a crossing counts the point of the first
generator there less that of the second.

## Main results

* `BorderedFloer.DomainCorners.hasCornerJumps`: the corners of the domain of a curve.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.DomainCorners

open DomainCount DomainJump ChartPair

/-- **One turn.** For a map with a positive simple zero at the centre, the quotient of its values on
the right and on the left side of a thin rectangle turns once, up to the principal logarithms at
the ends. -/
theorem increment_quotient_eq {G : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {M : ℝ → ℂ} {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hG : ContinuousOn G (Icc (-s) s ×ℂ Icc (-t) t))
    (hne : ∀ z ∈ Icc (-s) s ×ℂ Icc (-t) t, z ≠ 0 → G z ≠ 0) (hG0 : G 0 = 0)
    (hd : HasFDerivAt G L 0) (hpos : 0 < ((starRingEnd ℂ) (L 1) * L Complex.I).im)
    (hend : ∀ τ : ℝ, |τ| = t → ∀ σ ∈ Icc (-s) s,
      ‖G ((σ : ℂ) + τ * Complex.I) - G (((-s : ℝ) : ℂ) + τ * Complex.I)‖ <
        ‖G (((-s : ℝ) : ℂ) + τ * Complex.I)‖)
    (hM : ContinuousOn M (Icc (-t) t))
    (hMe : ∀ τ ∈ Icc (-t) t, Complex.exp (M τ) =
      G ((s : ℂ) + τ * Complex.I) / G (((-s : ℝ) : ℂ) + τ * Complex.I)) :
    (M t - Complex.log (G ((s : ℂ) + t * Complex.I) / G (((-s : ℝ) : ℂ) + t * Complex.I))) -
        (M (-t) - Complex.log (G ((s : ℂ) + (-t : ℝ) * Complex.I) /
          G (((-s : ℝ) : ℂ) + (-t : ℝ) * Complex.I))) = 2 * π * Complex.I := by
  set R : Set ℂ := Icc (-s) s ×ℂ Icc (-t) t
  have key := Complex.boundaryIncrement_eq_sum_index (a := -s) (b := s) (c := -t) (d := t)
    (by linarith) (by linarith) {0} (fun _ => 1) (F := G)
    (fun p hp => by rw [Finset.mem_singleton] at hp; subst hp; simp [hs, ht])
    (hG.mono sdiff_subset) (fun z hz => hne z hz.1 (by simpa using hz.2))
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      simpa [hG0, zpow_one] using Complex.exists_norm_sub_one_le_of_hasFDerivAt hd hpos)
  -- the two short sides
  have hhor : ∀ τ : ℝ, |τ| = t →
      Complex.logIncrement (fun σ : ℝ => G (Complex.ofPair (σ, τ))) (-s) s =
        Complex.log (G ((s : ℂ) + τ * Complex.I) / G (((-s : ℝ) : ℂ) + τ * Complex.I)) := by
    intro τ hτ
    set g := G (((-s : ℝ) : ℂ) + τ * Complex.I) with hg
    have hg0 : g ≠ 0 := norm_pos_iff.1
      ((norm_nonneg _).trans_lt (hend τ hτ (-s) (left_mem_Icc.2 (by linarith))))
    have hball : ∀ σ ∈ Icc (-s) s,
        G ((σ : ℂ) + τ * Complex.I) / g ∈ Metric.ball (1 : ℂ) 1 := fun σ hσ => by
      rw [Metric.mem_ball, dist_eq_norm, div_sub_one hg0, norm_div,
        div_lt_one (norm_pos_iff.2 hg0)]
      exact hend τ hτ σ hσ
    have hc : ContinuousOn (fun σ : ℝ => G ((σ : ℂ) + τ * Complex.I) / g) (Icc (-s) s) :=
      (hG.comp (by fun_prop) fun σ hσ => Complex.mem_reProdIm.2
        ⟨by simpa using hσ, by simpa using abs_le.1 hτ.le⟩).div_const _
    rw [Complex.logIncrement_eq
      (L := fun σ : ℝ => Complex.log (G ((σ : ℂ) + τ * Complex.I) / g) + Complex.log g)
      (by linarith) ((hc.clog fun σ hσ => Complex.ball_one_subset_slitPlane (hball σ hσ)).add
        continuousOn_const) fun σ hσ => ?_]
    · rw [← hg, div_self hg0, Complex.log_one]
      ring
    · rw [Complex.exp_add, Complex.exp_log hg0, Complex.exp_log (Complex.slitPlane_ne_zero
        (Complex.ball_one_subset_slitPlane (hball σ hσ))), div_mul_cancel₀ _ hg0]
  -- the two long sides
  have hvert : ∀ σ : ℝ, σ = s ∨ σ = -s →
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc (-t) t) ∧ ∀ τ ∈ Icc (-t) t,
        Complex.exp (l τ) = G ((σ : ℂ) + τ * Complex.I) := fun σ hσ => by
    have h0 : (0 : ℝ) ∈ Icc (-t) t := ⟨by linarith, ht.le⟩
    have hmem : ∀ τ ∈ Icc (-t) t, (σ : ℂ) + τ * Complex.I ∈ R := fun τ hτ =>
      Complex.mem_reProdIm.2 ⟨by rcases hσ with rfl | rfl <;> simp <;> linarith,
        by simpa using hτ⟩
    exact Complex.exists_continuousOn_log_of_starConvex ((convex_Icc (-t) t).starConvex h0) h0
      (hG.comp (by fun_prop) hmem) fun τ hτ => hne _ (hmem τ hτ) fun e => by
        have := congrArg Complex.re e
        rcases hσ with rfl | rfl <;> simp at this <;> linarith
  obtain ⟨lr, hlr, hlre⟩ := hvert s (.inl rfl)
  obtain ⟨ll, hll, hlle⟩ := hvert (-s) (.inr rfl)
  have hside := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc hM (hlr.sub hll)
    (fun τ hτ => by rw [hMe τ hτ, Pi.sub_apply, Complex.exp_sub, hlre τ hτ, hlle τ hτ])
    (left_mem_Icc.2 (by linarith : -t ≤ t)) (right_mem_Icc.2 (by linarith : -t ≤ t))
  simp only [Complex.boundaryIncrement] at key
  rw [hhor (-t) (by rw [abs_neg, abs_of_pos ht]), hhor t (abs_of_pos ht),
    Complex.logIncrement_eq (L := lr) (by linarith) hlr fun τ hτ => hlre τ hτ,
    Complex.logIncrement_eq (L := ll) (by linarith) hll fun τ hτ => hlle τ hτ] at key
  simp only [Pi.sub_apply, Finset.sum_singleton, Int.cast_one, one_mul] at key hside
  linear_combination key + hside

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- At each crossing there is a positive chart along the curves through it. -/
theorem exists_straightening {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ, FloerAnalysis.IsStraightening 1 p Ψ ∧
      ∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0) := by
  obtain ⟨j, t, rfl⟩ : ∃ j t, H.beta j t = p := by simpa [AnalyticBorderedDiagram.betaSet] using hp.2
  have hne : H.beta j t ≠ H.puncture := fun e =>
    disjoint_left.1 (H.circle_spec.1 j).2 ⟨t, rfl⟩ (e ▸ H.endChart_spec.1)
  obtain ⟨i, s, hi⟩ : ∃ (i : Fin H.alphaCount ⊕ Fin (2 * k)) (s : Circle),
      DomainFiniteness.alphaCurve H i s = H.beta j t := by
    rcases hp.1 with (h | h) | h
    · exact absurd h hne
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact ⟨.inl i, s, hs⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact ⟨.inr i, s, hs⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨-, -, Ψ, -, -, hΨ, -, -, hax⟩ := IndexAdditivity.exists_chart_of_crossing
    (IndexAdditivity.isBranch_alphaCurve H i (hi ▸ hne)) (IndexAdditivity.isBranch_beta H j φ) hi
    (IndexAdditivity.transverse_alphaCurve H i j hi)
  rw [hi] at hΨ
  exact ⟨Ψ, hΨ, hax⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n : H.Surface → ℤ}

/-- **The corners of the domain of a simple curve.** At each crossing the alternating
sum is the number of points of the first generator there less that of the second. -/
theorem hasCornerJumps (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : IsPositive J) (hn : H.IsDomain u n) : IndexAdditivity.HasCornerJumps n x y := by
  classical
  intro p hp
  obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening hp
  refine ⟨Ψ, hΨ, hax, ?_⟩
  have hcross := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
  set φ := chartAt ℂ p
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  set c₀ := φ p with hc₀
  set P := Ψ.symm with hPdef
  set f : ℂ → ℂ := fun z => φ (P z) with hf
  have hP0 : P 0 = p := by rw [hPdef, ← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hPs : ∀ z ∈ Metric.ball (0 : ℂ) 1, P z ∈ Ψ.source := fun z hz =>
    Ψ.map_target (hΨ.target_eq ▸ hz)
  have hPinj : InjOn P (Metric.ball 0 1) := hΨ.target_eq ▸ Ψ.symm.injOn
  have hPc : ContinuousOn P (Metric.ball 0 1) := hΨ.target_eq ▸ Ψ.continuousOn_symm
  have hfc : ContinuousOn f (Metric.ball 0 1) := hΨ.contDiffOn.continuousOn
  have hfne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ c₀ := fun z hz hz0 e =>
    hz0 (hPinj hz (Metric.mem_ball_self one_pos)
      ((φ.injOn (hΨ.source_subset (hPs z hz)) hps e).trans hP0.symm))
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hps))
  obtain ⟨Q, A, θx, θy, hQc, hQ, hAc, hA, hAx, hAy, hθx, hθy⟩ := exists_lift h j
  -- a square at the crossing, small against the points of the generators on the circle
  obtain ⟨t₀, ht₀, hsq⟩ : ∃ t₀ > (0 : ℝ), ∀ z : ℂ, |z.re| ≤ t₀ → |z.im| ≤ t₀ →
      z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖f z - c₀‖ < r / 16 ∧
        (P z ∈ H.betaSet → P z ∈ range (H.beta j)) ∧
        ∀ θ, θ = θx ∨ θ = θy → circlePoint j θ ∈ φ.source → circlePoint j θ ≠ p →
          ‖f z - c₀‖ < ‖φ (circlePoint j θ) - c₀‖ / 8 := by
    have hP0c : Tendsto P (𝓝 0) (𝓝 p) := by
      have := hPc.continuousAt (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      rwa [ContinuousAt, hP0] at this
    have hf0 : Tendsto f (𝓝 0) (𝓝 c₀) := (φ.continuousAt hps).tendsto.comp hP0c
    have hsmall : ∀ e > 0, ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - c₀‖ < e := fun e he => by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hf0 e he
    have hθ : ∀ θ : ℝ, ∀ᶠ z in 𝓝 (0 : ℂ), circlePoint j θ ∈ φ.source → circlePoint j θ ≠ p →
        ‖f z - c₀‖ < ‖φ (circlePoint j θ) - c₀‖ / 8 := fun θ => by
      by_cases hθ : circlePoint j θ ∈ φ.source ∧ circlePoint j θ ≠ p
      · refine (hsmall _ (div_pos (norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)) (by norm_num))).mono
          fun z hz _ _ => hz
        exact hθ.2 (φ.injOn hθ.1 hps e)
      · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ hθ
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((eventually_mem_nhds_iff.2 (Metric.ball_mem_nhds (0 : ℂ) one_pos)).and
        ((hsmall (r / 16) (by linarith)).and
          ((hP0c.eventually (DomainFiniteness.eventually_mem_range_beta H hj)).and
            ((hθ θx).and (hθ θy)))))
    refine ⟨ε / 3, by linarith, fun z h1 h2 => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hball z (by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [Complex.norm_le_abs_re_add_abs_im z])
    exact ⟨mem_of_mem_nhds g1, g2, g3, fun θ hθ => by rcases hθ with rfl | rfl <;> assumption⟩
  -- the jumps over and under the crossing
  have hbpt : ∀ τ : ℝ, |τ| = t₀ → P (τ * Complex.I) ∈ range (H.beta j) ∧
      P (τ * Complex.I) ∉ H.alphaSet ∧ 0 < ‖f (τ * Complex.I) - c₀‖ := fun τ hτ => by
    obtain ⟨hb, -, h3, -⟩ := hsq (τ * Complex.I) (by simp [ht₀.le]) (by simp [hτ])
    have hτ0 : τ ≠ 0 := fun e => by rw [e, abs_zero] at hτ; exact ht₀.ne hτ
    have hax' := hax _ (hPs _ hb)
    have hr' : Ψ (P (τ * Complex.I)) = τ * Complex.I := Ψ.right_inv (hΨ.target_eq ▸ hb)
    refine ⟨h3 (hax'.2.2 (by simp [hr'])), fun hA' => ?_, norm_pos_iff.2 (sub_ne_zero.2
      (hfne _ hb (by simp [hτ0])))⟩
    simpa [hr', hτ0] using hax'.1.1 hA'
  have hjump := fun (τ : {τ : ℝ // |τ| = t₀}) =>
    exists_sub_eq_increment h hJ hpos hQc hQ hAc hA hAx hAy hθx hθy hn (hbpt τ τ.2).1
      (hbpt τ τ.2).2.1 hr hrt
      (hΨ.source_subset (hPs _ (hsq _ (by simp [ht₀.le]) (by simp [τ.2])).1))
      (hsq (τ.1 * Complex.I) (by simp [ht₀.le]) (by simp [τ.2])).2.1
  choose ρ hρ B hB hform using hjump
  set τp : {τ : ℝ // |τ| = t₀} := ⟨t₀, abs_of_pos ht₀⟩
  set τm : {τ : ℝ // |τ| = t₀} := ⟨-t₀, by rw [abs_neg, abs_of_pos ht₀]⟩
  have hτ2 : ∀ τ : {τ : ℝ // |τ| = t₀}, τ = τp ∨ τ = τm := fun τ =>
    ((abs_eq ht₀.le).1 τ.2).imp (fun e => Subtype.ext e) fun e => Subtype.ext e
  -- a good width
  obtain ⟨s, hs0, hst, hsB, hsnear⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ t₀ ∧
      (∀ τ : {τ : ℝ // |τ| = t₀}, P ((s : ℂ) + τ.1 * Complex.I) ∉ B τ ∧
        P (((-s : ℝ) : ℂ) + τ.1 * Complex.I) ∉ B τ) ∧
      ∀ (τ : {τ : ℝ // |τ| = t₀}) (σ : ℝ), |σ| ≤ s →
        ‖f ((σ : ℂ) + τ.1 * Complex.I) - f (τ.1 * Complex.I)‖ <
          min (ρ τ) (‖f (τ.1 * Complex.I) - c₀‖ / 4) := by
    have hnear : ∀ τ : {τ : ℝ // |τ| = t₀}, ∀ᶠ σ : ℝ in 𝓝 0,
        ‖f ((σ : ℂ) + τ.1 * Complex.I) - f (τ.1 * Complex.I)‖ <
          min (ρ τ) (‖f (τ.1 * Complex.I) - c₀‖ / 4) := fun τ => by
      have hz := (hsq (τ.1 * Complex.I) (by simp [ht₀.le]) (by simp [τ.2])).1
      have hc2 : ContinuousAt (fun σ : ℝ => f ((σ : ℂ) + τ.1 * Complex.I)) 0 :=
        ContinuousAt.comp_of_eq (g := f) (hfc.continuousAt (Metric.isOpen_ball.mem_nhds hz))
          (show ContinuousAt (fun σ : ℝ => (σ : ℂ) + τ.1 * Complex.I) 0 by fun_prop) (by simp)
      have := Metric.tendsto_nhds.1 hc2.tendsto _
        (lt_min (hρ τ) (div_pos (hbpt τ τ.2).2.2 (by norm_num : (0 : ℝ) < 4)))
      simpa [dist_eq_norm] using this
    obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 ((hnear τp).and (hnear τm))
    set M := min (η / 2) t₀
    have hM : 0 < M := lt_min (half_pos hη) ht₀
    have hbad : ∀ (τ : {τ : ℝ // |τ| = t₀}) (σ₀ : ℝ), |σ₀| = 1 →
        {s : ℝ | s ∈ Ioc 0 M ∧ P (((σ₀ * s : ℝ) : ℂ) + τ.1 * Complex.I) ∈ B τ}.Countable :=
      fun τ σ₀ hσ₀ => by
      refine MapsTo.countable_of_injOn (t := B τ)
        (f := fun s => P (((σ₀ * s : ℝ) : ℂ) + τ.1 * Complex.I)) (fun s hs => hs.2)
        (fun a ha b hb he => ?_) (hB τ)
      have hmem : ∀ c ∈ Ioc (0 : ℝ) M,
          ((σ₀ * c : ℝ) : ℂ) + τ.1 * Complex.I ∈ Metric.ball (0 : ℂ) 1 := fun c hc =>
        (hsq _ (by simp [abs_mul, hσ₀, abs_of_pos hc.1, hc.2.trans (min_le_right _ _)])
          (by simp [τ.2])).1
      have := Complex.ofReal_injective (add_right_cancel (hPinj (hmem a ha.1) (hmem b hb.1) he))
      exact mul_left_cancel₀ (fun h0 => by simp [h0] at hσ₀) this
    obtain ⟨s, hsI, hsn⟩ : ∃ s ∈ Ioc (0 : ℝ) M, s ∉
        (({s : ℝ | s ∈ Ioc 0 M ∧ P (((1 * s : ℝ) : ℂ) + τp.1 * Complex.I) ∈ B τp} ∪
          {s : ℝ | s ∈ Ioc 0 M ∧ P (((-1 * s : ℝ) : ℂ) + τp.1 * Complex.I) ∈ B τp}) ∪
        ({s : ℝ | s ∈ Ioc 0 M ∧ P (((1 * s : ℝ) : ℂ) + τm.1 * Complex.I) ∈ B τm} ∪
          {s : ℝ | s ∈ Ioc 0 M ∧ P (((-1 * s : ℝ) : ℂ) + τm.1 * Complex.I) ∈ B τm})) := by
      by_contra! hall
      exact hM.not_ge (Cardinal.Real.Ioc_countable_iff.1
        ((((hbad _ 1 (by simp)).union (hbad _ (-1) (by simp))).union
          ((hbad _ 1 (by simp)).union (hbad _ (-1) (by simp)))).mono hall))
    simp only [mem_union, mem_ofPred_eq, hsI, true_and, one_mul, neg_one_mul, not_or] at hsn
    refine ⟨s, hsI.1, hsI.2.trans (min_le_right _ _), fun τ => ?_, fun τ σ hσ => ?_⟩
    · rcases hτ2 τ with rfl | rfl
      exacts [hsn.1, hsn.2]
    · have hd : dist σ 0 < η := by
        rw [Real.dist_eq, sub_zero]
        linarith [hsI.2, min_le_left (η / 2) t₀]
      rcases hτ2 τ with rfl | rfl
      exacts [(hηball hd).1, (hηball hd).2]
  have hin : ∀ σ τ : ℝ, |σ| ≤ s → |τ| ≤ t₀ →
      |((σ : ℂ) + τ * Complex.I).re| ≤ t₀ ∧ |((σ : ℂ) + τ * Complex.I).im| ≤ t₀ := fun σ τ h1 h2 =>
    ⟨by simpa using h1.trans hst, by simpa using h2⟩
  have hsabs : |s| ≤ s := (abs_of_pos hs0).le
  have hsneg : |(-s)| ≤ s := by rw [abs_neg, abs_of_pos hs0]
  set a : ℝ → ℂ := fun τ => f ((s : ℂ) + τ * Complex.I) with ha
  set a' : ℝ → ℂ := fun τ => f (((-s : ℝ) : ℂ) + τ * Complex.I) with ha'
  set F : ℝ × ℝ → ℂ := fun w => pairFunction φ c₀ r (a w.2) (a' w.2) (circlePoint j w.1) with hF
  have hclose : ∀ τ ∈ Icc (-t₀) t₀, ‖a τ - c₀‖ < r / 16 ∧ ‖a' τ - c₀‖ < r / 16 := fun τ hτ =>
    ⟨(hsq _ (hin s τ hsabs (abs_le.2 hτ)).1 (hin s τ hsabs (abs_le.2 hτ)).2).2.1,
      (hsq _ (hin (-s) τ hsneg (abs_le.2 hτ)).1 (hin (-s) τ hsneg (abs_le.2 hτ)).2).2.1⟩
  have hmemball : ∀ σ : ℝ, |σ| ≤ s → ∀ τ ∈ Icc (-t₀) t₀,
      (σ : ℂ) + τ * Complex.I ∈ Metric.ball (0 : ℂ) 1 := fun σ hσ τ hτ =>
    (hsq _ (hin σ τ hσ (abs_le.2 hτ)).1 (hin σ τ hσ (abs_le.2 hτ)).2).1
  have hac1 : ContinuousOn a (Icc (-t₀) t₀) := hfc.comp (by fun_prop) (hmemball s hsabs)
  have hac2 : ContinuousOn a' (Icc (-t₀) t₀) := hfc.comp (by fun_prop) (hmemball (-s) hsneg)
  have hoffβ : ∀ σ : ℝ, |σ| ≤ s → σ ≠ 0 → ∀ τ ∈ Icc (-t₀) t₀,
      P ((σ : ℂ) + τ * Complex.I) ∉ H.betaSet := fun σ hσ hσ0 τ hτ hmem => by
    have hb := hmemball σ hσ τ hτ
    have := (hax _ (hPs _ hb)).2.1 hmem
    rw [show Ψ (P _) = _ from Ψ.right_inv (hΨ.target_eq ▸ hb)] at this
    simp [hσ0] at this
  have hnp : ∀ w ∈ (univ : Set ℝ) ×ˢ Icc (-t₀) t₀,
      ¬ IsPole φ (a w.2) (a' w.2) (circlePoint j w.1) := fun w hw hpole => by
    obtain ⟨hsrc, he⟩ := hpole
    have hβ : circlePoint j w.1 ∈ H.betaSet := mem_iUnion.2 ⟨j, mem_range_self _⟩
    rcases he with he | he
    · exact hoffβ s hsabs hs0.ne' w.2 hw.2
        (φ.injOn hsrc (hΨ.source_subset (hPs _ (hmemball s hsabs _ hw.2))) he ▸ hβ)
    · exact hoffβ (-s) hsneg (neg_ne_zero.2 hs0.ne') w.2 hw.2
        (φ.injOn hsrc (hΨ.source_subset (hPs _ (hmemball (-s) hsneg _ hw.2))) he ▸ hβ)
  have hFc : ContinuousOn F ((univ : Set ℝ) ×ˢ Icc (-t₀) t₀) := by
    refine (continuousOn_pairFunction (φ := φ) (c := c₀) hr hrt).comp
      (f := fun w : ℝ × ℝ => ((a w.2, a' w.2), circlePoint j w.1)) ?_
      fun w hw => ⟨by linarith [(hclose _ hw.2).1], by linarith [(hclose _ hw.2).2], hnp w hw⟩
    exact ((hac1.comp continuous_snd.continuousOn fun w hw => hw.2).prodMk
      (hac2.comp continuous_snd.continuousOn fun w hw => hw.2)).prodMk
        ((continuous_circlePoint j).comp continuous_fst).continuousOn
  have h00 : ((0, 0) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (-t₀) t₀ :=
    ⟨trivial, by linarith, ht₀.le⟩
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ.prod (convex_Icc (-t₀) t₀)).starConvex h00) h00 hFc
    fun w hw => pairFunction_ne_zero (hnp w hw)
  -- the winding at a point of a generator
  have hwind : ∀ θ, θ = θx ∨ θ = θy →
      (L (θ, t₀) - Complex.log (F (θ, t₀))) - (L (θ, -t₀) - Complex.log (F (θ, -t₀))) =
        (if circlePoint j θ = p then (1 : ℤ) else 0 : ℤ) * (2 * π * Complex.I) := by
    intro θ hθ
    have hLθ : ContinuousOn (fun τ => L (θ, τ)) (Icc (-t₀) t₀) :=
      hL.comp (by fun_prop) fun τ hτ => ⟨trivial, hτ⟩
    have hends : -t₀ ∈ Icc (-t₀) t₀ ∧ t₀ ∈ Icc (-t₀) t₀ :=
      ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
    by_cases hwp : circlePoint j θ = p
    · have hFθ : ∀ τ, F (θ, τ) = (a τ - c₀) / (a' τ - c₀) := fun τ => by
        simp only [hF, hwp]
        rw [pairFunction_of_le hr hps (by simp [← hc₀]; linarith), ← neg_div_neg_eq, neg_sub,
          neg_sub]
      have hR : Icc (-s) s ×ℂ Icc (-t₀) t₀ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz => by
        rw [← Complex.re_add_im z]
        exact hmemball _ (abs_le.2 hz.1) _ hz.2
      have hd : HasFDerivAt (fun z => f z - c₀) (fderiv ℝ f 0) 0 :=
        (((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasFDerivAt).sub_const _
      rw [if_pos hwp, hFθ, hFθ, Int.cast_one, one_mul]
      refine increment_quotient_eq (G := fun z => f z - c₀) (M := fun τ => L (θ, τ)) hs0 ht₀
        ((hfc.mono hR).sub continuousOn_const)
        (fun z hz hz0 => sub_ne_zero.2 (hfne z (hR hz) hz0))
        (by simp [hf, hP0, ← hc₀]) hd ?_ (fun τ hτ σ hσ => ?_) hLθ
        fun τ hτ => by rw [hexp (θ, τ) ⟨trivial, hτ⟩, hFθ]
      · rw [IndexAdditivity.im_conj_map_mul]
        simpa [hf, hPdef, Function.comp_def] using hΨ.det_pos 0 (Metric.mem_ball_self one_pos)
      · have h1 := (hsnear ⟨τ, hτ⟩ σ (abs_le.2 hσ)).trans_le (min_le_right _ _)
        have h2 := (hsnear ⟨τ, hτ⟩ (-s) hsneg).trans_le (min_le_right _ _)
        set b := f (τ * Complex.I)
        set g := f (((-s : ℝ) : ℂ) + τ * Complex.I)
        set g' := f ((σ : ℂ) + τ * Complex.I)
        have e1 : ‖g' - g‖ ≤ ‖g' - b‖ + ‖g - b‖ := by
          rw [show g' - g = (g' - b) - (g - b) by ring]; exact norm_sub_le _ _
        have e2 : ‖b - c₀‖ ≤ ‖g - c₀‖ + ‖g - b‖ := by
          rw [show b - c₀ = (g - c₀) - (g - b) by ring]; exact norm_sub_le _ _
        have e3 : g' - c₀ - (g - c₀) = g' - g := by ring
        show ‖g' - c₀ - (g - c₀)‖ < ‖g - c₀‖
        rw [e3]
        linarith [(hbpt τ hτ).2.2]
    · have hslit : ∀ τ ∈ Icc (-t₀) t₀, F (θ, τ) ∈ Complex.slitPlane := fun τ hτ =>
        pairFunction_mem_slitPlane fun hws _ => by
          have h1 := (hsq _ (hin s τ hsabs (abs_le.2 hτ)).1
            (hin s τ hsabs (abs_le.2 hτ)).2).2.2.2 θ hθ hws hwp
          have h2 := (hsq _ (hin (-s) τ hsneg (abs_le.2 hτ)).1
            (hin (-s) τ hsneg (abs_le.2 hτ)).2).2.2.2 θ hθ hws hwp
          set w := φ (circlePoint j θ)
          have e1 : ‖a τ - a' τ‖ ≤ ‖a τ - c₀‖ + ‖a' τ - c₀‖ := by
            rw [show a τ - a' τ = (a τ - c₀) - (a' τ - c₀) by ring]; exact norm_sub_le _ _
          have e2 : ‖w - c₀‖ ≤ ‖w - a' τ‖ + ‖a' τ - c₀‖ :=
            norm_sub_le_norm_sub_add_norm_sub w (a' τ) c₀
          linarith [norm_nonneg (w - c₀)]
      have := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc hLθ
        ((hFc.comp (f := fun τ => (θ, τ)) (by fun_prop) fun τ hτ => ⟨trivial, hτ⟩).clog hslit)
        (fun τ hτ => by
          rw [hexp (θ, τ) ⟨trivial, hτ⟩]
          exact (Complex.exp_log (Complex.slitPlane_ne_zero (hslit τ hτ))).symm) hends.1 hends.2
      simp only [Function.comp_apply] at this
      rw [if_neg hwp, Int.cast_zero, zero_mul]
      linear_combination this
  -- the two jumps
  set za : ℝ → ℂ := fun τ => (s : ℂ) + τ * Complex.I
  set zb : ℝ → ℂ := fun τ => ((-s : ℝ) : ℂ) + τ * Complex.I
  have hside : ∀ τ : {τ : ℝ // |τ| = t₀},
      ((n (P (za τ.1)) - n (P (zb τ.1)) : ℤ) : ℂ) * (2 * π * Complex.I) =
        (L (θx, τ.1) - Complex.log (F (θx, τ.1))) - (L (θy, τ.1) - Complex.log (F (θy, τ.1))) := by
    intro τ
    have hτI : τ.1 ∈ Icc (-t₀) t₀ := abs_le.1 τ.2.le
    have hτ0 : τ.1 ≠ 0 := fun h0 => by have := τ.2; rw [h0, abs_zero] at this; exact ht₀.ne this
    have hoff : ∀ σ : ℝ, |σ| ≤ s → σ ≠ 0 →
        P ((σ : ℂ) + τ.1 * Complex.I) ∉ H.alphaSet ∪ H.betaSet := by
      rintro σ hσ hσ0 (hm | hm)
      · have hb := hmemball σ hσ τ.1 hτI
        have := (hax _ (hPs _ hb)).1.1 hm
        rw [show Ψ (P _) = _ from Ψ.right_inv (hΨ.target_eq ▸ hb)] at this
        simp [hτ0] at this
      · exact hoffβ σ hσ hσ0 τ.1 hτI hm
    have hsym : φ.symm (a τ.1) = P (za τ.1) :=
      φ.left_inv (hΨ.source_subset (hPs _ (hmemball s hsabs τ.1 hτI)))
    have hsym' : φ.symm (a' τ.1) = P (zb τ.1) :=
      φ.left_inv (hΨ.source_subset (hPs _ (hmemball (-s) hsneg τ.1 hτI)))
    have hne : a τ.1 ≠ a' τ.1 := fun e => by
      have e1 := hPinj (hmemball s hsabs τ.1 hτI) (hmemball (-s) hsneg τ.1 hτI)
        (hsym.symm.trans ((congrArg φ.symm e).trans hsym'))
      have := congrArg Complex.re e1
      simp at this
      linarith
    have e := hform τ (a τ.1) (a' τ.1) hne ((hsnear τ s hsabs).trans_le (min_le_left _ _))
      ((hsnear τ (-s) hsneg).trans_le (min_le_left _ _))
      (hsym.symm ▸ fun hh => hh.elim (hoff s hsabs hs0.ne') (hsB τ).1)
      (hsym'.symm ▸ fun hh => hh.elim (hoff (-s) hsneg (neg_ne_zero.2 hs0.ne')) (hsB τ).2)
      (fun θ => L (θ, τ.1)) (hL.comp_continuous (by fun_prop) fun θ => ⟨trivial, hτI⟩)
      fun θ => hexp (θ, τ.1) ⟨trivial, hτI⟩
    rwa [hsym, hsym'] at e
  have hjj : (n (P (za t₀)) - n (P (zb t₀))) - (n (P (za (-t₀))) - n (P (zb (-t₀)))) =
      (if circlePoint j θx = p then (1 : ℤ) else 0) - if circlePoint j θy = p then 1 else 0 := by
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have e1 := hside τp
    have e2 := hside τm
    have e3 := hwind θx (.inl rfl)
    have e4 := hwind θy (.inr rfl)
    simp only [τp, τm] at e1 e2
    refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ h2 ?_)
    push_cast at e1 e2 e3 e4 ⊢
    linear_combination e1 - e2 + e3 - e4
  have hmemgen : ∀ (z : H.Generator) (θ : ℝ), circlePoint j θ ∈ z.1 →
      z.1.indicator 1 p = if circlePoint j θ = p then (1 : ℤ) else 0 := fun z θ hθ => by
    by_cases hm : p ∈ z.1
    · rw [indicator_of_mem hm, if_pos ((z.2.2.1 j).unique ⟨hθ, mem_range_self _⟩ ⟨hm, hj⟩)]
      rfl
    · rw [indicator_of_notMem hm, if_neg fun e : circlePoint j θ = p => hm (e ▸ hθ)]
  rw [hmemgen x θx hθx, hmemgen y θy hθy, ← hjj]
  -- back to the middles of the quarters
  have hval : ∀ (i : ZMod 4) (z : ℂ), z ∈ sector i →
      n (quadrantPoint (CornerChart.onUniv Ψ) i) = n (P z) := fun i z hz =>
    (CornerChart.apply_eq_quadrantPoint hn.1 hcross hz).symm
  have hn1 : ∀ σ τ : ℝ, |σ| ≤ s → |τ| ≤ t₀ → ‖(σ : ℂ) + τ * Complex.I‖ < 1 := fun σ τ h1 h2 => by
    simpa using (hsq _ (hin σ τ h1 h2).1 (hin σ τ h1 h2).2).1
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have htt : |t₀| ≤ t₀ ∧ |(-t₀)| ≤ t₀ := by simp [abs_of_pos ht₀]
  simp only [CornerChart.alternatingSum]
  rw [hval 0 (za t₀) ((Manifold3.mem_sector_iff _ _).2
      ⟨hn1 s t₀ hsabs htt.1, by simp [za, hs0], by simp [za, ht₀]⟩),
    hval 1 (zb t₀) ((Manifold3.mem_sector_iff _ _).2
      ⟨hn1 (-s) t₀ hsneg htt.1, by simp [zb, v1, hs0], by simp [zb, v1, ht₀]⟩),
    hval 2 (zb (-t₀)) ((Manifold3.mem_sector_iff _ _).2
      ⟨hn1 (-s) (-t₀) hsneg htt.2, by simp [zb, v2, hs0], by simp [zb, v2, ht₀]⟩),
    hval 3 (za (-t₀)) ((Manifold3.mem_sector_iff _ _).2
      ⟨hn1 s (-t₀) hsabs htt.2, by simp [za, v3, hs0], by simp [za, v3, ht₀]⟩)]
  ring

end BorderedFloer.DomainCorners
