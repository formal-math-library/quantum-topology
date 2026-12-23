/-
Domains of curves with the same ends differ by periodic domains.
-/
import Canon.Lemmas.BorderedFloer.DomainJump
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.Topology.LogPieces

/-!
# Domains of curves with the same ends

At a crossing the alternating sum of the domain of a curve is the difference of its jumps across
the β-circle on the two sides, which depends on the lift of the line over the circle through the
number of turns only, and equally on both sides.  So two curves with the same ends have domains
that differ by a periodic domain; they are non-negative, and near the puncture fixed by the
chords, so provincial admissibility leaves finitely many of them.

## Main results

* `BorderedFloer.DomainCorners.domain_nonneg`, `BorderedFloer.DomainCorners.domain_baseRay`.
* `BorderedFloer.DomainCorners.alternatingSum_eq`: the corners.
* `BorderedFloer.DomainCorners.isPeriodicDomain_sub`: the difference is periodic.
* `BorderedFloer.DomainCorners.finite_domains`: finitely many domains with given ends and chords.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DomainCorners

open DomainCount DomainJump ChartPair

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Off the curves a region is not countable. -/
theorem exists_mem_component {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) {B : Set H.Surface}
    (hB : B.Countable) :
    ∃ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, b ∉ B := by
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  set C := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hC : IsOpen C := ((DomainFiniteness.isClosed_alphaSet H).union
    (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn
  set e := chartAt ℂ a
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ a)))
    ((e.continuousAt_symm (e.map_source (mem_chart_source ℂ a))).preimage_mem_nhds
      (hC.mem_nhds (by rw [e.left_inv (mem_chart_source ℂ a)]; exact mem_connectedComponentIn ha))))
  set P : ℝ → H.Surface := fun s => e.symm (e a + (s : ℂ))
  have hmem : ∀ s ∈ Ioo 0 r, e a + (s : ℂ) ∈ Metric.ball (e a) r := fun s hs => by
    simpa [abs_of_pos hs.1] using hs.2
  by_contra! hall
  refine hr.not_ge (Cardinal.Real.Ioo_countable_iff.1 (MapsTo.countable_of_injOn (f := P) (t := B)
    (fun s hs => hall _ (hball (hmem s hs)).2) (fun s hs s' hs' he => ?_) hB))
  exact Complex.ofReal_injective (add_left_cancel
    (e.symm.injOn (hball (hmem s hs)).1 (hball (hmem s' hs')).1 he))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n : H.Surface → ℤ}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A domain is non-negative. -/
theorem domain_nonneg (hn : H.IsDomain u n) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    0 ≤ n a := by
  obtain ⟨hconst, B, hB, hnB⟩ := hn
  obtain ⟨b, hb, hbB⟩ := exists_mem_component ha hB
  rw [← hconst a ha b hb, hnB b fun h => h.elim (connectedComponentIn_subset _ _ hb) hbB]
  exact Nat.cast_nonneg _

/-- The domain of a curve vanishes at the basepoint. -/
theorem domain_baseRay (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    {a : H.Surface} (ha : a ∈ H.baseRay) : n a = 0 := by
  have ha' : a ∉ H.alphaSet ∪ H.betaSet := by
    rintro (h' | h')
    · exact (DomainFiniteness.baseRay_subset H ha).2 h'
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj (DomainFiniteness.baseRay_subset H ha).1
  obtain ⟨hconst, B, hB, hnB⟩ := hn
  obtain ⟨b, hb, hbB⟩ := exists_mem_component ha' hB
  rw [← hconst a ha' b hb, hnB b fun h' => h'.elim (connectedComponentIn_subset _ _ hb) hbB]
  have : u ⁻¹' {b} = ∅ := eq_empty_of_forall_notMem fun q hq =>
    h.avoids q ((show u q = b from hq) ▸ mem_biUnion ha hb)
  simp [this]

/-- The lift of a logarithm along a circle changes by one amount with each turn. -/
theorem eq_add_zsmul {L : ℝ → ℂ} {D : ℂ} (hD : ∀ θ, L (θ + 2 * π) = L θ + D) (θ : ℝ) (m : ℤ) :
    L (θ + m * (2 * π)) = L θ + m * D := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * π) = θ + (i : ℤ) * (2 * π) + 2 * π by push_cast; ring,
      hD, ih]
    push_cast; ring
  | pred i ih =>
    have := hD (θ + ((-i - 1 : ℤ) : ℝ) * (2 * π))
    rw [show θ + ((-i - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + ((-i : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, ih] at this
    push_cast at this ⊢
    linear_combination -this

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {J' : H.StructureFamily} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm' Pp' E' : Set X'} {u' : X' → H.Surface} {v' : X' → ℂ} {n' : H.Surface → ℤ}

/-- **Corners.** At a crossing the alternating sums of the domains of two curves with the same
ends are equal. -/
theorem alternatingSum_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x y ρs' Pm' Pp' E' u' v') (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : IsPositive J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, ℂ) J') (hpos' : IsPositive J')
    (hn : H.IsDomain u n) (hn' : H.IsDomain u' n') {p : H.Surface}
    (hp : p ∈ H.alphaSet ∩ H.betaSet) {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c) {q : ZMod 4 → H.Surface}
    (hq : ∀ i, q i ∈ cornerSet c i) :
    ∑ i : ZMod 4, (-1) ^ i.val * (n' - n) (q i) = 0 := by
  classical
  obtain ⟨htgt, hc0, hcax⟩ := hc
  set P : ℂ → H.Surface := fun z => ((c.symm z : (univ : Set H.Surface)) : H.Surface) with hP
  have hPc : ContinuousOn P (Metric.ball 0 1) :=
    continuous_subtype_val.comp_continuousOn (htgt ▸ c.continuousOn_symm)
  have hPinj : InjOn P (Metric.ball 0 1) := fun z hz z' hz' he =>
    c.symm.injOn (by simpa [htgt] using hz) (by simpa [htgt] using hz') (Subtype.ext he)
  have hoff : ∀ z ∈ Metric.ball (0 : ℂ) 1, z.re ≠ 0 → z.im ≠ 0 →
      P z ∉ H.alphaSet ∪ H.betaSet := fun z hz h1 h2 hu =>
    hu.elim (fun h3 => h2 ((hcax z hz).1.1 h3)) fun h3 => h1 ((hcax z hz).2.1 h3)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
  set φ := chartAt ℂ p with hφ
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hps))
  -- a square at the crossing
  obtain ⟨t₀, ht₀, ht₁, hsq⟩ : ∃ t₀ > (0 : ℝ), t₀ < 1 / 2 ∧ ∀ z : ℂ, |z.re| ≤ t₀ → |z.im| ≤ t₀ →
      P z ∈ φ.source ∧ ‖φ (P z) - φ p‖ < r / 16 ∧ (P z ∈ H.betaSet → P z ∈ range (H.beta j)) := by
    have hP0 : ContinuousAt P 0 :=
      hPc.continuousAt (Metric.ball_mem_nhds 0 one_pos)
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), P z ∈ φ.source ∧ ‖φ (P z) - φ p‖ < r / 16 ∧
        (P z ∈ H.betaSet → P z ∈ range (H.beta j)) := by
      refine hP0.eventually (p := fun a => a ∈ φ.source ∧ ‖φ a - φ p‖ < r / 16 ∧
        (a ∈ H.betaSet → a ∈ range (H.beta j))) ?_
      rw [show P 0 = p from hc0]
      refine (φ.open_source.eventually_mem hps).and (Eventually.and ?_
        (DomainFiniteness.eventually_mem_range_beta H hj))
      have := Metric.tendsto_nhds.1 (φ.continuousAt hps).tendsto (r / 16) (by linarith)
      simpa [dist_eq_norm] using this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨min (ε / 3) (1 / 3), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun z h1 h2 => hball z ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im z, min_le_left (ε / 3) (1 / 3)]
  have hin : ∀ z : ℂ, |z.re| ≤ t₀ → |z.im| ≤ t₀ → z ∈ Metric.ball (0 : ℂ) 1 := fun z h1 h2 => by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  -- the points of the circle over and under the crossing
  have hbpt : ∀ τ : ℝ, |τ| = t₀ → P (τ * Complex.I) ∈ range (H.beta j) ∧
      P (τ * Complex.I) ∉ H.alphaSet ∧ P (τ * Complex.I) ∈ φ.source ∧
      ‖φ (P (τ * Complex.I)) - φ p‖ < r / 16 := fun τ hτ => by
    obtain ⟨h1, h2, h3⟩ := hsq (τ * Complex.I) (by simp [ht₀.le]) (by simp [hτ])
    have hb := hin (τ * Complex.I) (by simp [ht₀.le]) (by simp [hτ])
    refine ⟨h3 ((hcax _ hb).2.2 (by simp)), fun hA => ?_, h1, h2⟩
    have := (hcax _ hb).1.1 hA
    simp at this
    rw [this, abs_zero] at hτ
    exact ht₀.ne hτ
  -- the lifts and the jumps of the two curves
  obtain ⟨Q, A, θx, θy, hQc, hQ, hAc, hA, hAx, hAy, hθx, hθy⟩ :=
    exists_lift (Strips.isSimpleCurve_of_isCurve h) j
  obtain ⟨Q', A', θx', θy', hQc', hQ', hAc', hA', hAx', hAy', hθx', hθy'⟩ :=
    exists_lift (Strips.isSimpleCurve_of_isCurve h') j
  have hjump := fun (τ : {τ : ℝ // |τ| = t₀}) =>
    exists_sub_eq_increment (Strips.isSimpleCurve_of_isCurve h) hJ hpos hQc hQ hAc hA hAx
      hAy hθx hθy hn (hbpt τ τ.2).1
      (hbpt τ τ.2).2.1 hr hrt (hbpt τ τ.2).2.2.1 (hbpt τ τ.2).2.2.2
  have hjump' := fun (τ : {τ : ℝ // |τ| = t₀}) =>
    exists_sub_eq_increment (Strips.isSimpleCurve_of_isCurve h') hJ' hpos' hQc' hQ' hAc' hA'
      hAx' hAy' hθx' hθy' hn' (hbpt τ τ.2).1
      (hbpt τ τ.2).2.1 hr hrt (hbpt τ τ.2).2.2.1 (hbpt τ τ.2).2.2.2
  choose ρ hρ B hB hform using hjump
  choose ρ' hρ' B' hB' hform' using hjump'
  set τp : {τ : ℝ // |τ| = t₀} := ⟨t₀, abs_of_pos ht₀⟩
  set τm : {τ : ℝ // |τ| = t₀} := ⟨-t₀, by rw [abs_neg, abs_of_pos ht₀]⟩
  -- a good width
  obtain ⟨s, hs, hsgood⟩ : ∃ s ∈ Ioc (0 : ℝ) t₀, ∀ τ : {τ : ℝ // |τ| = t₀}, τ = τp ∨ τ = τm →
      ∀ σ : ℝ, σ = s ∨ σ = -s → P ((σ : ℂ) + τ.1 * Complex.I) ∉ B τ ∪ B' τ ∧
        ‖φ (P ((σ : ℂ) + τ.1 * Complex.I)) - φ (P (τ.1 * Complex.I))‖ < min (ρ τ) (ρ' τ) := by
    have hnear : ∀ τ : {τ : ℝ // |τ| = t₀}, ∀ᶠ σ : ℝ in 𝓝 0,
        ‖φ (P ((σ : ℂ) + τ.1 * Complex.I)) - φ (P (τ.1 * Complex.I))‖ < min (ρ τ) (ρ' τ) :=
      fun τ => by
      have hz := hin (τ.1 * Complex.I) (by simp [ht₀.le]) (by simp [τ.2])
      have hc2 : ContinuousAt (fun σ : ℝ => φ (P ((σ : ℂ) + τ.1 * Complex.I))) 0 := by
        have hline : ContinuousAt (fun σ : ℝ => (σ : ℂ) + τ.1 * Complex.I) 0 := by fun_prop
        have hφP : ContinuousAt (fun z => φ (P z)) (τ.1 * Complex.I) :=
          ContinuousAt.comp (g := φ) (f := P) (φ.continuousAt (hbpt τ τ.2).2.2.1)
            (hPc.continuousAt (Metric.isOpen_ball.mem_nhds hz))
        exact ContinuousAt.comp_of_eq (g := fun z => φ (P z)) hφP hline (by simp)
      have := Metric.tendsto_nhds.1 hc2.tendsto (min (ρ τ) (ρ' τ)) (lt_min (hρ τ) (hρ' τ))
      simpa [dist_eq_norm] using this
    obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 ((hnear τp).and (hnear τm))
    set M := min (η / 2) t₀
    have hM : 0 < M := lt_min (half_pos hη) ht₀
    have hMt : M ≤ t₀ := min_le_right _ _
    have hbad : ∀ (τ : {τ : ℝ // |τ| = t₀}) (σ₀ : ℝ), |σ₀| = 1 →
        {s : ℝ | s ∈ Ioc 0 M ∧ P (((σ₀ * s : ℝ) : ℂ) + τ.1 * Complex.I) ∈ B τ ∪ B' τ}.Countable :=
      fun τ σ₀ hσ₀ => by
      refine MapsTo.countable_of_injOn (t := B τ ∪ B' τ)
        (f := fun s => P (((σ₀ * s : ℝ) : ℂ) + τ.1 * Complex.I)) (fun s hs => hs.2)
        (fun a ha b hb he => ?_) ((hB τ).union (hB' τ))
      have hmem : ∀ c ∈ Ioc (0 : ℝ) M,
          ((σ₀ * c : ℝ) : ℂ) + τ.1 * Complex.I ∈ Metric.ball (0 : ℂ) 1 := fun c hc => hin _
        (by simp [abs_mul, hσ₀, abs_of_pos hc.1, hc.2.trans hMt]) (by simp [τ.2])
      have := Complex.ofReal_injective (add_right_cancel (hPinj (hmem a ha.1) (hmem b hb.1) he))
      exact mul_left_cancel₀ (fun h0 => by simp [h0] at hσ₀) this
    obtain ⟨s, hsI, hsn⟩ : ∃ s ∈ Ioc (0 : ℝ) M, s ∉
        (({s : ℝ | s ∈ Ioc 0 M ∧ P (((1 * s : ℝ) : ℂ) + τp.1 * Complex.I) ∈ B τp ∪ B' τp} ∪
          {s : ℝ | s ∈ Ioc 0 M ∧ P (((-1 * s : ℝ) : ℂ) + τp.1 * Complex.I) ∈ B τp ∪ B' τp}) ∪
        ({s : ℝ | s ∈ Ioc 0 M ∧ P (((1 * s : ℝ) : ℂ) + τm.1 * Complex.I) ∈ B τm ∪ B' τm} ∪
          {s : ℝ | s ∈ Ioc 0 M ∧ P (((-1 * s : ℝ) : ℂ) + τm.1 * Complex.I) ∈ B τm ∪ B' τm})) := by
      by_contra! hall
      exact hM.not_ge (Cardinal.Real.Ioc_countable_iff.1
        ((((hbad _ 1 (by simp)).union (hbad _ (-1) (by simp))).union
          ((hbad _ 1 (by simp)).union (hbad _ (-1) (by simp)))).mono hall))
    refine ⟨s, ⟨hsI.1, hsI.2.trans hMt⟩, fun τ hτ σ hσ => ⟨fun hbadmem => hsn ?_, ?_⟩⟩
    · rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl
      · exact .inl (.inl ⟨hsI, by simpa using hbadmem⟩)
      · exact .inl (.inr ⟨hsI, by simpa using hbadmem⟩)
      · exact .inr (.inl ⟨hsI, by simpa using hbadmem⟩)
      · exact .inr (.inr ⟨hsI, by simpa using hbadmem⟩)
    · have hdist : dist σ 0 < η := by
        rw [Real.dist_eq, sub_zero]
        have hle : s ≤ η / 2 := hsI.2.trans (min_le_left _ _)
        rcases hσ with rfl | rfl
        · rw [abs_of_pos hsI.1]; linarith
        · rw [abs_neg, abs_of_pos hsI.1]; linarith
      rcases hτ with rfl | rfl
      exacts [(hηball hdist).1, (hηball hdist).2]
  -- the logarithms, continuous in the height
  set za : ℝ → ℂ := fun t => (s : ℂ) + t * Complex.I with hza
  set zb : ℝ → ℂ := fun t => ((-s : ℝ) : ℂ) + t * Complex.I with hzb
  set a : ℝ → ℂ := fun t => φ (P (za t)) with ha
  set a' : ℝ → ℂ := fun t => φ (P (zb t)) with ha'
  have hsabs : |s| ≤ t₀ := by rw [abs_of_pos hs.1]; exact hs.2
  have hzab : ∀ t ∈ Icc (-t₀) t₀, (|(za t).re| ≤ t₀ ∧ |(za t).im| ≤ t₀) ∧
      (|(zb t).re| ≤ t₀ ∧ |(zb t).im| ≤ t₀) := fun t ht => by
    have := abs_le.2 ht
    simp [hza, hzb, hsabs, this]
  set F : ℝ × ℝ → ℂ := fun w => pairFunction φ (φ p) r (a w.2) (a' w.2) (circlePoint j w.1) with hF
  have hnp : ∀ w ∈ (univ : Set ℝ) ×ˢ Icc (-t₀) t₀,
      ¬ IsPole φ (a w.2) (a' w.2) (circlePoint j w.1) := fun w hw hpole => by
    obtain ⟨hsrc, he⟩ := hpole
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzab w.2 hw.2
    have hβ : circlePoint j w.1 ∈ H.betaSet := mem_iUnion.2 ⟨j, mem_range_self _⟩
    rcases he with he | he
    · have e := φ.injOn hsrc (hsq _ h1 h2).1 he
      have := (hcax _ (hin _ h1 h2)).2.1 (show P _ ∈ H.betaSet from e ▸ hβ)
      simp [hza, hs.1.ne'] at this
    · have e := φ.injOn hsrc (hsq _ h3 h4).1 he
      have := (hcax _ (hin _ h3 h4)).2.1 (show P _ ∈ H.betaSet from e ▸ hβ)
      simp [hzb, hs.1.ne'] at this
  have hac : ∀ t ∈ Icc (-t₀) t₀, ‖a t - φ p‖ ≤ r / 8 ∧ ‖a' t - φ p‖ ≤ r / 8 := fun t ht => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzab t ht
    exact ⟨by linarith [(hsq _ h1 h2).2.1], by linarith [(hsq _ h3 h4).2.1]⟩
  have hcomp : ∀ {f : ℝ → ℂ}, Continuous f → (∀ t ∈ Icc (-t₀) t₀, |(f t).re| ≤ t₀ ∧
      |(f t).im| ≤ t₀) → ContinuousOn (fun t => φ (P (f t))) (Icc (-t₀) t₀) := fun hf hft =>
    φ.continuousOn.comp (hPc.comp hf.continuousOn fun t ht => hin _ (hft t ht).1 (hft t ht).2)
      fun t ht => (hsq _ (hft t ht).1 (hft t ht).2).1
  have hac1 : ContinuousOn a (Icc (-t₀) t₀) := hcomp (by fun_prop) fun t ht => (hzab t ht).1
  have hac2 : ContinuousOn a' (Icc (-t₀) t₀) := hcomp (by fun_prop) fun t ht => (hzab t ht).2
  have hFc : ContinuousOn F ((univ : Set ℝ) ×ˢ Icc (-t₀) t₀) := by
    refine (continuousOn_pairFunction (φ := φ) (c := φ p) hr hrt).comp
      (f := fun w : ℝ × ℝ => ((a w.2, a' w.2), circlePoint j w.1)) ?_
      fun w hw => ⟨(hac _ hw.2).1, (hac _ hw.2).2, hnp w hw⟩
    exact ((hac1.comp continuous_snd.continuousOn fun w hw => hw.2).prodMk
      (hac2.comp continuous_snd.continuousOn fun w hw => hw.2)).prodMk
        ((continuous_circlePoint j).comp continuous_fst).continuousOn
  have h00 : ((0, 0) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (-t₀) t₀ :=
    ⟨trivial, by linarith, ht₀.le⟩
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ.prod (convex_Icc (-t₀) t₀)).starConvex h00) h00 hFc
    fun w hw => pairFunction_ne_zero (hnp w hw)
  -- the change over a turn is one number
  have hper : ∀ w ∈ (univ : Set ℝ) ×ˢ Icc (-t₀) t₀,
      L (w.1 + 2 * π, w.2) - L w = L (2 * π, 0) - L (0, 0) := fun w hw => by
    have hshift : ∀ v : ℝ × ℝ, circlePoint j (v.1 + 2 * π) = circlePoint (H := H) j v.1 := fun v => by
      simp [circlePoint, Circle.exp_add, Circle.exp_two_pi]
    have hL' : ContinuousOn (fun v : ℝ × ℝ => L (v.1 + 2 * π, v.2))
        ((univ : Set ℝ) ×ˢ Icc (-t₀) t₀) :=
      hL.comp (by fun_prop) fun v hv => ⟨trivial, hv.2⟩
    have := Complex.log_sub_log_eq_of_isPreconnected (isPreconnected_univ.prod isPreconnected_Icc)
      hL' hL (fun v hv => by
        show Complex.exp (L (v.1 + 2 * π, v.2)) = _
        rw [hexp (v.1 + 2 * π, v.2) ⟨trivial, hv.2⟩, hexp v hv]
        simp only [hF, hshift v]) h00 hw
    simp only [zero_add] at this
    linear_combination this
  set D := L (2 * π, 0) - L (0, 0) with hD
  -- the ends of the two lifts differ by turns
  obtain ⟨mx, hmx⟩ : ∃ m : ℤ, θx' = θx + m * (2 * π) := Circle.exp_eq_exp.1
    ((H.circle_spec.1 j).1.isEmbedding.injective
      ((x.2.2.1 j).unique ⟨hθx', mem_range_self _⟩ ⟨hθx, mem_range_self _⟩))
  obtain ⟨my, hmy⟩ : ∃ m : ℤ, θy' = θy + m * (2 * π) := Circle.exp_eq_exp.1
    ((H.circle_spec.1 j).1.isEmbedding.injective
      ((y.2.2.1 j).unique ⟨hθy', mem_range_self _⟩ ⟨hθy, mem_range_self _⟩))
  have hside : ∀ τ : {τ : ℝ // |τ| = t₀}, τ = τp ∨ τ = τm →
      (((n' (P (za τ.1)) - n' (P (zb τ.1))) - (n (P (za τ.1)) - n (P (zb τ.1))) : ℤ) : ℂ) *
        (2 * π * Complex.I) = (mx - my) * D := by
    intro τ hτ
    have hτI : τ.1 ∈ Icc (-t₀) t₀ := abs_le.1 τ.2.le
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzab τ.1 hτI
    have hsym : φ.symm (a τ.1) = P (za τ.1) := φ.left_inv (hsq _ h1 h2).1
    have hsym' : φ.symm (a' τ.1) = P (zb τ.1) := φ.left_inv (hsq _ h3 h4).1
    obtain ⟨hg1, hg1'⟩ := hsgood τ hτ s (.inl rfl)
    obtain ⟨hg2, hg2'⟩ := hsgood τ hτ (-s) (.inr rfl)
    have hτ0 : τ.1 ≠ 0 := fun h0 => by have := τ.2; rw [h0, abs_zero] at this; exact ht₀.ne this
    have hne : a τ.1 ≠ a' τ.1 := fun e => by
      have e1 := hPinj (hin _ h1 h2) (hin _ h3 h4) (φ.injOn (hsq _ h1 h2).1 (hsq _ h3 h4).1 e)
      have := congrArg Complex.re e1
      simp [hza, hzb] at this
      linarith [hs.1]
    have ho1 := hoff _ (hin _ h1 h2) (by simp [hza, hs.1.ne']) (by simp [hza, hτ0])
    have ho2 := hoff _ (hin _ h3 h4) (by simp [hzb, hs.1.ne']) (by simp [hzb, hτ0])
    set Lτ : ℝ → ℂ := fun θ => L (θ, τ.1)
    have hLτ : Continuous Lτ := hL.comp_continuous (by fun_prop) fun θ => ⟨trivial, hτI⟩
    have hLe : ∀ θ, Complex.exp (Lτ θ) =
        pairFunction φ (φ p) r (a τ.1) (a' τ.1) (circlePoint j θ) := fun θ =>
      hexp (θ, τ.1) ⟨trivial, hτI⟩
    have e := hform τ (a τ.1) (a' τ.1) hne (hg1'.trans_le (min_le_left _ _))
      (hg2'.trans_le (min_le_left _ _))
      (hsym.symm ▸ fun hh => hh.elim ho1 fun hh => hg1 (.inl hh))
      (hsym'.symm ▸ fun hh => hh.elim ho2 fun hh => hg2 (.inl hh)) Lτ hLτ hLe
    have e' := hform' τ (a τ.1) (a' τ.1) hne (hg1'.trans_le (min_le_right _ _))
      (hg2'.trans_le (min_le_right _ _))
      (hsym.symm ▸ fun hh => hh.elim ho1 fun hh => hg1 (.inr hh))
      (hsym'.symm ▸ fun hh => hh.elim ho2 fun hh => hg2 (.inr hh)) Lτ hLτ hLe
    rw [hsym, hsym'] at e e'
    have hturn : ∀ θ, Lτ (θ + 2 * π) = Lτ θ + D := fun θ => by
      have := hper (θ, τ.1) ⟨trivial, hτI⟩
      linear_combination this
    have hcx : circlePoint (H := H) j θx' = circlePoint j θx :=
      (x.2.2.1 j).unique ⟨hθx', mem_range_self _⟩ ⟨hθx, mem_range_self _⟩
    have hcy : circlePoint (H := H) j θy' = circlePoint j θy :=
      (y.2.2.1 j).unique ⟨hθy', mem_range_self _⟩ ⟨hθy, mem_range_self _⟩
    rw [hcx, hcy, hmx, hmy, eq_add_zsmul hturn, eq_add_zsmul hturn] at e'
    push_cast at e e' ⊢
    linear_combination e' - e
  have hjj : (n' (P (za t₀)) - n' (P (zb t₀))) - (n (P (za t₀)) - n (P (zb t₀))) =
      (n' (P (za (-t₀))) - n' (P (zb (-t₀)))) - (n (P (za (-t₀))) - n (P (zb (-t₀)))) := by
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    exact_mod_cast mul_right_cancel₀ h2 ((hside τp (.inl rfl)).trans (hside τm (.inr rfl)).symm)
  -- back to the four given points
  have hval : ∀ (i : ZMod 4) (z : ℂ), z ∈ sector i → n (q i) = n (P z) ∧ n' (q i) = n' (P z) :=
    fun i z hz => by
    have hsub : P '' sector i ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact hoff w (Manifold3.sector_subset_ball i hw) (Manifold3.re_ne_zero_of_mem_sector hw)
        (Manifold3.im_ne_zero_of_mem_sector hw)
    have hpc : IsPreconnected (P '' sector i) := (Manifold3.convex_sector i).isPreconnected.image _
      (hPc.mono (Manifold3.sector_subset_ball i))
    have hmem : q i ∈ P '' sector i := hq i
    have hcomp := hpc.subset_connectedComponentIn (mem_image_of_mem P hz) hsub hmem
    exact ⟨hn.1 _ (hsub (mem_image_of_mem P hz)) _ hcomp,
      hn'.1 _ (hsub (mem_image_of_mem P hz)) _ hcomp⟩
  have hsn : ∀ z : ℂ, |z.re| ≤ t₀ → |z.im| ≤ t₀ → ‖z‖ < 1 := fun z h1 h2 => by
    simpa using hin z h1 h2
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have hzp := hzab t₀ ⟨by linarith, le_rfl⟩
  have hzm := hzab (-t₀) ⟨le_rfl, by linarith⟩
  have q0 := hval 0 (za t₀) ((Manifold3.mem_sector_iff _ _).2
    ⟨hsn _ hzp.1.1 hzp.1.2, by simp [hza, hs.1], by simp [hza, ht₀]⟩)
  have q1 := hval 1 (zb t₀) ((Manifold3.mem_sector_iff _ _).2
    ⟨hsn _ hzp.2.1 hzp.2.2, by simp [hzb, v1, hs.1], by simp [hzb, v1, ht₀]⟩)
  have q2 := hval 2 (zb (-t₀)) ((Manifold3.mem_sector_iff _ _).2
    ⟨hsn _ hzm.2.1 hzm.2.2, by simp [hzb, v2, hs.1], by simp [hzb, v2, ht₀]⟩)
  have q3 := hval 3 (za (-t₀)) ((Manifold3.mem_sector_iff _ _).2
    ⟨hsn _ hzm.1.1 hzm.1.2, by simp [hza, v3, hs.1], by simp [hza, v3, ht₀]⟩)
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Pi.sub_apply, v1, v2, v3, q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2,
    show (0 : ZMod 4).val = 0 from rfl]
  linear_combination hjj

/-- **Domains of curves with the same ends differ by periodic domains.** -/
theorem isPeriodicDomain_sub (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (h' : H.IsEmbeddedCurve J' x y ρs' Pm' Pp' E' u' v') (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : IsPositive J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, ℂ) J') (hpos' : IsPositive J')
    (hn : H.IsDomain u n) (hn' : H.IsDomain u' n') : H.IsPeriodicDomain (n' - n) := by
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_, fun p hp c hc q hq =>
    alternatingSum_eq h h' hJ hpos hJ' hpos' hn hn' hp hc hq⟩
  · rw [← compl_eq_univ_sdiff] at hb
    simp [hn.1 a ha.2 b hb, hn'.1 a ha.2 b hb]
  · simp [domain_baseRay h hn ha, domain_baseRay h' hn' ha]

/-- **Finitely many domains.**  In a provincially admissible diagram the domains of the curves
between two generators with given chords, for the structures split over a neighbourhood of the
puncture, are finitely many up to their values on the curves. -/
theorem finite_domains (hadm : H.IsProvinciallyAdmissible) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    let 𝒟 := {n : H.Surface → ℤ | ∃ J ∈ H.structuresSplitOver V, ∃ (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ), H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n}
    ∃ s ⊆ 𝒟, s.Finite ∧ ∀ n ∈ 𝒟, ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  intro 𝒟
  refine DomainFiniteness.finite_nonneg_domains H hadm ?_ ?_ ?_
  · rintro n ⟨J, -, X, _, _, Pm, Pp, E, u, v, -, hn⟩ a ha
    exact domain_nonneg hn ha
  · rintro n ⟨J, hJ, X, _, _, Pm, Pp, E, u, v, hc, hn⟩ n'
      ⟨J', hJ', X', _, _, Pm', Pp', E', u', v', hc', hn'⟩ a ha
    obtain ⟨s, t, hs, ht, rfl, hoff⟩ :=
      EastInfinity.exists_polar ha.1 fun e => ha.2 (e ▸ Or.inl (Or.inl rfl))
    rw [EastInfinity.domain_eq_chordCount hc hV
        (fun s hs b hb w => (hJ.2 s hs).2 b hb w) hn hs ht (hoff ha.2),
      EastInfinity.domain_eq_chordCount hc' hV
        (fun s hs b hb w => (hJ'.2 s hs).2 b hb w) hn' hs ht (hoff ha.2)]
  · rintro n ⟨J, hJ, X, _, _, Pm, Pp, E, u, v, hc, hn⟩ n'
      ⟨J', hJ', X', _, _, Pm', Pp', E', u', v', hc', hn'⟩
    exact isPeriodicDomain_sub hc hc' hJ.1 (fun s hs b w hw => (hJ.2 s hs).1 b w hw) hJ'.1
      (fun s hs b w hw => (hJ'.2 s hs).1 b w hw) hn hn'

end BorderedFloer.DomainCorners
