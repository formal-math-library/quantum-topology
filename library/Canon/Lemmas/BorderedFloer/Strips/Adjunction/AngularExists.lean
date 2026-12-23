/-
An analytic bordered diagram has an angular field.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularProfile
import Canon.Lemmas.FloerAnalysis.IND.FiniteZeros

/-!
# Existence of angular fields

Every α-circle and every β-circle gets its left side, and every arc the side to which a profile
turns it near the puncture.  At another point at most one curve of each family passes, and the two
are transverse, so a constant field of a chart points to the chosen sides nearby.  A partition of
unity joins these to the turn by the profile, and the sum is then changed away from the curves and
the puncture to have finitely many zeros.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_isAngularField`: the field.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField
  BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- Some number is to prescribed sides of two independent vectors. -/
theorem exists_two_sides {va vb : ℂ} (hK : (conj va * vb).im ≠ 0) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) : ∃ C : ℂ, 0 < a * (conj va * C).im ∧ 0 < b * (conj vb * C).im := by
  set K := (conj va * vb).im with hKdef
  refine ⟨((-b * K : ℝ) : ℂ) * va + ((a * K : ℝ) : ℂ) * vb, ?_, ?_⟩
  · have : (conj va * (((-b * K : ℝ) : ℂ) * va + ((a * K : ℝ) : ℂ) * vb)).im = a * K * K := by
      simp [hKdef, Complex.mul_im, Complex.mul_re]
      ring
    rw [this]
    nlinarith [mul_self_pos.2 (mul_ne_zero ha hK)]
  · have : (conj vb * (((-b * K : ℝ) : ℂ) * va + ((a * K : ℝ) : ℂ) * vb)).im = b * K * K := by
      simp [hKdef, Complex.mul_im, Complex.mul_re]
      ring
    rw [this]
    nlinarith [mul_self_pos.2 (mul_ne_zero hb hK)]

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A side of a curve at one point is kept nearby in the chart there. -/
theorem eventually_side {c : Circle → S} (hc : Topology.IsEmbedding c) {x : S}
    (hsm : ∀ᶠ y in 𝓝 x, ∀ s, c s = y → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) {C : ℂ} {a : ℝ}
    (hC : ∀ s, c s = x → 0 < a * (conj (velocity c s) * C).im) :
    ∀ᶠ y in 𝓝 x, ∀ s, c s = y →
      0 < a * (conj (component (fun _ => velocity c s) (chartAt ℂ x) y) * C).im := by
  by_cases hx : x ∈ range c
  · obtain ⟨s₀, rfl⟩ := hx
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s₀
    set x := c (Circle.exp θ) with hxdef
    set g : ℝ → ℂ := fun t => chartAt ℂ x (c (Circle.exp t)) with hg
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
    have hev : ∀ᶠ t in 𝓝 θ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (Circle.exp t) ∧
        c (Circle.exp t) ∈ (chartAt ℂ x).source := by
      have hct : ContinuousAt (fun t : ℝ => c (Circle.exp t)) θ :=
        hc.continuous.continuousAt.comp Circle.exp.continuous.continuousAt
      filter_upwards [hct.tendsto.eventually hsm,
        hct.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
        with t ht hts using ⟨ht _ rfl, hts⟩
    have hd : ∀ᶠ t in 𝓝 θ,
        component (fun _ => velocity c (Circle.exp t)) (chartAt ℂ x) (c (Circle.exp t)) =
          deriv g t := by
      filter_upwards [hev] with t ht
      exact ((hasDerivAt_component_velocity ht.1 hψ ht.2).deriv).symm
    have hgc : ContDiffAt ℝ 1 g θ := by
      have h1 := ((hev.self_of_nhds.1).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).comp θ
        (contMDiff_circleExp (m := 1)).contMDiffAt
      exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
        (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).comp θ h1)
    have hcont : ContinuousAt (deriv g) θ :=
      (hgc.contDiffOn le_rfl (by simp)).elim fun u hu =>
        (((hu.2.mono interior_subset).continuousOn_deriv_of_isOpen isOpen_interior le_rfl)
          |>.continuousAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hu.1)))
    have hpos : ∀ᶠ t in 𝓝 θ, 0 < a * (conj (component (fun _ => velocity c (Circle.exp t))
        (chartAt ℂ x) (c (Circle.exp t))) * C).im := by
      have h0 : 0 < a * (conj (deriv g θ) * C).im := by
        rw [← hd.self_of_nhds, component_chartAt]
        exact hC _ rfl
      have := (continuousAt_const (y := a)).mul (Complex.continuous_im.continuousAt.comp
        ((Complex.continuous_conj.continuousAt.comp hcont).mul (continuousAt_const (y := C))))
      filter_upwards [this.preimage_mem_nhds (Ioi_mem_nhds h0), hd] with t ht htd
      rw [htd]
      exact ht
    have hS : {s | 0 < a * (conj (component (fun _ => velocity c s) (chartAt ℂ x) (c s)) * C).im}
        ∈ 𝓝 (Circle.exp θ) := by
      rw [← Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.map_nhds_eq
        Circle.exp.continuous.continuousAt]
      exact hpos
    obtain ⟨W, hW, hsub⟩ := mem_comap.1 (hc.nhds_eq_comap (Circle.exp θ) ▸ hS)
    filter_upwards [hW] with y hy s hs
    subst hs
    exact hsub hy
  · filter_upwards [(isCompact_range hc.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy s
      hs
    exact absurd ⟨s, hs⟩ hy

/-- A piece with constant component is to the side of its constant. -/
theorem im_conj_mul_localField {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (v : ℂ) (g : S → ℂ) {p : S} (hp : p ∈ φ.source) :
    (conj (component (fun _ => v) φ p) * g p).im =
      Complex.normSq (deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) *
        (conj v * localField φ g p).im := by
  rw [← im_conj_component_mul v (localField φ g) p, component_localField hφ g hp]

/-- The side of a piece is that of its component. -/
theorem side_localField {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (v : ℂ) (g : S → ℂ) {p : S} {ρ a : ℝ} {C : ℂ}
    (hρ : 0 ≤ ρ) (hg : g p = ρ * C)
    (h : p ∈ φ.source → ρ ≠ 0 → 0 < a * (conj (component (fun _ => v) φ p) * C).im) :
    0 ≤ a * (conj v * localField φ g p).im ∧
      (p ∈ φ.source → ρ ≠ 0 → 0 < a * (conj v * localField φ g p).im) := by
  by_cases hp : p ∈ φ.source
  · have e := im_conj_mul_localField hφ v g hp
    rw [hg, mul_left_comm, Complex.im_ofReal_mul] at e
    have hn : 0 < Complex.normSq (deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) :=
      Complex.normSq_pos.2 (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hφ
        (mem_chart_source ℂ p) hp)
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · simp [localField, hg]
    · have h' := mul_pos (lt_of_le_of_ne hρ hρ0.symm) (h hp hρ0)
      have h'' : 0 < a * (conj v * localField φ g p).im := by
        refine pos_of_mul_pos_right ?_ hn.le
        calc (0 : ℝ) < _ := h'
          _ = _ := by linear_combination a * e
      exact ⟨h''.le, fun _ _ => h''⟩
  · simp [localField, hp]

end Surface

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- At a point off the puncture a number is to the chosen sides of the curves through it. -/
theorem exists_point_sides {x : H.Surface} (hx : x ≠ H.puncture)
    {τ : Fin H.alphaCount ⊕ Fin (2 * k) → ℝ} (hτ : ∀ i, τ i ≠ 0) :
    ∃ C : ℂ, (∀ i s, alphaCurve H i s = x → 0 < τ i * (conj (velocity (alphaCurve H i) s) * C).im) ∧
      ∀ j s, H.beta j s = x → 0 < (conj (velocity (H.beta j) s) * C).im := by
  have hα : ∀ {i i' s s'}, alphaCurve H i s = x → alphaCurve H i' s' = x → i = i' ∧ s = s' := by
    intro i i' s s' h h'
    obtain rfl := eq_of_mem_range_alphaCurve H hx ⟨s, h⟩ ⟨s', h'⟩
    exact ⟨rfl, (alphaCurve_spec H i).1.injective (h.trans h'.symm)⟩
  have hβ : ∀ {j j' s s'}, H.beta j s = x → H.beta j' s' = x → j = j' ∧ s = s' := by
    intro j j' s s' h h'
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (H.circle_spec.2.2.1 hne) ⟨s, h⟩ ⟨s', h'⟩
    exact ⟨rfl, (H.circle_spec.1 j).1.isEmbedding.injective (h.trans h'.symm)⟩
  have hne : ∀ {v : ℂ}, v ≠ 0 → (conj v * (Complex.I * v)).im ≠ 0 := fun {v} hv => by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
    simpa using hv
  by_cases hA : ∃ i s, alphaCurve H i s = x
  · obtain ⟨i, s, his⟩ := hA
    have hva : velocity (alphaCurve H i) s ≠ 0 := ((alphaCurve_spec H i).2 s (his ▸ hx)).2
    by_cases hB : ∃ j u, H.beta j u = x
    · obtain ⟨j, u, hju⟩ := hB
      have hK : (conj (velocity (alphaCurve H i) s) * velocity (H.beta j) u).im ≠ 0 := by
        rcases i with i | i
        · exact H.transverse.1 i j s u (his.trans hju.symm)
        · exact H.transverse.2 i j s u (his.trans hju.symm)
      obtain ⟨C, h1, h2⟩ := exists_two_sides hK (hτ i) one_ne_zero
      refine ⟨C, fun i' s' h => ?_, fun j' s' h => ?_⟩
      · obtain ⟨rfl, rfl⟩ := hα his h
        exact h1
      · obtain ⟨rfl, rfl⟩ := hβ hju h
        simpa using h2
    · obtain ⟨C, h1, -⟩ := exists_two_sides (hne hva) (hτ i) one_ne_zero
      refine ⟨C, fun i' s' h => ?_, fun j u h => (hB ⟨j, u, h⟩).elim⟩
      obtain ⟨rfl, rfl⟩ := hα his h
      exact h1
  · by_cases hB : ∃ j u, H.beta j u = x
    · obtain ⟨j, u, hju⟩ := hB
      obtain ⟨C, h1, -⟩ := exists_two_sides
        (hne (velocity_ne_zero (H.circle_spec.1 j).1 u)) one_ne_zero one_ne_zero
      refine ⟨C, fun i s h => (hA ⟨i, s, h⟩).elim, fun j' s' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := hβ hju h
      simpa using h1
    · exact ⟨0, fun i s h => (hA ⟨i, s, h⟩).elim, fun j u h => (hB ⟨j, u, h⟩).elim⟩

/-- The image of a closed disc about the puncture. -/
theorem closedDisc_spec {r : ℝ} (hr : r < 1) :
    H.endChart.symm '' Metric.closedBall (0 : ℂ) r ⊆ H.endChart.source ∧
      IsClosed (H.endChart.symm '' Metric.closedBall (0 : ℂ) r) ∧
      ∀ p ∈ H.endChart.source, p ∈ H.endChart.symm '' Metric.closedBall (0 : ℂ) r ↔
        ‖H.endChart p‖ ≤ r := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ H.endChart.target :=
    H.endChart_spec.2.2.1 ▸ Metric.closedBall_subset_ball hr
  refine ⟨?_, ((isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono hsub)).isClosed, fun p hp => ⟨?_, fun h =>
      ⟨_, mem_closedBall_zero_iff.2 h, H.endChart.left_inv hp⟩⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact H.endChart.map_target (hsub hz)
  · rintro ⟨z, hz, rfl⟩
    rw [H.endChart.right_inv (hsub hz)]
    exact mem_closedBall_zero_iff.1 hz

/-- Off a disc about the puncture constant fields of charts are locally to the chosen sides. -/
theorem exists_local_sides {τ : Fin H.alphaCount ⊕ Fin (2 * k) → ℝ} (hτ : ∀ i, τ i ≠ 0)
    (x : H.Surface) :
    ∃ (C : ℂ) (U : Set H.Surface), IsOpen U ∧
      (x ∉ H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 4) → x ∈ U) ∧
      U ⊆ (chartAt ℂ x).source ∧
      Disjoint U (H.endChart.symm '' Metric.closedBall (0 : ℂ) (1 / 8)) ∧
      (∀ i s, alphaCurve H i s ∈ U → 0 < τ i * (conj (component
        (fun _ => velocity (alphaCurve H i) s) (chartAt ℂ x) (alphaCurve H i s)) * C).im) ∧
      ∀ j s, H.beta j s ∈ U → 0 < (conj (component (fun _ => velocity (H.beta j) s)
        (chartAt ℂ x) (H.beta j s)) * C).im := by
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  by_cases hxB : x ∈ H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 4)
  · exact ⟨0, ∅, isOpen_empty, fun h => absurd hxB h, empty_subset _, empty_disjoint _,
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have hx : x ≠ H.puncture := fun h => hxB (h ▸ ⟨hsrc, by simp [hctr]⟩)
  obtain ⟨C, hCa, hCb⟩ := exists_point_sides H hx hτ
  obtain ⟨hDs, hDc, hDn⟩ := closedDisc_spec H (r := 1 / 8) (by norm_num)
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i s, alphaCurve H i s = y → 0 < τ i * (conj (component
      (fun _ => velocity (alphaCurve H i) s) (chartAt ℂ x) y) * C).im :=
    eventually_all.2 fun i => eventually_side (alphaCurve_spec H i).1
      ((isOpen_compl_singleton.eventually_mem hx).mono fun y hy s hs =>
        ((alphaCurve_spec H i).2 s (hs ▸ hy)).1) (hCa i)
  have h2 : ∀ᶠ y in 𝓝 x, ∀ j s, H.beta j s = y → 0 < (1 : ℝ) * (conj (component
      (fun _ => velocity (H.beta j) s) (chartAt ℂ x) y) * C).im :=
    eventually_all.2 fun j => eventually_side (H.circle_spec.1 j).1.isEmbedding
      (Eventually.of_forall fun _ s _ => (H.circle_spec.1 j).1.contMDiff s)
      fun s hs => by simpa using hCb j s hs
  have hxD : x ∉ H.endChart.symm '' Metric.closedBall (0 : ℂ) (1 / 8) := fun h =>
    hxB ⟨hDs h, mem_ball_zero_iff.2 (((hDn x (hDs h)).1 h).trans_lt (by norm_num))⟩
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (h1.and (h2.and (eventually_and.2
    ⟨(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x),
      hDc.isOpen_compl.mem_nhds hxD⟩)))
  exact ⟨C, U, hUo, fun _ => hxU, fun y hy => (hU hy).2.2.1,
    disjoint_left.2 fun y hy => (hU hy).2.2.2, fun i s h => (hU h).1 i s rfl,
    fun j s h => by simpa using (hU h).2.1 j s rfl⟩

/-- The side of a sum of pieces along a velocity. -/
theorem side_add_sum {ι : Type*} (t : Finset ι) {v : ℂ} {a : ℝ} {w : ℂ} {W : ι → ℂ}
    (h0 : 0 ≤ a * (conj v * w).im) (hW : ∀ i ∈ t, 0 ≤ a * (conj v * W i).im)
    (hpos : 0 < a * (conj v * w).im ∨ ∃ i ∈ t, 0 < a * (conj v * W i).im) :
    0 < a * (conj v * (w + ∑ i ∈ t, W i)).im := by
  rw [mul_add, Complex.add_im, mul_add, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  rcases hpos with h | ⟨i, hi, h⟩
  · exact add_pos_of_pos_of_nonneg h (Finset.sum_nonneg hW)
  · exact add_pos_of_nonneg_of_pos h0 (Finset.sum_pos' hW ⟨i, hi, h⟩)

/-- A continuous field to the chosen sides of all curves that near the puncture is the turn. -/
theorem exists_sideField {f : ℂ → ℝ} (hf : IsEndProfile H f)
    {τ : Fin H.alphaCount ⊕ Fin (2 * k) → ℝ} (hτ : ∀ i, τ i ≠ 0)
    (hend : ∀ i s, alphaCurve H i s ≠ H.puncture → alphaCurve H i s ∈ H.endChart.source →
      0 < τ i * (conj (component (fun _ => velocity (alphaCurve H i) s) H.endChart
        (alphaCurve H i s)) *
        (spin f (H.endChart (alphaCurve H i s)) * H.endChart (alphaCurve H i s))).im) :
    ∃ V, IsContinuousField V ∧
      (∀ i s, alphaCurve H i s ≠ H.puncture →
        0 < τ i * (conj (velocity (alphaCurve H i) s) * V (alphaCurve H i s)).im) ∧
      (∀ j s, 0 < (conj (velocity (H.beta j) s) * V (H.beta j s)).im) ∧
      ∀ p ∈ H.endChart.source, ‖H.endChart p‖ ≤ 1 / 8 →
        component V H.endChart p = spin f (H.endChart p) * H.endChart p := by
  classical
  choose C U hUo hxU hUs hUD hUa hUb using exists_local_sides H hτ
  set B : Set H.Surface := H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 4) with hBdef
  have hBo : IsOpen B := H.endChart.isOpen_inter_preimage Metric.isOpen_ball
  set K : Set H.Surface := (H.alphaSet ∪ H.betaSet) \ B with hK
  have hKc : IsCompact K :=
    (((isClosed_alphaSet H).union (isClosed_betaSet H)).sdiff hBo).isCompact
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo fun x hx => mem_iUnion.2 ⟨x, hxU x hx.2⟩
  obtain ⟨ρ, hρ, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hKc
    (fun i : t => U i) (fun i => hUo i) (locallyFinite_of_finite _) fun x hx => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  -- the turn and the pieces
  set G : H.Surface → ℂ := H.endChart.source.indicator
    ((fun z => (bump (1 / 4) (1 / 2) z : ℂ) * spin f z * z) ∘ H.endChart) with hG
  have hgc0 : Continuous fun z => (bump (1 / 4) (1 / 2) z : ℂ) * spin f z * z := by
    have := (continuous_spin_mul hf
      (F := fun y => (bump (1 / 4) (1 / 2) y.2.2 : ℂ) * y.2.1) (by
        have hb := continuous_bump (1 / 4) (1 / 2)
        fun_prop)).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
    exact this
  have hGc := continuous_indicator_endChart H
    (f := fun z => (bump (1 / 4) (1 / 2) z : ℂ) * spin f z * z) hgc0
    (R := 1 / 2) (by norm_num) fun z hz => by
      rw [bump_eq_zero (by norm_num) hz]; simp
  set g : t → H.Surface → ℂ := fun i p => (ρ i p : ℂ) * C i with hg
  set W : t → H.Surface → ℂ := fun i => localField (chartAt ℂ (i : H.Surface)) (g i) with hW
  set V : H.Surface → ℂ := localField H.endChart G + fun p => ∑ i, W i p with hV
  have hVc : IsContinuousField V := by
    have h2 : IsContinuousField fun p => ∑ i, W i p := IsContinuousField.sum _ fun i _ => by
      refine isContinuousField_localField (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
      · exact ((Complex.continuous_ofReal.comp (ρ i).continuous).mul
          continuous_const).continuousOn
      · refine (closure_mono fun p hp => ?_).trans ((hρ i).trans (hUs i))
        simp only [Function.mem_support, hg] at hp ⊢
        exact fun h => hp (by simp [h])
    intro φ hφ
    refine ((isContinuousField_localField (endChart_mem H) hGc.1.continuousOn hGc.2 φ hφ).add
      (h2 φ hφ)).congr fun p _ => ?_
    rw [hV, component_add]
    rfl
  have hρU : ∀ {i : t} {p : H.Surface}, ρ i p ≠ 0 → p ∈ U i := fun {i p} h =>
    hρ i (subset_tsupport _ h)
  -- the sides along the curves
  have hside : ∀ (v : ℂ) (a : ℝ) (p : H.Surface),
      (∀ x, p ∈ U x → 0 < a * (conj (component (fun _ => v) (chartAt ℂ x) p) * C x).im) →
      (p ∈ H.endChart.source → 0 < a * (conj (component (fun _ => v) H.endChart p) *
        (spin f (H.endChart p) * H.endChart p)).im) →
      p ∈ H.alphaSet ∪ H.betaSet → 0 < a * (conj v * V p).im := by
    intro v a p hU hend' hmem
    have hG' : G p = ((if p ∈ H.endChart.source then bump (1 / 4) (1 / 2) (H.endChart p) else 0 :
        ℝ) : ℂ) * (spin f (H.endChart p) * H.endChart p) := by
      rw [hG, Set.indicator_apply]
      split_ifs <;> simp [mul_assoc]
    have h0 := side_localField (endChart_mem H) v G (a := a)
      (by split_ifs <;> simp [bump]) hG' fun hp _ => hend' hp
    have hi : ∀ i : t, 0 ≤ a * (conj v * W i p).im ∧
        (p ∈ (chartAt ℂ (i : H.Surface)).source → ρ i p ≠ 0 →
          0 < a * (conj v * W i p).im) := fun i =>
      side_localField (IsManifold.chart_mem_maximalAtlas (i : H.Surface)) v (g i)
        (ρ.nonneg i p) rfl fun _ h => hU i (hρU h)
    refine side_add_sum Finset.univ h0.1 (fun i _ => (hi i).1) ?_
    by_cases hp : p ∈ B
    · refine Or.inl (h0.2 hp.1 ?_)
      rw [if_pos hp.1, bump_eq_one (by norm_num) (mem_ball_zero_iff.1 hp.2).le]
      exact one_ne_zero
    · obtain ⟨i, hi'⟩ := ρ.exists_pos (show p ∈ K from ⟨hmem, hp⟩)
      exact Or.inr ⟨i, Finset.mem_univ i, (hi i).2 (hUs i (hρU hi'.ne')) hi'.ne'⟩
  refine ⟨V, hVc, fun i s hs => ?_, fun j s => ?_, fun p hps hp => ?_⟩
  · refine hside _ _ _ (fun x hx => hUa x i s hx) (hend i s hs) (Or.inl ?_)
    rcases i with i | i
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩))
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩)
  · simpa using hside (velocity (H.beta j) s) 1 (H.beta j s)
      (fun x hx => by simpa using hUb x j s hx)
      (fun h => absurd h (disjoint_left.1 (H.circle_spec.1 j).2 (mem_range_self s)))
      (Or.inr (mem_iUnion.2 ⟨j, mem_range_self s⟩))
  · obtain ⟨-, -, hDn⟩ := closedDisc_spec H (r := 1 / 8) (by norm_num)
    have hW0 : ∀ i, W i p = 0 := fun i => by
      have : ρ i p = 0 := by
        by_contra h
        exact disjoint_left.1 (hUD i) (hρU h) ((hDn p hps).2 hp)
      simp [hW, hg, localField, this]
    rw [hV, component_add, component_localField (endChart_mem H) G hps, hG,
      indicator_of_mem hps, Function.comp_apply, bump_eq_one (by norm_num) (by linarith),
      show component (fun p => ∑ i, W i p) H.endChart p = 0 by simp [component, hW0]]
    simp

/-- **There is an angular field.** -/
theorem exists_isAngularField : ∃ V, IsAngularField H V := by
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨f, hf⟩ := exists_isEndProfile H
  obtain ⟨σ, hσ0, hσ⟩ := exists_arc_side H hf
  obtain ⟨V, hVc, hα, hβ, hnear⟩ := exists_sideField H hf
    (τ := Sum.elim (fun _ => 1) σ) (by rintro (i | i) <;> simp [hσ0]) fun i s hs hsrc' => by
      rcases i with i | i
      · exact absurd hsrc' (disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self s))
      · exact hσ i s (fun h1 => hs (h1 ▸ (H.arc_spec.1 i).2.1)) hsrc'
  obtain ⟨hDs, hDc, hDn⟩ := closedDisc_spec H (r := 1 / 16) (by norm_num)
  -- finitely many zeros
  set O : Set H.Surface :=
    (H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 8)) ∪ {p | V p ≠ 0} with hO
  have hOo : IsOpen O := by
    refine (H.endChart.isOpen_inter_preimage Metric.isOpen_ball).union
      (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    filter_upwards [((hVc _ hm).continuousAt ((chartAt ℂ p).open_source.mem_nhds
      (mem_chart_source ℂ p))).eventually_ne (show component V (chartAt ℂ p) p ≠ 0 by
        rwa [component_chartAt]),
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq hqs
    exact fun h => hq ((component_eq_zero_iff hm V hqs).2 h)
  set F : Set H.Surface := H.alphaSet ∪ H.betaSet ∪
    H.endChart.symm '' Metric.closedBall (0 : ℂ) (1 / 16) with hFdef
  have hF : IsClosed F := ((isClosed_alphaSet H).union (isClosed_betaSet H)).union hDc
  have hFO : F ⊆ O := by
    rintro p ((hp | hp) | hp)
    · rcases eq_or_ne p H.puncture with rfl | hne
      · exact Or.inl ⟨hsrc, by simp [hctr]⟩
      obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hp hne
      exact Or.inr fun h => by simpa [h] using hα i s hne
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr fun h => by simpa [h] using hβ j s
    · exact Or.inl ⟨hDs hp, mem_ball_zero_iff.2
        (lt_of_le_of_lt ((hDn p (hDs hp)).1 hp) (by norm_num))⟩
  have hfin : {p ∈ O | V p = 0}.Finite := by
    refine (finite_singleton H.puncture).subset ?_
    rintro p ⟨hpO | hpO, hp0⟩
    · have h := hnear p hpO.1 (mem_ball_zero_iff.1 hpO.2).le
      rw [show component V H.endChart p = 0 by simp [component, hp0]] at h
      have hz : H.endChart p = 0 := (mul_eq_zero.1 h.symm).resolve_left fun e => by
        simpa [e] using norm_spin (f := f) (H.endChart p)
      exact H.endChart.injOn hpO.1 hsrc (hz.trans hctr.symm)
    · exact absurd hp0 hpO
  obtain ⟨V', hV'c, hV'0, hev⟩ := exists_finite_zeros hVc hF hOo hFO hfin
  have hαF : ∀ i s, alphaCurve H i s ∈ F := fun i s => Or.inl (Or.inl (by
    rcases i with i | i
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩))
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩)))
  have hcross : ∀ i s, alphaCurve H i s ≠ H.puncture →
      (conj (velocity (alphaCurve H i) s) * V' (alphaCurve H i s)).im ≠ 0 := fun i s hs h => by
    have h' := hα i s hs
    rw [← hev.self_of_nhdsSet _ (hαF i s), h, mul_zero] at h'
    exact lt_irrefl _ h'
  refine ⟨V', hV'c, hV'0, fun j s => ?_, fun i s => hcross (.inl i) s fun e => ?_,
    fun i s hs => hcross (.inr i) s fun e => ?_, 1 / 16, by norm_num, f, hf, fun p hp hr => ?_⟩
  · rw [hev.self_of_nhdsSet _ (Or.inl (Or.inr (mem_iUnion.2 ⟨j, mem_range_self s⟩)))]
    exact (hβ j s).ne'
  · exact disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self s)
      (show H.alpha i s ∈ H.endChart.source from (show H.alpha i s = H.puncture from e) ▸ hsrc)
  · exact hs ((H.arc_spec.1 i).1.injective ((show H.arc i s = H.puncture from e).trans
      (H.arc_spec.1 i).2.1.symm))
  · rw [component, hev.self_of_nhdsSet p (Or.inr ((hDn p hp).2 hr.le)), ← component,
      hnear p hp (hr.le.trans (by norm_num))]

end BorderedFloer.Strips.Adjunction
