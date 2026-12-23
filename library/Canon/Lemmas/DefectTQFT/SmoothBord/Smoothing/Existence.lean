import Canon.Lemmas.Analysis.SubspaceCutoff
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.LowerBound

/-!
# Existence of smoothed barycentric coordinates

A `C¹` triangulation of a compact manifold with boundary has smoothed barycentric coordinates, so
its dual has smooth strata.  They extend smoothed coordinates that are given near a subcomplex which
contains the boundary.

The given coordinates are joined to smooth approximations of the barycentric coordinates by a
cut-off which is a function of these approximations: it depends only on the sums of the coordinates
that vanish on the subcomplex, so it changes slowly in the directions that matter.

## Main results

* `TriangulationB.IsOfClass.exists_isSmoothed`: existence of smoothed coordinates.
-/

open Set Filter Topology Metric AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {x : M} {c : Fin T.numVertices → ℝ}
  {γ : ℝ → M} {l l' : M → Fin T.numVertices → ℝ} {ε η : ℝ}

/-- The conditions at a point concern the values of `l` near the point. -/
theorem IsSmoothedAt.congr_of_eventuallyEq (h : T.IsSmoothedAt ε l x) (hl : l' =ᶠ[𝓝 x] l) :
    T.IsSmoothedAt ε l' x where
  norm_sub_lt := by
    rw [hl.self_of_nhds]
    exact h.norm_sub_lt
  deriv_pos c h0 h1 h2 γ hγ := by
    refine (h.deriv_pos c h0 h1 h2 γ hγ).trans_eq (EventuallyEq.deriv_eq ?_)
    filter_upwards [(tendsto_of_eventually_coordinates hγ).eventually hl] with a ha
    rw [ha]

/-- In a direction in which `l` nearly grows as the coordinates do, it grows. -/
theorem sq_norm_div_two_le {d : Fin T.numVertices → ℝ} (hη : T.numVertices * η ≤ 1 / 2)
    (hd : ‖d - c‖ ≤ η * ‖c‖) : ‖c‖ ^ 2 / 2 ≤ ∑ v, c v * d v := by
  have h1 := (abs_le.1 (abs_sum_mul_le c (d - c))).1
  have h2 : ∑ v, c v * (d - c) v = ∑ v, c v * d v - ∑ v, c v * c v := by
    simp [mul_sub, Finset.sum_sub_distrib]
  have h3 : ‖c‖ ^ 2 ≤ ∑ v, c v * c v := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 ?_ |>.trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun v _ => mul_self_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun v => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v => c v * c v)
      (fun v _ => mul_self_nonneg _) (Finset.mem_univ v))
  have h4 : (T.numVertices : ℝ) * (‖c‖ * ‖d - c‖) ≤ ‖c‖ ^ 2 / 2 := by
    calc (T.numVertices : ℝ) * (‖c‖ * ‖d - c‖) ≤ T.numVertices * (‖c‖ * (η * ‖c‖)) := by gcongr
      _ = T.numVertices * η * ‖c‖ ^ 2 := by ring
      _ ≤ 1 / 2 * ‖c‖ ^ 2 := by gcongr
      _ = ‖c‖ ^ 2 / 2 := by ring
  linarith

variable [ChartedSpace H M]

/-- **Existence of smoothed coordinates.**  Let `T` be a `C¹` triangulation of a compact manifold
`M` with boundary, let some of its simplices cover the boundary, and let smoothed coordinates be
given near these simplices.  Then there are smoothed coordinates on all of `M` that agree with the
given ones near these simplices. -/
theorem IsOfClass.exists_isSmoothed [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (hT : T.IsOfClass I 1) (hε : 0 < ε) {B : Set (Finset (Fin T.numVertices))}
    (hB : I.boundary M ⊆ ⋃ s ∈ B, T.simplex s) {U : Set M} (hU : IsOpen U)
    (hBU : ⋃ s ∈ B, T.simplex s ⊆ U) {l₀ : M → Fin T.numVertices → ℝ}
    (h₀ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l₀ x)
    (h₀' : ∀ x ∈ U, T.IsSmoothedAt ε l₀ x) :
    ∃ l, T.IsSmoothed I ε l ∧ ∀ x ∈ ⋃ s ∈ B, T.simplex s, l =ᶠ[𝓝 x] l₀ := by
  classical
  have := T.compactSpace
  let q : Finset (Fin T.numVertices) → M → ℝ := fun s x => ∑ v ∈ sᶜ, coordinates T x v
  have hq : ∀ s, Continuous (q s) := fun s => continuous_finsetSum _ fun v _ =>
    (continuous_apply v).comp continuous_coordinates
  have hnn : ∀ x v, 0 ≤ coordinates T x v := fun x v => by
    obtain ⟨s, -, hs⟩ := exists_coordinates_mem (T := T) x
    exact hs.1.1 v
  have hqs : ∀ {s x}, x ∈ T.simplex s → q s x = 0 := fun {s x} hx =>
    Finset.sum_eq_zero fun v hv => (mem_simplex_iff.1 hx).2 v (Finset.mem_compl.1 hv)
  -- the given coordinates are defined up to the distance `4 * δ`
  obtain ⟨δ, hδ, hδε, hδU⟩ : ∃ δ > 0, 4 * δ ≤ ε ∧ ∀ s ∈ B, ∀ x, x ∉ U → 4 * δ ≤ q s x := by
    obtain ⟨d, hd, h⟩ := exists_forall_le_sum_compl hU hBU
    exact ⟨min d ε / 4, by positivity, by linarith [min_le_right d ε], fun s hs x hx => by
      linarith [min_le_left d ε, h s hs x hx]⟩
  -- a lower bound for the growth of the given coordinates
  let R : Set M := ⋃ s ∈ B, {x | q s x ≤ 3 * δ}
  have hR : IsClosed R := B.toFinite.isClosed_biUnion fun s _ =>
    isClosed_le (hq s) continuous_const
  have hRU : R ⊆ U := fun x hx => by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
    by_contra h
    have h1 := hδU s hs x h
    have h2 : q s x ≤ 3 * δ := hx
    linarith
  obtain ⟨κ, hκ, hκR⟩ := hT.exists_forall_le_deriv hR.isCompact hε
    (fun x hx => (h₀ x (hRU hx)).of_le (by simp)) fun x hx => h₀' x (hRU hx)
  obtain ⟨Ψ, hΨ, hΨI, hΨ0, hΨ1, hΨc⟩ := exists_contDiff_subspaceCutoff B hδ
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Fin T.numVertices → ℝ)
    2).exists_bound_of_continuousOn (hΨ.continuous_fderiv (by simp)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (mem_closedBall_self zero_le_two))
  set N : ℝ := (T.numVertices : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set μ := min κ (1 / 2) with hμ
  have hμ0 : 0 < μ := lt_min hκ one_half_pos
  obtain ⟨η, hη, hηN, hηD⟩ : ∃ η > 0, N * η ≤ 1 / 2 ∧ D * η * (N * (2 * ε)) ≤ μ / 2 := by
    have hc1 : Tendsto (fun η : ℝ => N * η) (𝓝 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => N * η := by fun_prop
      simpa using this.tendsto 0
    have hc2 : Tendsto (fun η : ℝ => D * η * (N * (2 * ε))) (𝓝 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => D * η * (N * (2 * ε)) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨η, hη, hη0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      ((hc1.eventually_le_const one_half_pos).and (hc2.eventually_le_const (half_pos hμ0)))).and
        self_mem_nhdsWithin).exists
    exact ⟨η, hη0, hη⟩
  obtain ⟨δ', hδ', hδ'ε, hδ'1, hδ'N⟩ : ∃ δ' > 0, δ' < ε ∧ δ' ≤ 1 ∧ N * δ' ≤ δ / 4 := by
    have hc : Tendsto (fun η : ℝ => N * η) (𝓝 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => N * η := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨η, hη, hη0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      ((eventually_lt_nhds hε).and ((eventually_le_nhds one_pos).and
        (hc.eventually_le_const (show 0 < δ / 4 by positivity))))).and self_mem_nhdsWithin).exists
    exact ⟨η, hη0, hη⟩
  let K : Set M := {x | ∀ s ∈ B, δ / 2 ≤ q s x}
  have hK : IsClosed K := by
    have : K = ⋂ s ∈ B, {x | δ / 2 ≤ q s x} := by
      ext
      simp [K]
    rw [this]
    exact isClosed_biInter fun s _ => isClosed_le continuous_const (hq s)
  have hKI : ∀ x ∈ K, I.IsInteriorPoint x := fun x hx =>
    (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hB h)
      have := hx s hs
      rw [hqs hxs] at this
      linarith
  obtain ⟨l₁, hl₁⟩ := hT.exists_smoothing hK hKI hε hδ' hη
  have hsum : ∀ x ∈ K, ∀ s, |∑ v ∈ sᶜ, l₁ x v - q s x| ≤ δ / 4 := fun x hx s => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ δ'
      fun v _ => (norm_le_pi_norm (l₁ x - coordinates T x) v).trans (hl₁ x hx).2.1).trans ?_)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ?_ hδ'.le).trans hδ'N
    rw [hN]
    exact_mod_cast (Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin _)
  let l : M → Fin T.numVertices → ℝ := fun x =>
    if x ∈ K then (1 - Ψ (l₁ x)) • l₀ x + Ψ (l₁ x) • l₁ x else l₀ x
  -- near the simplices of `B` the coordinates are the given ones
  have hnear : ∀ x, (∃ s ∈ B, q s x < 3 / 4 * δ) → x ∈ U ∧ l =ᶠ[𝓝 x] l₀ := by
    rintro x ⟨s, hs, hx⟩
    refine ⟨by_contra fun h => by linarith [hδU s hs x h], ?_⟩
    filter_upwards [((hq s).tendsto x).eventually_lt_const hx] with y hy
    by_cases hyK : y ∈ K
    · have := (abs_le.1 (hsum y hyK s)).2
      simp only [l, if_pos hyK, hΨ0 (l₁ y) s hs (by linarith), sub_zero, one_smul, zero_smul,
        add_zero]
    · exact if_neg hyK
  have hKnhds : ∀ x, (∀ s ∈ B, 3 / 4 * δ ≤ q s x) → K ∈ 𝓝 x := fun x hx => by
    have : ∀ᶠ y in 𝓝 x, ∀ s, s ∈ B → δ / 2 ≤ q s y := eventually_all.2 fun s => by
      by_cases hs : s ∈ B
      · exact (((hq s).tendsto x).eventually_const_lt (show δ / 2 < q s x by
          linarith [hx s hs])).mono fun y hy _ => hy.le
      · exact Eventually.of_forall fun _ h => absurd h hs
    exact this
  -- far from them they are the smooth approximations
  have hfar : ∀ x, (∀ s ∈ B, 3 * δ < q s x) → l =ᶠ[𝓝 x] l₁ := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ s, s ∈ B → 3 * δ < q s y := eventually_all.2 fun s => by
      by_cases hs : s ∈ B
      · exact (((hq s).tendsto x).eventually_const_lt (hx s hs)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun _ h => absurd h hs
    filter_upwards [h1, hKnhds x fun s hs => by linarith [hx s hs]] with y hy hyK
    have : Ψ (l₁ y) = 1 := hΨ1 _ fun s hs => by
      linarith [hy s hs, (abs_le.1 (hsum y hyK s)).1]
    simp only [l, if_pos hyK, this, sub_self, zero_smul, one_smul, zero_add]
  have hbetween : ∀ x, (∀ s ∈ B, 3 / 4 * δ ≤ q s x) →
      l =ᶠ[𝓝 x] fun y => (1 - Ψ (l₁ y)) • l₀ y + Ψ (l₁ y) • l₁ y := fun x hx => by
    filter_upwards [hKnhds x hx] with y hy
    exact if_pos hy
  -- the directional derivatives of the approximations
  have hderiv : ∀ x ∈ K, ∀ c : Fin T.numVertices → ℝ, (∀ v, c v ≠ 0 → ε ≤ coordinates T x v) →
      ∀ γ : ℝ → M, (∀ᶠ a in 𝓝 0, coordinates T (γ a) = coordinates T x + a • c) →
        ∃ d, HasDerivAt (fun a => l₁ (γ a)) d 0 ∧ ‖d - c‖ ≤ η * ‖c‖ := fun x hx c hc γ hγ => by
    obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le ((hl₁ x hx).1.of_le (by simp))
    have hd := hasDerivAt_of_forall_eventually hL (c := c) (fun v hv => by
      by_contra h
      exact absurd (hc v h) (by rw [hv]; exact not_le.2 hε)) hγ
    refine ⟨_, hd, norm_sub_le_of_eventually hη.le hγ hd ?_⟩
    have h1 : Tendsto (fun a => (γ a, x)) (𝓝 0) (𝓝 (x, x)) :=
      (tendsto_of_eventually_coordinates hγ).prodMk_nhds tendsto_const_nhds
    filter_upwards [hγ, h1.eventually (hl₁ x hx).2.2] with a ha ha'
    have := ha' fun v hv => by
      by_cases h : c v = 0
      · simp [ha, h]
      · exact absurd (hc v h) (not_le.2 hv)
    rwa [ha, add_sub_cancel_left] at this
  have hclose : ∀ x, (∀ s ∈ B, 3 / 4 * δ ≤ q s x) → ‖l₁ x - coordinates T x‖ < ε := fun x hx =>
    (hl₁ x (mem_of_mem_nhds (hKnhds x hx))).2.1.trans_lt hδ'ε
  -- the three kinds of points
  have hcases : ∀ x, (x ∈ U ∧ l =ᶠ[𝓝 x] l₀) ∨ (x ∈ K ∧ ‖l₁ x - coordinates T x‖ < ε ∧
      l =ᶠ[𝓝 x] l₁) ∨ (x ∈ K ∧ ‖l₁ x - coordinates T x‖ < ε ∧ x ∈ R ∧
        l =ᶠ[𝓝 x] fun y => (1 - Ψ (l₁ y)) • l₀ y + Ψ (l₁ y) • l₁ y) := fun x => by
    by_cases h1 : ∃ s ∈ B, q s x < 3 / 4 * δ
    · exact Or.inl (hnear x h1)
    push Not at h1
    have hxK := mem_of_mem_nhds (hKnhds x h1)
    by_cases h2 : ∀ s ∈ B, 3 * δ < q s x
    · exact Or.inr (Or.inl ⟨hxK, hclose x h1, hfar x h2⟩)
    · push Not at h2
      obtain ⟨s, hs, h2⟩ := h2
      exact Or.inr (Or.inr ⟨hxK, hclose x h1, mem_biUnion hs h2, hbetween x h1⟩)
  refine ⟨l, ⟨fun x => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · rcases hcases x with ⟨hx, h⟩ | ⟨hx, -, h⟩ | ⟨hx, -, hxR, h⟩
    · exact (h₀ x hx).congr_of_eventuallyEq h
    · exact (hl₁ x hx).1.congr_of_eventuallyEq h
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ h
      have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Ψ (l₁ y)) x :=
        hΨ.contDiffAt.contMDiffAt.comp x (hl₁ x hx).1
      exact ((contMDiffAt_const.sub h1).smul (h₀ x (hRU hxR))).add (h1.smul (hl₁ x hx).1)
  · rcases hcases x with ⟨hx, h⟩ | ⟨hx, hxε, h⟩ | ⟨hx, hxε, hxR, h⟩
    · exact (h₀' x hx).congr_of_eventuallyEq h
    · refine IsSmoothedAt.congr_of_eventuallyEq ⟨hxε, fun c hc0 _ hc γ hγ => ?_⟩ h
      obtain ⟨d, hd, hdc⟩ := hderiv x hx c hc γ hγ
      rw [(hasDerivAt_sum_mul hd).deriv]
      exact (by positivity : 0 < ‖c‖ ^ 2 / 2).trans_le (sq_norm_div_two_le hηN hdc)
    · refine IsSmoothedAt.congr_of_eventuallyEq ⟨?_, fun c hc0 hcs hc γ hγ => ?_⟩ h
      · have := convex_ball (coordinates T x) ε (mem_ball_iff_norm.2 (h₀' x (hRU hxR)).norm_sub_lt)
          (mem_ball_iff_norm.2 hxε) (sub_nonneg.2 (hΨI (l₁ x)).2) (hΨI (l₁ x)).1
          (sub_add_cancel _ _)
        exact mem_ball_iff_norm.1 this
      · obtain ⟨d₁, hd₁, hdc⟩ := hderiv x hx c hc γ hγ
        have hγ0 := eq_of_eventually_coordinates hγ
        obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le
          ((h₀ x (hRU hxR)).of_le (by simp))
        have hd₀ := hasDerivAt_of_forall_eventually hL (c := c) (fun v hv => by
          by_contra h
          exact absurd (hc v h) (by rw [hv]; exact not_le.2 hε)) hγ
        have h1 := hκR x hxR c hcs hc γ hγ
        rw [(hasDerivAt_sum_mul hd₀).deriv] at h1
        have h2 := sq_norm_div_two_le hηN hdc
        -- the cut-off changes slowly
        have hψ : HasDerivAt (fun a => Ψ (l₁ (γ a))) (fderiv ℝ Ψ (l₁ x) d₁) 0 :=
          ((hΨ.differentiable (by simp)) (l₁ x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd₁ (by
            rw [hγ0])
        have h3 : |fderiv ℝ Ψ (l₁ x) d₁| ≤ D * (η * ‖c‖) := by
          have h4 : fderiv ℝ Ψ (l₁ x) c = 0 := hΨc _ _ fun s hs => by
            by_cases h : ∀ v ∈ sᶜ, c v = 0
            · exact Or.inl h
            · push Not at h
              obtain ⟨v, hv, hcv⟩ := h
              refine Or.inr ?_
              have h5 : coordinates T x v ≤ q s x :=
                Finset.single_le_sum (f := fun v => coordinates T x v) (fun v _ => hnn x v) hv
              linarith [hc v hcv, (abs_le.1 (hsum x hx s)).1]
          have h5 : fderiv ℝ Ψ (l₁ x) d₁ = fderiv ℝ Ψ (l₁ x) (d₁ - c) := by
            rw [map_sub, h4, sub_zero]
          rw [h5, ← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD _ ?_) hdc (norm_nonneg _)
            hD0)
          have h6 : ‖coordinates T x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => by
            obtain ⟨_, -, ht⟩ := exists_coordinates_mem (T := T) x
            rw [Real.norm_of_nonneg (hnn x v), ← ht.1.2]
            exact Finset.single_le_sum (fun v _ => hnn x v) (Finset.mem_univ v)
          rw [mem_closedBall_zero_iff]
          linarith [norm_le_norm_sub_add (l₁ x) (coordinates T x), (hl₁ x hx).2.1]
        have h4 : |∑ v, c v * (l₁ x - l₀ x) v| ≤ N * (‖c‖ * (2 * ε)) := by
          refine (abs_sum_mul_le c _).trans ?_
          have : ‖l₁ x - l₀ x‖ ≤ 2 * ε := by
            have := norm_sub_le_norm_sub_add_norm_sub (l₁ x) (coordinates T x) (l₀ x)
            rw [norm_sub_rev (coordinates T x)] at this
            linarith [(h₀' x (hRU hxR)).norm_sub_lt]
          gcongr
        have hsub : HasDerivAt (fun a => 1 - Ψ (l₁ (γ a))) (-fderiv ℝ Ψ (l₁ x) d₁) 0 :=
          hψ.const_sub 1
        have htot := (hsub.smul hd₀).add (hψ.smul hd₁)
        have h5 := (hasDerivAt_sum_mul (c := c)
          (l := fun y => (1 - Ψ (l₁ y)) • l₀ y + Ψ (l₁ y) • l₁ y) htot).deriv
        rw [h5]
        obtain ⟨hP0, hP1⟩ := hΨI (l₁ x)
        have h6 : ∑ v, c v * ((1 - Ψ (l₁ (γ 0))) • L c + (-fderiv ℝ Ψ (l₁ x) d₁) • l₀ (γ 0) +
            (Ψ (l₁ (γ 0)) • d₁ + fderiv ℝ Ψ (l₁ x) d₁ • l₁ (γ 0))) v =
            (1 - Ψ (l₁ x)) * ∑ v, c v * L c v + Ψ (l₁ x) * ∑ v, c v * d₁ v +
              fderiv ℝ Ψ (l₁ x) d₁ * ∑ v, c v * (l₁ x - l₀ x) v := by
          rw [hγ0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            ring
        have h7 : |fderiv ℝ Ψ (l₁ x) d₁ * ∑ v, c v * (l₁ x - l₀ x) v| ≤ μ / 2 * ‖c‖ ^ 2 := by
          rw [abs_mul]
          calc |fderiv ℝ Ψ (l₁ x) d₁| * |∑ v, c v * (l₁ x - l₀ x) v|
              ≤ D * (η * ‖c‖) * (N * (‖c‖ * (2 * ε))) := by gcongr
            _ = D * η * (N * (2 * ε)) * ‖c‖ ^ 2 := by ring
            _ ≤ μ / 2 * ‖c‖ ^ 2 := by gcongr
        have h8 : (1 - Ψ (l₁ x)) * (μ * ‖c‖ ^ 2) ≤ (1 - Ψ (l₁ x)) * ∑ v, c v * L c v :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_left _ _)
            (by positivity)).trans h1) (sub_nonneg.2 hP1)
        have h9 : Ψ (l₁ x) * (μ * ‖c‖ ^ 2) ≤ Ψ (l₁ x) * ∑ v, c v * d₁ v :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity)).trans (by linarith)) hP0
        have h10 : 0 < μ * ‖c‖ ^ 2 := by positivity
        refine lt_of_lt_of_eq ?_ h6.symm
        linarith [(abs_le.1 h7).1]
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    exact (hnear x ⟨s, hs, by rw [hqs hxs]; positivity⟩).2

end TriangulationB
