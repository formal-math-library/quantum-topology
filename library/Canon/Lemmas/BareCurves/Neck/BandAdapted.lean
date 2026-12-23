/-
Curves with a band have adapted frames.
-/
import Canon.Lemmas.BareCurves.Neck.BandFrames
import Canon.Lemmas.BareCurves.Neck.FrameTwist

/-!
# Adapted frames of curves with a band

The frames along the boundary of a curve with a band are carried from the limit curve. They close up
if the frames at the two points of the node have the same sign; this may be reached by a twist.

## Main results

* `BareCurves.Band.exists_signedFrames`: frames with the same sign at both points of the node.
* `BareCurves.Band.Turns.eventually_isAdapted`: the rotations along the curves with a band are
  adapted to frames that close up.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Band

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {B : Band J' i t₀ u}

/-- Neighbourhoods of the node contain small half discs. -/
theorem exists_forall_parts {Q : u.carrier → Prop} (h : ∀ᶠ p in 𝓝ˢ {B.left 0, B.right 0}, Q p) :
    ∃ ρ ∈ Ioc 0 B.radius, ∀ p ∈ B.parts (ball 0 ρ), Q p := by
  have key {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α) (h : ∀ᶠ p in 𝓝 (α 0), Q p) :
      ∃ ρ > 0, ∀ a ∈ ball 0 ρ ∩ halfDisc B.radius, Q (α a) :=
    Metric.mem_nhdsWithin_iff.1 ((hα.contMDiffOn.continuousOn 0 ⟨le_rfl, by
      simpa using B.radius_pos⟩).eventually h)
  rw [eventually_nhdsSet_iff_forall] at h
  obtain ⟨ρ₁, h1, h2⟩ := key B.isEdgeDisc_left (h _ (by simp))
  obtain ⟨ρ₂, h3, h4⟩ := key B.isEdgeDisc_right (h _ (by simp))
  refine ⟨min B.radius (min ρ₁ ρ₂), ⟨lt_min B.radius_pos (lt_min h1 h3), min_le_left _ _⟩, ?_⟩
  rintro p (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact h2 a ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ha.2, ha.1⟩
  · exact h4 a ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ha.2, ha.1⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ}

/-- **Frames with the same signs at both points of the node.** -/
theorem exists_signedFrames (hc : IsSpinTest closes) (hs : VanKampen.IsCocycleOn univ s)
    (hsc : ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1)
    (hu : IsBorderedCurve (J' t₀) i u.toFun) {I : u.carrier → E →L[ℝ] E}
    (hI : IsNormalRotation (J' t₀) u.toFun I)
    {f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o)} {n : u.carrier → E}
    (hf : IsFrameFor (E := E) i closes u.toFun f)
    (hA : IsAdaptedWith (J' t₀) u.toFun i ∅ I f n) (hfn : B.IsStandard f n) {δ : ℝ} (hδ : 0 < δ)
    {β : ℝ × OrientedFrameBundle o → ℤˣ} (hβ : ∀ {a b} (p : Path a b),
      (∀ τ, p τ ∈ bandFrames (E := E) i o B.chart B.region δ) →
        s _ _ (p.map continuous_snd) = β a * β b) :
    ∃ f n t, IsFrameFor (E := E) i closes u.toFun f ∧ IsAdaptedWith (J' t₀) u.toFun i ∅ I f n ∧
      VanKampen.IsPotentialAlong s f t ∧ ∃ c : ℤˣ, ∃ ρ ∈ Ioc 0 B.radius, ∀ p ∈ B.parts (ball 0 ρ),
        chartVector (B.chart 0) (u.toFun p) (n p) = ![-1, 1, -Complex.I] ∧ ∀ h,
          t ⟨p, h⟩ * β (0, f ⟨p, h⟩) = c ∧ ∀ k ≠ 0,
            chartVector (E := E) (B.chart 0) (u.toFun p) (frameVector i (f ⟨p, h⟩) k) =
              frameCoordinates k := by
  obtain ⟨t, ht⟩ := (exists_isPotentialAlong_iff hs hsc f).2 hf.2
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  have hl : B.left 0 ∈ (𝓡∂ 2).boundary u.carrier :=
    (B.isEdgeDisc_left.mem_boundary_iff 0 h0).2 rfl
  have hr : B.right 0 ∈ (𝓡∂ 2).boundary u.carrier :=
    (B.isEdgeDisc_right.mem_boundary_iff 0 h0).2 rfl
  -- after a twist the signs at both points agree
  obtain ⟨f, n, t, hf, hA, hfn, ht, hlr⟩ : ∃ f n t, IsFrameFor (E := E) i closes u.toFun f ∧
      IsAdaptedWith (J' t₀) u.toFun i ∅ I f n ∧ B.IsStandard f n ∧
        VanKampen.IsPotentialAlong s f t ∧ t ⟨B.left 0, hl⟩ * β (0, f ⟨B.left 0, hl⟩) =
          t ⟨B.right 0, hr⟩ * β (0, f ⟨B.right 0, hr⟩) := by
    by_cases h : t ⟨B.left 0, hl⟩ * β (0, f ⟨B.left 0, hl⟩) =
      t ⟨B.right 0, hr⟩ * β (0, f ⟨B.right 0, hr⟩)
    · exact ⟨f, n, t, hf, hA, hfn, ht, h⟩
    · obtain ⟨f', n', t', h1, h2, h3, h4, h5⟩ := hA.exists_twist hu hc hs hsc hI hf ht
        (p := B.left 0) (q := B.right 0) fun h =>
          disjoint_left.1 B.disjoint ⟨0, h0, rfl⟩ ⟨0, h0, h.symm⟩
      refine ⟨f', n', t', h1, h2, ?_, h3, ?_⟩
      · rw [IsStandard, eventually_nhdsSet_iff_forall] at hfn ⊢
        rintro p (rfl | rfl)
        · filter_upwards [hfn _ (.inl rfl), h4] with q h6 h7
          rw [h7.1]
          exact ⟨h6.1, fun h => by rw [(h7.2 h).1]; exact h6.2 h⟩
        · filter_upwards [hfn _ (.inr rfl), h5] with q h6 h7
          rw [h7.1]
          exact ⟨h6.1, fun h => by rw [(h7.2 h).1]; exact h6.2 h⟩
      · obtain ⟨h6, h7⟩ := h4.self_of_nhds.2 hl
        obtain ⟨h8, h9⟩ := h5.self_of_nhds.2 hr
        rw [h6, h7, h8, h9, Int.units_ne_iff_eq_neg.1 h, neg_mul]
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_forall_parts hfn
  have hρ : min ρ₁ δ ≤ B.radius := (min_le_left _ _).trans hρ₁.2
  have hk (p) (hp : p ∈ B.parts (ball 0 (min ρ₁ δ))) (h) (k : Fin 3) (hk : k ≠ 0) :
      chartVector (E := E) (B.chart 0) (u.toFun p) (frameVector i (f ⟨p, h⟩) k) =
        frameCoordinates k := by
    obtain ⟨h2, h3⟩ := (h1 p (B.parts_mono (ball_subset_ball (min_le_left _ _)) hp)).2 h
    fin_cases k
    exacts [absurd rfl hk, h2, h3]
  -- the signs do not change along the boundary of a half disc
  have key {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α)
      (h2 : ∀ a ∈ halfDisc B.radius, a ∈ ball 0 (min ρ₁ δ) → α a ∈ B.parts (ball 0 (min ρ₁ δ)))
      (h3 : ∀ a ∈ halfDisc B.radius, ‖a‖ < δ → (0, u.toFun (α a)) ∈ B.region ∧
        ‖B.chart 0 (u.toFun (α a))‖ < δ) {a : ℂ} (ha : a ∈ halfDisc B.radius)
      (ha' : a ∈ ball 0 (min ρ₁ δ)) (h4) (h5) :
      t ⟨α a, h4⟩ * β (0, f ⟨α a, h4⟩) = t ⟨α 0, h5⟩ * β (0, f ⟨α 0, h5⟩) := by
    have ha0 := (hα.mem_boundary_iff a ha).1 h4
    have h6 (τ : unitInterval) : (τ : ℂ) * a ∈ halfDisc B.radius ∧
        (τ : ℂ) * a ∈ ball 0 (min ρ₁ δ) ∧ ((τ : ℂ) * a).im = 0 := by
      have h6 : ‖(τ : ℂ) * a‖ ≤ ‖a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg τ.2.1]
        exact mul_le_of_le_one_left (norm_nonneg a) τ.2.2
      have h7 : ((τ : ℂ) * a).im = 0 := by rw [Complex.im_ofReal_mul, ha0, mul_zero]
      exact ⟨⟨h7.ge, h6.trans_lt ha.2⟩, mem_ball_zero_iff.2 (h6.trans_lt (mem_ball_zero_iff.1 ha')),
        h7⟩
    let q : Path (⟨α 0, h5⟩ : (𝓡∂ 2).boundary u.carrier) ⟨α a, h4⟩ :=
      { toFun τ := ⟨α ((τ : ℂ) * a), (hα.mem_boundary_iff _ (h6 τ).1).2 (h6 τ).2.2⟩
        continuous_toFun := (hα.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
          fun τ => (h6 τ).1).subtype_mk _
        source' := by simp
        target' := by simp }
    have h7 : s _ _ (q.map f.continuous) = β (0, f ⟨α 0, h5⟩) * β (0, f ⟨α a, h4⟩) := by
      refine (VanKampen.congr_of_forall_eq s _ _ fun τ => rfl).trans
        (hβ (q.map (f := fun x => ((0 : ℝ), f x)) (by fun_prop)) fun τ => ?_)
      obtain ⟨h7, h8⟩ := h3 _ (h6 τ).1
        ((mem_ball_zero_iff.1 (h6 τ).2.1).trans_le (min_le_right _ _))
      have h9 := hk _ (h2 _ (h6 τ).1 (h6 τ).2.1) ((hα.mem_boundary_iff _ (h6 τ).1).2 (h6 τ).2.2)
      have h10 : i (f (q τ)).1.1 = u.toFun (α ((τ : ℂ) * a)) := (hf.1 (q τ)).1
      refine ⟨by simpa using hδ, ?_⟩
      simp only [Path.map_coe, Function.comp_apply, h10]
      exact ⟨h7, h8, h9 1 (by simp), h9 2 (by simp)⟩
    rw [inv_mul_eq_iff_eq_mul.1 ((ht q).symm.trans h7), mul_assoc, mul_assoc, Int.units_mul_self,
      mul_one]
  refine ⟨f, n, t, hf, hA, ht, t ⟨B.left 0, hl⟩ * β (0, f ⟨B.left 0, hl⟩), min ρ₁ δ,
    ⟨lt_min hρ₁.1 hδ, hρ⟩, fun p hp => ⟨(h1 p (B.parts_mono (ball_subset_ball (min_le_left _ _))
      hp)).1, fun h => ⟨?_, hk p hp h⟩⟩⟩
  obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hp
  · refine key B.isEdgeDisc_left (fun a ha => (B.left_mem_parts ha).2) (fun a ha h1 => ?_) ha.1 ha.2
      h hl
    rw [(B.chart_left ha).2, pi_norm_lt_iff hδ]
    exact ⟨(B.chart_left ha).1, fun k => by fin_cases k <;> simpa⟩
  · refine (key B.isEdgeDisc_right (fun a ha => (B.right_mem_parts ha).2) (fun a ha h1 => ?_) ha.1
      ha.2 h hr).trans hlr.symm
    rw [(B.chart_right ha).2, pi_norm_lt_iff hδ]
    exact ⟨(B.chart_right ha).1, fun k => by fin_cases k <;> simpa⟩

variable [FiniteDimensional ℝ E] {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} {e : ℂ → Fin 3 → ℂ}

/-- **Adapted frames for curves with a band.** The rotations along these curves are adapted to
frames that close up. -/
theorem Turns.eventually_isAdapted (T : B.Turns N W) (hN : IsBandModel N W e)
    (hc : IsSpinTest closes) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.left 0)))
    {f : C((𝓡∂ 2).boundary u.carrier, OrientedFrameBundle o)} {n : u.carrier → E}
    (hf : IsFrameFor (E := E) i closes u.toFun f)
    (hA : IsAdaptedWith (J' t₀) u.toFun i ∅ T.limit f n) (hs : B.IsStandard f n) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ f : C((𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier, OrientedFrameBundle o),
      IsFrameFor (E := E) i closes (B.curve (ε ^ 2)).toFun f ∧
        IsAdapted (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun i (T.turn ε) f := by
  have hi := hu.isSmoothEmbedding
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, by simpa using B.radius_pos⟩
  obtain ⟨s, hsΦ, hsc⟩ := hc.exists_isCocycleOn
  obtain ⟨δ₁, hδ₁, β, hβ⟩ := B.isFlatChart.exists_signs hu.finrank_eq hi (B.chart_left h0).1
    (by simp [(B.chart_left h0).2]) hp hsΦ
  obtain ⟨f, n, t, hf, hA, ht, c, ρ₁, hρ₁, h1⟩ := exists_signedFrames hc hsΦ hsc hu
    T.isBoundaryRotation_limit.1 hf hA hs hδ₁ hβ
  obtain ⟨δ₀, hδ₀, hF⟩ := T.exists_frame_neck hN hu hB hp
  obtain ⟨ρ, hρ, hρ₀, hρδ, hρρ⟩ : ∃ ρ ∈ Ioc 0 T.size, ρ ≤ δ₀ ∧ ρ ≤ δ₁ ∧ ρ ≤ ρ₁ :=
    ⟨min (min T.size δ₀) (min δ₁ ρ₁), ⟨lt_min (lt_min T.size_pos hδ₀) (lt_min hδ₁ hρ₁.1),
      (min_le_left _ _).trans (min_le_left _ _)⟩, (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hρB : ρ ∈ Ioc 0 B.radius := ⟨hρ.1, hρ.2.trans T.size_lt.le⟩
  have hδ : ρ / 2 ∈ Ioo 0 ρ := ⟨half_pos hρ.1, half_lt_self hρ.1⟩
  have hKc : IsClosed (B.parts (ball 0 (ρ / 2)))ᶜ := (B.isOpen_parts isOpen_ball).isClosed_compl
  have hw := ((T.isTransport (ρ / 2) hδ.1).mono (K' := (B.parts (ball 0 (ρ / 2)))ᶜ)
    fun p => (B.notMem_parts_iff (hδ.2.le.trans hρB.2)).1).eventually_frames hKc.isCompact hi
      (by simpa [B.path_zero] using hu.contMDiff) (f := f) (by simpa [B.path_zero] using hf.1)
  obtain ⟨ψ, hψ⟩ := T.exists_isCommonPart hu hB (δ := ρ / 2) ⟨hδ.1, hδ.2.trans_le hρB.2⟩
  obtain ⟨ε₀, hε₀, hT⟩ := Metric.eventually_nhds_iff_ball.1 (T.eventually_transport hρ hδ.1)
  filter_upwards [T.eventually_exists_frames hN hu hB hA (fun p => (hf.1 p).1) hρ hδ (fun p hp => by
      obtain ⟨h2, h3⟩ := h1 p (B.parts_mono (ball_subset_ball hρρ) hp)
      exact ⟨h2, fun h => (h3 h).2⟩) (hF ρ hρ hρ₀) (hw.mono fun _ h => h.1), nhdsWithin_le_nhds hw,
    hψ, T.eventually_neck hρ, Ioo_mem_nhdsGT (lt_min hε₀ (lt_min hρ.1 one_pos))]
    with ε hg hw hC hn hε
  obtain ⟨g, n', h2, h3, h4, h5⟩ := hg
  refine ⟨g, ⟨h2, (exists_isPotentialAlong_iff hsΦ hsc g).1 ?_⟩, h3.isAdapted (empty_subset _)⟩
  have := (B.curve (ε ^ 2)).borderedRiemannSurface.toT2Space
  obtain ⟨m, hm, hm1, hm2⟩ := hC.exists_boundaryMap hKc (A := B.neck ρ (ε ^ 2))
    fun q hq => exists_map_eq_of_notMem_neck hρB hδ hq
  have hm3 (p : {p : (𝓡∂ 2).boundary u.carrier // p.1 ∈ (B.parts (ball 0 (ρ / 2)))ᶜ}) :
      m p = ⟨B.map (ε ^ 2) p.1.1, hm1 p ▸ (m p).2⟩ := Subtype.ext (hm1 p)
  obtain ⟨G⟩ := hw.2 (g.comp m) fun p => by
    rw [ContinuousMap.comp_apply, hm3 p]
    exact h4 _ p.2 p.1.2 _
  have hε' (e : ℝ) (he : |e| ≤ |ε|) : |e ^ 2| < δ₁ := by
    have h6 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h7 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_of_pos hε.1] at he
    rw [abs_pow]
    nlinarith [hε.1, abs_nonneg e]
  -- the potential over the neck
  have hβ' {a b : (𝓡∂ 2).boundary (B.curve (ε ^ 2)).carrier} (q : Path a b)
      (hq : ∀ τ, q τ ∈ Subtype.val ⁻¹' B.neck ρ (ε ^ 2)) :
      s _ _ (q.map g.continuous) = (c * β (ε ^ 2, g a))⁻¹ * (c * β (ε ^ 2, g b)) := by
    refine (VanKampen.congr_of_forall_eq s _ _ fun τ => rfl).trans ((hβ (q.map
      (f := fun x => (ε ^ 2, g x)) (by fun_prop)) fun τ => ?_).trans ?_)
    · obtain ⟨a, ha, har, h6, h7, -⟩ := hn (q τ) (hq τ)
      have h8 : i (g (q τ)).1.1 = (B.curve (ε ^ 2)).toFun (q τ) := (h2 _).1
      have h9 := h5 (q τ) (hq τ)
      simp only [Path.map_coe, Function.comp_apply, bandFrames, mem_ofPred_eq, h8, h7]
      refine ⟨hε' ε le_rfl, h6, (pi_norm_lt_iff hδ₁).2 fun k => lt_of_lt_of_le ?_ hρδ,
        h9 1 (by simp), h9 2 (by simp)⟩
      fin_cases k
      · exact ha.2
      · change ‖-((ε ^ 2 : ℝ) : ℂ) / a‖ < ρ
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε),
          div_lt_iff₀ (pos_of_mul_pos_right ((pow_pos hε.1 2).trans har) hρ.1.le)]
        exact har
      · simpa using hρ.1
    · rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, Int.units_inv_eq_self]
  refine hsΦ.exists_isPotentialAlong_of_isEmbedding hm ((isOpen_neck hρB ?_).preimage
    continuous_subtype_val) (fun q hq => hm2 q hq) hβ' (t₂ := fun p => t p.1 * s _ _
      ((G.toHomotopy.evalAt p).map continuous_snd)) ?_ ?_
  · exact ⟨pow_pos hε.1 2, pow_lt_pow_left₀ (hε.2.trans_le ((min_le_right _ _).trans
      (min_le_left _ _))) hε.1.le two_ne_zero⟩
  · have h6 : VanKampen.IsPotentialAlong (fun _ _ q => s _ _ (q.map continuous_snd))
        (.prodMk (.const {p : (𝓡∂ 2).boundary u.carrier // p.1 ∈ (B.parts (ball 0 (ρ / 2)))ᶜ}
          (0 : ℝ)) (f.comp ⟨Subtype.val, continuous_subtype_val⟩)) fun p => t p.1 :=
      fun q => ht (q.map continuous_subtype_val)
    exact fun {_ _} q => h6.of_homotopy (hsΦ.comap continuous_snd) G.toHomotopy q
  · intro z hz
    rw [mem_preimage, hm1 z] at hz
    obtain ⟨a, ha, haδ, hza⟩ := exists_of_map_mem_neck z.2 hz
    obtain ⟨hc, hf'⟩ := (h1 z.1.1 (B.parts_mono (ball_subset_ball hρρ) (by
      rw [B.parts_ball hρB.2]
      exact hza.imp (fun h => ⟨a, ha, h.symm⟩) fun h => ⟨a, ha, h.symm⟩))).2 z.1.2
    have h6 : s _ _ ((G.toHomotopy.evalAt z).map continuous_snd) =
        β (0, f z.1) * β (ε ^ 2, g (m z)) := by
      refine (VanKampen.congr_of_forall_eq s _ _ fun τ => rfl).trans ((hβ ((G.toHomotopy.evalAt
        z).map (f := fun q => (q.1 ^ 2, q.2)) (by fun_prop)) fun τ => ?_).trans ?_)
      · obtain ⟨h6, h7, h8⟩ := G.prop τ z
        obtain ⟨h9, h10, -, h11⟩ := hT _ (mem_ball_zero_iff.2 (h6.trans_lt ((abs_of_pos
          hε.1).trans_lt (hε.2.trans_le (min_le_left _ _))))) a ha haδ _ hza
        rw [← h7] at h9 h10 h11
        have h12 (k) (hk : k ≠ 0) (h : frameCoordinates k 0 + frameCoordinates k 1 = 0) := (congrArg
          _ (h8 k hk)).trans ((h11 _ (by rwa [hf' k hk])).trans (hf' k hk))
        exact ⟨hε' _ h6, h9, h10.trans_le hρδ, h12 1 (by simp) (by simp [frameCoordinates]),
          h12 2 (by simp) (by simp [frameCoordinates])⟩
      · exact congrArg (fun a => β a * β (ε ^ 2, g (m z))) (Prod.ext (zero_pow two_ne_zero) rfl)
    change _ = t z.1 * s _ _ ((G.toHomotopy.evalAt z).map continuous_snd)
    rw [h6, ← hc, mul_assoc]

end BareCurves.Band
