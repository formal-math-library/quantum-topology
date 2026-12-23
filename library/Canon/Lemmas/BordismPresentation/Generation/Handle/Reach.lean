/-
Where the flow lines of a slab come from and where they go.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.FlowLine
import Canon.Lemmas.Bordism.FlowLineGlobal

/-!
# The global behaviour of the flow lines of a slab

In a slab with the critical point `p` (`BordismPresentation.Handle.IsSlab`) a flow line between
interior levels is part of a smooth flow, every point other than `p` is reached from the bottom
face or from any given neighbourhood of `p`, and it flows to the top face or into that
neighbourhood.  In particular a point above the critical value flows up to every higher level and
a point below it is reached from every lower level.

## Main results

* `BordismPresentation.Handle.IsSlab.exists_flow`: the flow near a flow line.
* `BordismPresentation.Handle.IsSlab.exists_flowLine_from`,
  `BordismPresentation.Handle.IsSlab.exists_flowLine_to`: the two alternatives.
* `BordismPresentation.Handle.IsSlab.exists_flowLine_of_apply_gt`,
  `BordismPresentation.Handle.IsSlab.exists_flowLine_of_apply_lt`: the regular parts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}

namespace IsSlab

/-- The function of a slab is continuous. -/
theorem continuous (h : IsSlab I J f X p a b e₀ e₁) : Continuous f :=
  h.contMDiff.continuous

/-- The bottom value is below the top value. -/
theorem lt (h : IsSlab I J f X p a b e₀ e₁) : a < b :=
  h.lt_apply.trans h.apply_lt

/-- The bottom face is reached by flow lines from itself: a point of height less than `a + ε`
is on a flow line from the foot of its line of the bottom collar. -/
theorem exists_width_bottom (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ y : F, f (e₀ (halfLineMk 0, y)) = a) ∧
      ∀ z, f z < a + ε → ∃ y : F, FlowLine I X p (f z - a) (e₀ (halfLineMk 0, y)) z := by
  obtain ⟨ε, hε, -, hval, hcov, hfl⟩ := h.bottom
  refine ⟨ε, hε, fun y => ?_, fun z hz => ?_⟩
  · have e : (halfLineMk (0 : ℝ)).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
    rw [(hval (halfLineMk 0, y) (by rw [e]; exact hε)).2, e, add_zero]
  · obtain ⟨y, hy⟩ := hcov z hz
    have := hfl 0 (f z - a) y le_rfl (by linarith [(h.mem_Icc z).1]) (by linarith)
    rw [hy, sub_zero] at this
    exact ⟨y, this⟩

/-- The top face is reached by flow lines: a point of height more than `b - ε` flows to the foot
of its line of the top collar. -/
theorem exists_width_top (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ y : G, f (e₁ (halfLineMk 0, y)) = b) ∧
      ∀ z, b - ε < f z → ∃ y : G, FlowLine I X p (b - f z) z (e₁ (halfLineMk 0, y)) := by
  obtain ⟨ε, hε, -, hval, hcov, hfl⟩ := h.top
  refine ⟨ε, hε, fun y => ?_, fun z hz => ?_⟩
  · have e : (halfLineMk (0 : ℝ)).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
    rw [(hval (halfLineMk 0, y) (by rw [e]; exact hε)).2, e, sub_zero]
  · obtain ⟨y, hy⟩ := hcov z hz
    have := hfl (b - f z) 0 y le_rfl (by linarith [(h.mem_Icc z).2]) (by linarith)
    rw [hy, sub_zero] at this
    exact ⟨y, this⟩

variable [T2Space W]

/-- Near a flow line between levels strictly inside the slab the flow lines of a slightly longer
duration are given by a global smooth flow. -/
theorem exists_flow (h : IsSlab I J f X p a b e₀ e₁) {τ₀ : ℝ} {x₀ x₁ : W}
    (hf : FlowLine I X p τ₀ x₀ x₁) (hx₀ : a < f x₀) (hx₁ : f x₁ < b) :
    ∃ (Θ : ℝ → W → W) (U : Set W) (δ : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Θ q.1 q.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      IsOpen U ∧ x₀ ∈ U ∧ 0 < δ ∧
      ∀ x ∈ U, ∀ τ : ℝ, 0 ≤ τ → τ < τ₀ + δ → FlowLine I X p τ x (Θ τ x) := by
  have hfτ : f x₁ = f x₀ + τ₀ := h.apply_eq hf
  obtain ⟨hτ, γ, hγ0, hγτ, hγ, hγc⟩ := hf
  have hsub : ∀ s ∈ Icc 0 τ₀, FlowLine I X p s x₀ (γ s) := fun s hs =>
    ⟨hs.1, γ, hγ0, rfl, hγ.mono (Icc_subset_Icc le_rfl hs.2),
      fun r hr => hγc r ⟨hr.1, hr.2.trans hs.2⟩⟩
  have hK : ∀ x ∈ γ '' Icc 0 τ₀, x ≠ p ∧ f x ∈ Ioo a b := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hγc s hs, ?_⟩
    rw [h.apply_eq (hsub s hs)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨Θ, V, hΘ, hΘ0, hgroup, hVo, hSV, hflow⟩ :=
    h.cutoff _ (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed hK
  have hΘc : Continuous (fun q : ℝ × W => Θ q.1 q.2) := hΘ.continuous
  have horbit : Continuous fun s : ℝ => Θ s x₀ :=
    hΘc.comp (continuous_id.prodMk continuous_const)
  -- the orbit of `x₀` follows the given flow line
  have hfollow : Icc 0 τ₀ ⊆ {s | Θ s x₀ = γ s} := by
    have hcl : IsClosed ({s | Θ s x₀ = γ s} ∩ Icc 0 τ₀) := by
      have := isClosed_Icc.isClosed_eq horbit.continuousOn hγ.continuousOn
      rwa [inter_comm]
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl ?_ ?_
    · show Θ 0 x₀ = γ 0
      rw [hΘ0, hγ0]
    · rintro s ⟨hs, hsI⟩
      have hs' : Θ s x₀ = γ s := hs
      have hsV : Θ s x₀ ∈ V := hs' ▸ hSV ⟨s, Ico_subset_Icc_self hsI, rfl⟩
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (horbit.continuousAt.eventually (hVo.mem_nhds hsV))
      refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨min (s + η) τ₀, lt_min (by linarith) hsI.2, ?_⟩
      intro r hr
      have hrτ : r ≤ τ₀ := (hr.2.trans_le (min_le_right _ _)).le
      have hrη : r < s + η := hr.2.trans_le (min_le_left _ _)
      have h1 : FlowLine I X p (r - s) (γ s) (Θ r x₀) := by
        have := hflow x₀ s r hr.1.le (fun q hq => hball q (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hq.1, hq.2]))
        rwa [hs'] at this
      obtain ⟨y, hy1, hy2⟩ := (hsub r ⟨hsI.1.trans hr.1.le, hrτ⟩).exists_split
        (σ := s) ⟨hsI.1, hr.1.le⟩
      have hy : y = γ s := h.unique_right hy1 (hsub s (Ico_subset_Icc_self hsI))
      rw [hy] at hy2
      exact h.unique_right h1 hy2
  -- a tube around the orbit
  have hopen : IsOpen {q : ℝ × W | Θ q.1 q.2 ∈ V} := hVo.preimage hΘc
  have hsubset : Icc 0 τ₀ ×ˢ ({x₀} : Set W) ⊆ {q : ℝ × W | Θ q.1 q.2 ∈ V} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hx' : x = x₀ := hx
    subst hx'
    show Θ s x ∈ V
    rw [hfollow hs]
    exact hSV ⟨s, hs, rfl⟩
  obtain ⟨A, U, hAo, hUo, hA, hU, hAU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsubset
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hAo τ₀ (hA (right_mem_Icc.2 hτ))
  refine ⟨Θ, U, δ, hΘ, hΘ0, hgroup, hUo, hU rfl, hδ, fun x hx τ hτ0 hτ1 => ?_⟩
  have hmemA : ∀ r ∈ Icc 0 τ, r ∈ A := fun r hr => by
    rcases le_or_gt r τ₀ with hle | hgt
    · exact hA ⟨hr.1, hle⟩
    · refine hδA ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.2]
  have key := hflow x 0 τ hτ0 (fun r hr => hAU (show (r, x) ∈ A ×ˢ U from ⟨hmemA r hr, hx⟩))
  rwa [sub_zero, hΘ0] at key

omit [T2Space W] in
/-- Every point other than the critical one is reached from the bottom face, or from any given
neighbourhood of the critical point. -/
theorem exists_flowLine_from (h : IsSlab I J f X p a b e₀ e₁) {U : Set W} (hU : IsOpen U)
    (hpU : p ∈ U) {x : W} (hx : x ≠ p) :
    (∃ y : F, FlowLine I X p (f x - a) (e₀ (halfLineMk 0, y)) x) ∨
      ∃ (τ : ℝ) (x₀ : W), x₀ ∈ U ∧ FlowLine I X p τ x₀ x := by
  obtain ⟨ε, hε, -, stepA⟩ := h.exists_width_bottom
  obtain ⟨ε', hε', -, hval', hout, hflout⟩ := h.top
  -- the walk backwards from a point below the zone of the top collar
  have walk : ∀ z : W, z ≠ p → f z ≤ b - ε' / 2 →
      (∃ y : F, FlowLine I X p (f z - a) (e₀ (halfLineMk 0, y)) z) ∨
        ∃ (τ : ℝ) (x₀ : W), x₀ ∈ U ∧ FlowLine I X p τ x₀ z := by
    intro z hz hzb
    by_cases hzU : z ∈ U
    · exact Or.inr ⟨0, z, hzU, FlowLine.refl hz⟩
    by_cases hlow : f z < a + ε
    · exact Or.inl (stepA z hlow)
    have hKcl : IsClosed ((f ⁻¹' Icc (a + ε / 2) (b - ε' / 2)) ∩ Uᶜ) :=
      (isClosed_Icc.preimage h.continuous).inter hU.isClosed_compl
    obtain ⟨Θ, V, hΘ, hΘ0, -, hVo, hKV, hflow⟩ := h.cutoff _ hKcl fun w hw =>
      ⟨fun e => hw.2 (e ▸ hpU), by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hg : Continuous fun t : ℝ => Θ (-t) z :=
      hΘ.continuous.comp (continuous_neg.prodMk continuous_const)
    have hback : ∀ t : ℝ, 0 ≤ t → (∀ r ∈ Icc 0 t, Θ (-r) z ∈ V) →
        FlowLine I X p t (Θ (-t) z) z := by
      intro t ht hmem
      have := hflow z (-t) 0 (by linarith) (fun r hr => by
        have := hmem (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rwa [neg_neg] at this)
      rwa [hΘ0, zero_sub, neg_neg] at this
    obtain ⟨r, hr0, hrK, hrV⟩ := BordismB.exists_notMem_of_forall_le hg hKcl hVo hKV
      (show Θ (-0) z ∈ _ by
        rw [neg_zero, hΘ0]
        exact ⟨⟨by linarith, hzb⟩, hzU⟩)
      (T := f z - a) (fun t ht hmem => by
        have hfl := hback t ht (fun q hq => hKV (hmem q hq))
        have := h.apply_eq hfl
        linarith [(h.mem_Icc (Θ (-t) z)).1])
    have hfl := hback r hr0 hrV
    have hfr := h.apply_eq hfl
    by_cases hrU : Θ (-r) z ∈ U
    · exact Or.inr ⟨r, _, hrU, hfl⟩
    · have hlow' : f (Θ (-r) z) < a + ε / 2 := by
        by_contra hcon
        exact hrK ⟨⟨not_lt.1 hcon, by linarith⟩, hrU⟩
      obtain ⟨y, hy⟩ := stepA _ (by linarith)
      exact Or.inl ⟨y, (hy.trans hfl).congr_time (by linarith)⟩
  -- the zone of the top collar
  by_cases hxb : f x ≤ b - ε' / 2
  · exact walk x hx hxb
  · have hxb' : b - ε' / 2 < f x := not_le.1 hxb
    obtain ⟨y', hy'⟩ := hout x (by linarith)
    have hs2 : 0 ≤ b - f x := by linarith [(h.mem_Icc x).2]
    have hfl := hflout (ε' / 2) (b - f x) y' hs2 (by linarith) (by linarith)
    rw [hy'] at hfl
    have e : (halfLineMk (ε' / 2)).1 0 = ε' / 2 := halfLineCoord_mk_of_nonneg (by linarith)
    have hfx' : f (e₁ (halfLineMk (ε' / 2), y')) = b - ε' / 2 := by
      rw [(hval' (halfLineMk (ε' / 2), y') (by rw [e]; linarith)).2, e]
    rcases walk _ hfl.ne_left hfx'.le with ⟨y, hy⟩ | ⟨τ, x₀, hx₀, hτ⟩
    · exact Or.inl ⟨y, (hy.trans hfl).congr_time (by rw [hfx']; ring)⟩
    · exact Or.inr ⟨_, x₀, hx₀, hτ.trans hfl⟩

omit [T2Space W] in
/-- Every point other than the critical one flows to the top face, or into any given
neighbourhood of the critical point. -/
theorem exists_flowLine_to (h : IsSlab I J f X p a b e₀ e₁) {U : Set W} (hU : IsOpen U)
    (hpU : p ∈ U) {x : W} (hx : x ≠ p) :
    (∃ y : G, FlowLine I X p (b - f x) x (e₁ (halfLineMk 0, y))) ∨
      ∃ (τ : ℝ) (x₁ : W), x₁ ∈ U ∧ FlowLine I X p τ x x₁ := by
  obtain ⟨ε', hε', -, stepA⟩ := h.exists_width_top
  obtain ⟨ε, hε, -, hval, hin, hflin⟩ := h.bottom
  -- the walk forwards from a point above the zone of the bottom collar
  have walk : ∀ z : W, z ≠ p → a + ε / 2 ≤ f z →
      (∃ y : G, FlowLine I X p (b - f z) z (e₁ (halfLineMk 0, y))) ∨
        ∃ (τ : ℝ) (x₁ : W), x₁ ∈ U ∧ FlowLine I X p τ z x₁ := by
    intro z hz hza
    by_cases hzU : z ∈ U
    · exact Or.inr ⟨0, z, hzU, FlowLine.refl hz⟩
    by_cases hhigh : b - ε' < f z
    · exact Or.inl (stepA z hhigh)
    have hKcl : IsClosed ((f ⁻¹' Icc (a + ε / 2) (b - ε' / 2)) ∩ Uᶜ) :=
      (isClosed_Icc.preimage h.continuous).inter hU.isClosed_compl
    obtain ⟨Θ, V, hΘ, hΘ0, -, hVo, hKV, hflow⟩ := h.cutoff _ hKcl fun w hw =>
      ⟨fun e => hw.2 (e ▸ hpU), by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hg : Continuous fun t : ℝ => Θ t z :=
      hΘ.continuous.comp (continuous_id.prodMk continuous_const)
    have hfwd : ∀ t : ℝ, 0 ≤ t → (∀ r ∈ Icc 0 t, Θ r z ∈ V) → FlowLine I X p t z (Θ t z) := by
      intro t ht hmem
      have := hflow z 0 t ht hmem
      rwa [hΘ0, sub_zero] at this
    obtain ⟨r, hr0, hrK, hrV⟩ := BordismB.exists_notMem_of_forall_le hg hKcl hVo hKV
      (show Θ 0 z ∈ _ by
        rw [hΘ0]
        exact ⟨⟨hza, by linarith⟩, hzU⟩)
      (T := b - f z) (fun t ht hmem => by
        have hfl := hfwd t ht (fun q hq => hKV (hmem q hq))
        have := h.apply_eq hfl
        linarith [(h.mem_Icc (Θ t z)).2])
    have hfl := hfwd r hr0 hrV
    have hfr := h.apply_eq hfl
    by_cases hrU : Θ r z ∈ U
    · exact Or.inr ⟨r, _, hrU, hfl⟩
    · have hhigh' : b - ε' / 2 < f (Θ r z) := by
        by_contra hcon
        exact hrK ⟨⟨by linarith, not_lt.1 hcon⟩, hrU⟩
      obtain ⟨y, hy⟩ := stepA _ (by linarith)
      exact Or.inl ⟨y, (hfl.trans hy).congr_time (by linarith)⟩
  -- the zone of the bottom collar
  by_cases hxa : a + ε / 2 ≤ f x
  · exact walk x hx hxa
  · have hxa' : f x < a + ε / 2 := not_le.1 hxa
    obtain ⟨y', hy'⟩ := hin x (by linarith)
    have hs1 : 0 ≤ f x - a := by linarith [(h.mem_Icc x).1]
    have hfl := hflin (f x - a) (ε / 2) y' hs1 (by linarith) (by linarith)
    rw [hy'] at hfl
    have e : (halfLineMk (ε / 2)).1 0 = ε / 2 := halfLineCoord_mk_of_nonneg (by linarith)
    have hfx' : f (e₀ (halfLineMk (ε / 2), y')) = a + ε / 2 := by
      rw [(hval (halfLineMk (ε / 2), y') (by rw [e]; linarith)).2, e]
    rcases walk _ hfl.ne_right hfx'.ge with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hτ⟩
    · exact Or.inl ⟨y, (hfl.trans hy).congr_time (by rw [hfx']; ring)⟩
    · exact Or.inr ⟨_, x₁, hx₁, hfl.trans hτ⟩

omit [T2Space W] in
/-- A point above the critical value flows up to every higher level of the slab. -/
theorem exists_flowLine_of_apply_gt (h : IsSlab I J f X p a b e₀ e₁) {x : W} (hx : f p < f x)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσb : f x + σ ≤ b) : ∃ x', FlowLine I X p σ x x' := by
  have hne : x ≠ p := fun e => (ne_of_lt hx) (by rw [e])
  rcases h.exists_flowLine_to (U := {z | f z < f x}) (isOpen_lt h.continuous continuous_const) hx
      hne with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hτ⟩
  · obtain ⟨z, hz, -⟩ := hy.exists_split (σ := σ) ⟨hσ, by linarith⟩
    exact ⟨z, hz⟩
  · have : f x₁ < f x := hx₁
    linarith [h.apply_eq hτ, hτ.nonneg]

omit [T2Space W] in
/-- A point below the critical value is reached from every lower level of the slab. -/
theorem exists_flowLine_of_apply_lt (h : IsSlab I J f X p a b e₀ e₁) {x : W} (hx : f x < f p)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσa : a + σ ≤ f x) : ∃ x', FlowLine I X p σ x' x := by
  have hne : x ≠ p := fun e => (ne_of_lt hx) (by rw [e])
  rcases h.exists_flowLine_from (U := {z | f x < f z}) (isOpen_lt continuous_const h.continuous) hx
      hne with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hτ⟩
  · obtain ⟨z, -, hz⟩ := hy.exists_split (σ := f x - a - σ) ⟨by linarith, by linarith⟩
    exact ⟨z, hz.congr_time (by ring)⟩
  · have : f x < f x₁ := hx₁
    linarith [h.apply_eq hτ, hτ.nonneg]

end IsSlab

end BordismPresentation.Handle
