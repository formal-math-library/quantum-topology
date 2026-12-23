/-
A level surface across a ribbon, moved off the coupon at its end.
-/
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Lemmas.RibbonGraph.LegDirection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossings moved off the coupons

Let a function vanish on the points of a closed diagram near a point of a ribbon only at that
point, and grow there in the direction of the ribbon. At an end of a ribbon the square of its
coupon then lies strictly on one side of the zero level, so a level close to it on the other side
meets the diagram near the end in one point only, an inner point of the ribbon.

## Main results

* `RibbonGraphB.Diagram.exists_inner_crossing`
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

private theorem outward_mul_self (b : Bool) : outward b * outward b = 1 := by
  cases b <;> simp [outward]

/-- The parameter at distance `τ` from an end, inside the interval. -/
private theorem end_sub_mem_Ioo {b : Bool} {τ : ℝ} (h : τ ∈ Ioo (0 : ℝ) 1) :
    level b - outward b * τ ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> constructor <;> simp [level, outward] <;> linarith [h.1, h.2]

/-- A parameter of the interval within `δ` of an end. -/
private theorem exists_end_sub {b : Bool} {δ t : ℝ} (h : t ∈ Icc (0 : ℝ) 1)
    (h' : |t - level b| < δ) : ∃ τ ∈ Ico 0 δ, level b - outward b * τ = t := by
  cases b
  · exact ⟨t, ⟨h.1, lt_of_abs_lt (by simpa [level] using h')⟩, by simp [level, outward]⟩
  · refine ⟨1 - t, ⟨by linarith [h.2], ?_⟩, by simp [level, outward]⟩
    exact lt_of_abs_lt (by rw [abs_sub_comm] at h'; simpa [level] using h')

/-- **A square lies on one side.** The function `F` vanishes on the unit square near the point
`q₀` of its base only there, and decreases from there along a vector that points into the square.
Then it is nowhere positive near the point. -/
private theorem nonpos_of_inward {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x a b r : ℝ} {top : Bool}
    (hb : 0 < b) (hr : 0 < r) (hrx : r ≤ x ∧ r ≤ 1 - x)
    (hFc : ∀ q ∈ Metric.ball (x, level top) r, ContinuousAt F q)
    (hFd : HasFDerivAt F L (x, level top)) (hF0 : F (x, level top) = 0)
    (hL : 0 < L (a, b * outward top))
    (hFne : ∀ q ∈ unitSquare ∩ Metric.ball (x, level top) r, q ≠ (x, level top) → F q ≠ 0)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare ∩ Metric.ball (x, level top) r) : F q ≤ 0 := by
  set q₀ : ℝ × ℝ := (x, level top)
  set d : ℝ × ℝ := (a, b * outward top)
  set S : Set (ℝ × ℝ) :=
    Metric.ball q₀ r ∩ (univ ×ˢ {y : ℝ | outward top * (y - level top) < 0}) with hS
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ S ↔
      p ∈ Metric.ball q₀ r ∧ outward top * (p.2 - level top) < 0 := fun {p} =>
    ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, trivial, h.2⟩⟩
  have hSsq : ∀ p ∈ S, p ∈ unitSquare ∧ p ≠ q₀ := fun p hp => by
    obtain ⟨hpb, hpy⟩ := hmem.1 hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      at hpb
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpb
    refine ⟨⟨⟨by linarith [hrx.1], by linarith [hrx.2]⟩, ?_⟩, fun e => ?_⟩
    · cases top <;> simp [q₀, level, outward] at hpy h3 h4 ⊢ <;> constructor <;> linarith [hrx.1, hrx.2]
    · simp [e, q₀] at hpy
  have hSconv : Convex ℝ S := by
    refine (convex_ball _ _).inter (convex_univ.prod ?_)
    cases top
    · rw [show {y : ℝ | outward false * (y - level false) < 0} = Ioi (level false) from
        Set.ext fun y => by show outward false * (y - _) < 0 ↔ _ < y; simp [outward, level]]
      exact convex_Ioi _
    · rw [show {y : ℝ | outward true * (y - level true) < 0} = Iio (level true) from
        Set.ext fun y => by show outward true * (y - _) < 0 ↔ y < _; simp [outward, level]]
      exact convex_Iio _
  have hlin : HasDerivAt (fun τ : ℝ => q₀ - τ • d) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub q₀
  obtain ⟨q₁, hq₁S, hq₁F⟩ : ∃ p ∈ S, F p < 0 := by
    have hl : HasDerivAt (fun τ : ℝ => F (q₀ - τ • d)) (-L d) 0 :=
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hFd hlin (by simp)).congr_deriv (map_neg L d)
    have hneg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), F (q₀ - τ • d) < 0 := by
      filter_upwards [(hl.tendsto_slope.mono_left (nhdsWithin_mono _
        fun τ (hτ : τ ∈ Ioi 0) => ne_of_gt hτ)).eventually_lt_const (neg_neg_of_pos hL),
        self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
      simp only [slope_def_field, zero_smul, sub_zero, hF0] at hτ
      rw [div_lt_iff₀ hτ0, zero_mul] at hτ
      exact hτ
    have hin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), q₀ - τ • d ∈ S := by
      filter_upwards [nhdsWithin_le_nhds (hlin.continuousAt.eventually_mem
        (Metric.isOpen_ball.mem_nhds (show q₀ - (0 : ℝ) • d ∈ Metric.ball q₀ r by
          simpa using hr))), self_mem_nhdsWithin] with τ hτ (hτ0 : 0 < τ)
      refine hmem.2 ⟨hτ, ?_⟩
      show outward top * (level top - τ * (b * outward top) - level top) < 0
      nlinarith [outward_mul_self top, mul_pos hτ0 hb]
    obtain ⟨τ, h1, h2⟩ := (hneg.and hin).exists
    exact ⟨_, h2, h1⟩
  have hSneg : ∀ p ∈ S, F p < 0 := fun p hp => by
    by_contra h
    obtain ⟨z, hz, hz0⟩ := hSconv.isPreconnected.intermediate_value hq₁S hp
      (fun z hz => (hFc z hz.1).continuousWithinAt) ⟨hq₁F.le, not_lt.1 h⟩
    exact hFne z ⟨(hSsq z hz).1, hz.1⟩ (hSsq z hz).2 hz0
  by_cases h : q ∈ S
  · exact (hSneg q h).le
  -- on the base, a limit of inner points
  have hbase : q.2 = level top := by
    have h := fun h' => h (hmem.2 ⟨hq.2, h'⟩)
    obtain ⟨-, hy1, hy2⟩ := hq.1
    cases top <;> simp [level, outward] at h hy1 hy2 ⊢ <;> linarith
  have hlim : Tendsto (fun τ : ℝ => ((q.1, q.2 - outward top * τ) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 q) :=
    (Continuous.tendsto' (by fun_prop) 0 q (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((hFc q hq.2).tendsto.comp hlim) ?_
  filter_upwards [hlim.eventually (Metric.isOpen_ball.mem_nhds hq.2), self_mem_nhdsWithin]
    with τ hτ (hτ0 : 0 < τ)
  refine (hSneg _ (hmem.2 ⟨hτ, ?_⟩)).le
  show outward top * (q.2 - outward top * τ - level top) < 0
  rw [hbase]
  nlinarith [outward_mul_self top]

/-- An end of a ribbon without free bases is on the base of a coupon, tangent to its square. -/
private theorem exists_isLegAt_end (D : Diagram A B) (hfree : ∀ b, ¬ D.graph.IsFree b)
    {ρ : Fin D.graph.ribbons} (hann : D.graph.annular ρ = false) (b : Bool) :
    ∃ (c : Fin D.graph.coupons) (top : Bool), ∃ x ∈ Ioo (0 : ℝ) 1,
      IsLegAt (D.strand ρ) (D.framing ρ) (D.plaque c) b top x := by
  obtain ⟨c, top, hleg⟩ : ∃ c top, (ρ, b) ∈ D.graph.legs c top := by
    by_contra h
    push Not at h
    exact hfree (ρ, b) ⟨hann, h⟩
  exact ⟨c, top, D.exists_isLegAt hleg⟩

/-- About an end on a coupon the diagram consists of a short piece of the ribbon and a small
piece of the square. -/
private theorem exists_nhd_end (D : Diagram A B) {ρ : Fin D.graph.ribbons} {b : Bool}
    (hann : D.graph.annular ρ = false) {c : Fin D.graph.coupons} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ unitSquare) (hend : D.strand ρ (level b) = D.plaque c q₀) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) :
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ D.strand ρ (level b) ∈ V ∧ ∀ q ∈ V ∩ D.support,
      (∃ t ∈ Icc (0 : ℝ) 1, |t - level b| < δ ∧ D.strand ρ t = q) ∨
        ∃ z ∈ unitSquare ∩ Metric.ball q₀ r, D.plaque c z = q := by
  have hs : level b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [level]
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have h1 : IsCompact (D.strand ρ '' (Icc 0 1 \ Metric.ball (level b) δ)) :=
    (isCompact_Icc.diff Metric.isOpen_ball).image (D.strand_contDiff ρ).continuous
  have h2 : IsCompact (⋃ i : {i : Fin D.graph.ribbons // i ≠ ρ}, D.strand i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (D.strand_contDiff i.1).continuous
  have h3 : IsCompact (⋃ i : {i : Fin D.graph.coupons // i ≠ c}, D.plaque i '' unitSquare) :=
    isCompact_iUnion fun i => hsq.image (D.plaque_contDiff i.1).continuous
  have h4 : IsCompact (D.plaque c '' (unitSquare \ Metric.ball q₀ r)) :=
    (hsq.diff Metric.isOpen_ball).image (D.plaque_contDiff c).continuous
  refine ⟨_, (h1.union (h2.union (h3.union h4))).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro (⟨t, ⟨ht, hts⟩, h⟩ | h | h | ⟨q, ⟨hq, hqs⟩, h⟩)
    · obtain ⟨-, e | ⟨e, -⟩⟩ := D.strand_injective ρ ρ t (level b) ht hs h
      · exact hts (e ▸ Metric.mem_ball_self hδ)
      · exact Bool.false_ne_true (hann.symm.trans e)
    · obtain ⟨i, t, ht, h⟩ := mem_iUnion.1 h
      exact i.2 (D.strand_injective i ρ t (level b) ht hs h).1
    · obtain ⟨i, q, hq, h⟩ := mem_iUnion.1 h
      exact i.2 (D.plaque_injective i c q q₀ hq hq₀ (h.trans hend)).1
    · exact hqs ((D.plaque_injective c c q q₀ hq hq₀ (h.trans hend)).2 ▸ Metric.mem_ball_self hr)
  rintro q ⟨hqK, hq | hq⟩ <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
  · obtain rfl : i = ρ := by
      by_contra hi
      exact hqK (Or.inr (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, t, ht, rfl⟩)))
    refine Or.inl ⟨t, ht, ?_, rfl⟩
    by_contra h
    exact hqK (Or.inl ⟨t, ⟨ht, by rwa [Metric.mem_ball, Real.dist_eq]⟩, rfl⟩)
  · obtain rfl : i = c := by
      by_contra hi
      exact hqK (Or.inr (Or.inr (Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, t, ht, rfl⟩))))
    refine Or.inr ⟨t, ⟨ht, ?_⟩, rfl⟩
    by_contra h
    exact hqK (Or.inr (Or.inr (Or.inr ⟨t, ⟨ht, h⟩, rfl⟩)))

/-- **A crossing near the zero level at an inner parameter.** The smooth function `f` vanishes
on the diagram near the point of the ribbon `ρ` at `s` only there, and grows there in the
direction of the ribbon. Then there is a neighbourhood of the point and there are levels as close
to zero as wanted, each of which meets the diagram in the neighbourhood in one point, an inner
point of the ribbon, across which `f` grows in the direction of the ribbon. -/
theorem exists_inner_crossing (D : Diagram A B) (hfree : ∀ b, ¬ D.graph.IsFree b)
    {ρ : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {W₀ : Set (ℝ × ℝ × ℝ)}
    (hW₀ : IsOpen W₀) (hp : D.strand ρ s ∈ W₀) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f W₀) (hf0 : f (D.strand ρ s) = 0)
    (hd : 0 < fderiv ℝ f (D.strand ρ s) (D.dirVel ρ s))
    (honly : ∀ q ∈ W₀ ∩ D.support, f q = 0 → q = D.strand ρ s) :
    ∃ W : Set (ℝ × ℝ × ℝ), IsOpen W ∧ W ⊆ W₀ ∧ D.strand ρ s ∈ W ∧
      ∀ η > (0 : ℝ), ∃ t ∈ Icc (0 : ℝ) 1, (D.graph.annular ρ = true ∨ t ∈ Ioo (0 : ℝ) 1) ∧
        D.strand ρ t ∈ W ∧ |f (D.strand ρ t)| < η ∧
        0 < fderiv ℝ f (D.strand ρ t) (D.dirVel ρ t) ∧
        ∀ q ∈ W ∩ D.support, f q = f (D.strand ρ t) → q = D.strand ρ t := by
  by_cases hint : D.graph.annular ρ = true ∨ s ∈ Ioo (0 : ℝ) 1
  · exact ⟨W₀, hW₀, subset_rfl, hp, fun η hη => ⟨s, hs, hint, hp, by rw [hf0, abs_zero]; exact hη,
      hd, fun q hq h => honly q hq (h.trans hf0)⟩⟩
  rw [not_or] at hint
  obtain ⟨hann, hsI⟩ := hint
  rw [Bool.not_eq_true] at hann
  obtain ⟨b, rfl⟩ : ∃ b : Bool, s = level b := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact ⟨false, h.symm⟩
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · exact ⟨true, h'⟩
    exact absurd ⟨h, h'⟩ hsI
  set σ := outward (D.graph.dir ρ) with hσ
  obtain ⟨c, top, x, hx, hend, ⟨a₁, b₁, hb₁, htang⟩, -⟩ := exists_isLegAt_end D hfree hann b
  set q₀ : ℝ × ℝ := (x, level top) with hq₀
  have hq₀sq : q₀ ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [q₀, level]⟩
  set γ := D.strand ρ with hγ
  set κ := D.plaque c with hκ
  have hfat : ∀ q ∈ W₀, DifferentiableAt ℝ f q := fun q hq =>
    ((hf.contDiffAt (hW₀.mem_nhds hq)).differentiableAt (by simp))
  -- the function along the ribbon grows away from the end on one side
  set ε : ℝ := -(outward b * σ) with hε
  have hεε : ε * ε = 1 := by
    rw [hε, neg_mul_neg, mul_mul_mul_comm, outward_mul_self, one_mul, hσ, outward_mul_self]
  set G : ℝ → ℝ := fun t => fderiv ℝ f (γ t) (D.dirVel ρ t)
  have hGd : ∀ t, γ t ∈ W₀ → HasDerivAt (fun t => f (γ t)) (σ * G t) t := fun t ht => by
    refine ((hfat _ ht).hasFDerivAt.comp_hasDerivAt t
      ((D.strand_contDiff ρ).differentiable (by simp) t).hasDerivAt).congr_deriv ?_
    show _ = σ * fderiv ℝ f (γ t) (σ • deriv γ t)
    rw [map_smul, smul_eq_mul, ← mul_assoc, hσ, outward_mul_self, one_mul]
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > (0 : ℝ), ∀ t, |t - level b| < δ → γ t ∈ W₀ ∧ 0 < G t := by
    have h1 : ∀ᶠ t in 𝓝 (level b), γ t ∈ W₀ :=
      (D.strand_contDiff ρ).continuous.continuousAt.eventually_mem (hW₀.mem_nhds hp)
    have hG : ContinuousAt G (level b) :=
      (((hf.continuousOn_fderiv_of_isOpen hW₀ (by simp)).continuousAt
        (hW₀.mem_nhds hp)).comp (D.strand_contDiff ρ).continuous.continuousAt).clm_apply
        (((D.strand_contDiff ρ).continuous_deriv (by simp)).const_smul σ).continuousAt
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (hG.eventually (lt_mem_nhds hd)))
    exact ⟨δ, hδ, fun t ht => h (by rwa [Real.dist_eq])⟩
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  set k : ℝ → ℝ := fun τ => ε * f (γ (level b - outward b * τ)) with hk
  have hk0 : k 0 = 0 := by simp [hk, hf0, γ]
  have hparam : ∀ τ ∈ Ico 0 δ', |(level b - outward b * τ) - level b| < δ := fun τ hτ => by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
      show |outward b| = 1 by cases b <;> simp [outward], one_mul, abs_of_nonneg hτ.1]
    exact hτ.2.trans_le (min_le_left _ _)
  have hkd : ∀ τ ∈ Ico 0 δ', HasDerivAt k (G (level b - outward b * τ)) τ := fun τ hτ => by
    refine (((hGd _ (hδI _ (hparam τ hτ)).1).comp τ
      (((hasDerivAt_id τ).const_mul (outward b)).const_sub (level b))).const_mul ε).congr_deriv ?_
    calc ε * (σ * G (level b - outward b * τ) * -(outward b * 1))
        = ε * ε * G (level b - outward b * τ) := by rw [hε]; ring
      _ = G (level b - outward b * τ) := by rw [hεε, one_mul]
  have hmono : StrictMonoOn k (Ico 0 δ') := strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun τ hτ => (hkd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => by
      rw [interior_Ico] at hτ
      rw [(hkd τ ⟨hτ.1.le, hτ.2⟩).deriv]
      exact (hδI _ (hparam τ ⟨hτ.1.le, hτ.2⟩)).2
  -- the square lies on the other side
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.eventually_nhds_iff.1
    ((D.plaque_contDiff c).continuous.continuousAt.eventually_mem
      (hW₀.mem_nhds (show κ q₀ ∈ W₀ from hend ▸ hp)))
  set r := min r₀ (min x (1 - x)) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hx.1 (sub_pos.2 hx.2))
  set F : ℝ × ℝ → ℝ := fun q => ε * f (κ q) with hF
  have hball : ∀ q ∈ Metric.ball q₀ r, κ q ∈ W₀ := fun q hq =>
    hr₀W (lt_of_lt_of_le hq (min_le_left _ _))
  have hF0 : F q₀ = 0 := by
    show ε * f (κ q₀) = 0
    rw [← hend, hf0, mul_zero]
  have hFne : ∀ q ∈ unitSquare ∩ Metric.ball q₀ r, q ≠ q₀ → F q ≠ 0 := fun q hq hne h => by
    have hfq : f (κ q) = 0 := (mul_eq_zero.1 h).resolve_left fun e => by simp [e] at hεε
    have := honly _ ⟨hball q hq.2, Or.inr (mem_iUnion.2 ⟨c, q, hq.1, rfl⟩)⟩ hfq
    exact hne (D.plaque_injective c c q q₀ hq.1 hq₀sq (this.trans hend)).2
  have hFc : ∀ q ∈ Metric.ball q₀ r, ContinuousAt F q := fun q hq =>
    ((hfat _ (hball q hq)).continuousAt.comp
      (D.plaque_contDiff c).continuous.continuousAt).const_mul ε
  have hFd : HasFDerivAt F (ε • (fderiv ℝ f (κ q₀)).comp (fderiv ℝ κ q₀)) q₀ :=
    ((hfat _ (hball _ (Metric.mem_ball_self hr0))).hasFDerivAt.comp q₀
      ((D.plaque_contDiff c).differentiable (by simp) q₀).hasFDerivAt).const_mul ε
  have hd1 : fderiv ℝ κ q₀ (a₁, b₁ * outward top) = -outward b • deriv γ (level b) := by
    rw [htang, show ((a₁, b₁ * outward top) : ℝ × ℝ) =
      a₁ • (1, 0) + (b₁ * outward top) • (0, 1) by simp, map_add, map_smul, map_smul]
  have hdval : 0 < (ε • (fderiv ℝ f (κ q₀)).comp (fderiv ℝ κ q₀)) (a₁, b₁ * outward top) := by
    show 0 < ε * fderiv ℝ f (κ q₀) (fderiv ℝ κ q₀ (a₁, b₁ * outward top))
    rw [hd1, ← hend, map_smul, smul_eq_mul]
    have hd' : 0 < σ * fderiv ℝ f (γ (level b)) (deriv γ (level b)) := by
      rw [← smul_eq_mul, ← map_smul]
      exact hd
    refine hd'.trans_eq ?_
    rw [hε]
    calc σ * fderiv ℝ f (γ (level b)) (deriv γ (level b))
        = outward b * outward b * (σ * fderiv ℝ f (γ (level b)) (deriv γ (level b))) := by
          rw [outward_mul_self, one_mul]
      _ = _ := by ring
  have hFle : ∀ q ∈ unitSquare ∩ Metric.ball q₀ r, F q ≤ 0 := fun q hq =>
    nonpos_of_inward hb₁ hr0 ⟨(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩ hFc hFd hF0 hdval hFne hq
  obtain ⟨V, hV, hpV, hVD⟩ := exists_nhd_end D hann hq₀sq hend hδ'0 hr0
  refine ⟨W₀ ∩ V, hW₀.inter hV, inter_subset_left, ⟨hp, hpV⟩, fun η hη => ?_⟩
  obtain ⟨δ₂, hδ₂, hW⟩ := Metric.eventually_nhds_iff.1
    (((D.strand_contDiff ρ).continuous.comp
      (show Continuous fun τ : ℝ => level b - outward b * τ by fun_prop)).continuousAt.eventually_mem
      (x := (0 : ℝ)) ((hW₀.inter hV).mem_nhds
        (show γ (level b - outward b * 0) ∈ W₀ ∩ V by simpa [hγ] using ⟨hp, hpV⟩)))
  set τ₁ := min δ₂ δ' / 2 with hτ₁_def
  have hτ₁0 : 0 < τ₁ := by positivity
  have hτ₁2 : τ₁ < δ₂ ∧ τ₁ < δ' :=
    ⟨by linarith [min_le_left δ₂ δ', show min δ₂ δ' / 2 = τ₁ from rfl, lt_min hδ₂ hδ'0],
      by linarith [min_le_right δ₂ δ', show min δ₂ δ' / 2 = τ₁ from rfl, lt_min hδ₂ hδ'0]⟩
  have hk1 : 0 < k τ₁ := hk0 ▸ hmono ⟨le_rfl, hδ'0⟩ ⟨hτ₁0.le, hτ₁2.2⟩ hτ₁0
  set z := min (η / 2) (k τ₁) with hz
  have hz0 : 0 < z := lt_min (by linarith) hk1
  obtain ⟨τ, hτ, hkτ⟩ := intermediate_value_Icc hτ₁0.le
    (fun τ hτ => (hkd τ ⟨hτ.1, hτ.2.trans_lt hτ₁2.2⟩).continuousAt.continuousWithinAt)
    (show z ∈ Icc (k 0) (k τ₁) from ⟨hk0.symm ▸ hz0.le, min_le_right _ _⟩)
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e => by
    rw [← e, hk0] at hkτ
    exact hz0.ne hkτ
  have hτd : τ ∈ Ico 0 δ' := ⟨hτ0.le, hτ.2.trans_lt hτ₁2.2⟩
  have htI : level b - outward b * τ ∈ Ioo (0 : ℝ) 1 :=
    end_sub_mem_Ioo ⟨hτ0, hτd.2.trans_le (by linarith [min_le_right δ (1 / 2 : ℝ)])⟩
  have hfz : f (γ (level b - outward b * τ)) = ε * z := by
    rw [← hkτ]
    show _ = ε * (ε * f (γ (level b - outward b * τ)))
    rw [← mul_assoc, hεε, one_mul]
  refine ⟨_, Ioo_subset_Icc_self htI, Or.inr htI,
    hW (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ0.le]; exact hτ.2.trans_lt hτ₁2.1),
    ?_, (hδI _ (hparam τ hτd)).2, ?_⟩
  · rw [hfz, abs_mul, show |ε| = 1 by
      rw [hε, hσ]; cases b <;> cases D.graph.dir ρ <;> simp [outward], one_mul, abs_of_pos hz0]
    exact (min_le_left _ _).trans_lt (by linarith)
  rintro q ⟨⟨-, hqV⟩, hqD⟩ hfq
  rw [hfz] at hfq
  rcases hVD q ⟨hqV, hqD⟩ with ⟨t, ht, htb, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨τ', hτ', rfl⟩ := exists_end_sub ht htb
    have : k τ' = k τ := by
      rw [hkτ]
      show ε * f (γ (level b - outward b * τ')) = z
      rw [hfq, ← mul_assoc, hεε, one_mul]
    rw [hmono.injOn hτ' hτd this]
  · have := hFle t ht
    simp only [hF, hκ, hfq, ← mul_assoc, hεε, one_mul] at this
    exact absurd this (not_le.2 hz0)

end RibbonGraphB.Diagram

end
