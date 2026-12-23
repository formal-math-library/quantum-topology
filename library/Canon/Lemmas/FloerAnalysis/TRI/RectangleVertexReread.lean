/-
The neighbourhoods of a configuration with a disc at the first vertex, read in the frame.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEndSet
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexReread.Basic

/-!
# The first vertex read in the frame of the rectangle

The reading with the vertex `-i` on top and the half turn of the strip differ, deep at this
vertex, by a translation in time up to an error that tends to zero uniformly, also for converging
heights.  So maps are near a rectangle with a disc at `-i` in one of the two readings if and only
if they are so in the other (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.eventually_isNearVertex_of_coordinates`: nearness in the other reading.
* `FloerAnalysis.exists_inverse_coordinates`: the coordinates of the converse change.
* `FloerAnalysis.exists_frameEndSet_subset_vertexEndSet`,
  `FloerAnalysis.exists_vertexEndSet_subset_frameEndSet`: the two families are cofinal.
-/

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn HasLimits splice)

/-- Deep points of the strip are near the end `i`. -/
theorem exists_stripPointIn_mem {O : Set (Metric.closedBall (0 : ℂ) 1)}
    (hO : O ∈ 𝓝 (vertexPoint 0)) : ∃ T, ∀ s t, T ≤ t → stripPointIn s t ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨T, hT⟩ := (hasLimits_stripPointIn
    (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))).atTop ε hε
  exact ⟨T, fun s t ht => hεO (hT s t ht)⟩

/-- Points of bounded times of the strip avoid a neighbourhood of the end `i`. -/
theorem exists_nhds_stripPointIn_notMem (T : ℝ) :
    ∃ W ∈ 𝓝 (vertexPoint 0), ∀ s t, t ≤ T → stripPointIn s t ∉ W := by
  simpa [vertexReading] using exists_nhds_vertexReading_notMem 0 T

/-- A map of the disc injective at the end `i` keeps the points outside a neighbourhood of it away
from the image of the end. -/
theorem exists_forall_le_dist_of_notMem {K : Type*} [MetricSpace K]
    {g₀ : C(Metric.closedBall (0 : ℂ) 1, K)} (hinj : Function.Injective g₀)
    {W : Set (Metric.closedBall (0 : ℂ) 1)} (hW : W ∈ 𝓝 (vertexPoint 0)) :
    ∃ r > 0, ∀ z ∉ W, r ≤ dist (g₀ z) (g₀ (vertexPoint 0)) := by
  have hK : IsCompact (g₀ '' (interior W)ᶜ) :=
    isOpen_interior.isClosed_compl.isCompact.image g₀.continuous
  have hP : g₀ (vertexPoint 0) ∉ g₀ '' (interior W)ᶜ := by
    rintro ⟨z, hz, e⟩
    exact hz (hinj e ▸ mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hP)
  exact ⟨r, hr, fun z hz => not_lt.1 fun hlt =>
    hsub hlt ⟨z, fun hi => hz (interior_subset hi), rfl⟩⟩

variable {X : Type*} [MetricSpace X]

/-- Maps near a configuration in one reading of a vertex are near it in another reading that
differs from it, deep in the strip, by a translation up to an error tending to zero. -/
theorem eventually_isNearVertex_of_coordinates {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
    {U D : C(Metric.closedBall (0 : ℂ) 1, X)}
    {g g' : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    {g₀ g₀' : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hg : Tendsto g atTop (𝓝 g₀)) (hg' : Tendsto g' atTop (𝓝 g₀'))
    (hsurj : ∀ᶠ n in atTop, Function.Surjective (g' n)) (hinj : Function.Injective g₀)
    (htop : g₀ (vertexPoint 0) = g₀' (vertexPoint 0))
    (hnode : D (vertexPoint 2) = U (g₀ (vertexPoint 0)))
    {η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 s ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hπ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
      g n (stripPointIn s t) = g' n (stripPointIn (η n (s, t)).1 (η n (s, t)).2))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (g₀' (stripPointIn s t)))
      (fun s t => D (stripPointIn s t)) ε fun s t => f n (g' n (stripPointIn s t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearVertex (fun s t => U (g₀ (stripPointIn s t)))
      (fun s t => D (stripPointIn s t)) ε fun s t => f n (g n (stripPointIn s t)) := by
  set y := U (g₀ (vertexPoint 0)) with hy
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨ρU, hρU, hU⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) (ε / 8) hδ
  obtain ⟨ηD, hηD, hD⟩ := exists_forall_dist_lt_of_hasLimits (hasLimits_stripPointIn D)
    (D.continuous.comp GLUB.continuous_stripPointIn) hδ
  obtain ⟨RD, hRD⟩ := (hasLimits_stripPointIn D).atBot (ε / 8) hδ
  obtain ⟨R₀, hR₀⟩ := (hasLimits_stripPointIn (U.comp g₀)).atTop (ε / 8) hδ
  obtain ⟨R₁, hR₁⟩ := (hasLimits_stripPointIn (U.comp g₀')).atTop (ε / 8) hδ
  simp only [ContinuousMap.comp_apply, ← htop, ← hy] at hR₀ hR₁
  rw [hnode] at hRD
  obtain ⟨Tη, hTη⟩ := hη (min ηD 1) (lt_min hηD one_pos)
  set T := max T₀ Tη with hT
  -- the points of bounded times are read outside a neighbourhood of the end
  obtain ⟨W₀, hW₀, hW₀'⟩ := exists_nhds_stripPointIn_notMem T
  obtain ⟨r, hr, hfar⟩ := exists_forall_le_dist_of_notMem hinj hW₀
  set W := g₀' ⁻¹' Metric.ball (g₀' (vertexPoint 0)) (r / 3)
  have hWn : W ∈ 𝓝 (vertexPoint 0) :=
    g₀'.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨R, hR⟩ := exists_stripPointIn_mem hWn
  set G := |R| + |RD| + |R₀| + |R₁| + |c| + |T| + 2 + ε⁻¹ with hG
  have hGpos : 0 < G := by positivity
  have hcl : ∀ (n : ℕ) (b δ : ℝ), 2 * G < b →
      (∀ s t, dist (f n (g' n (stripPointIn s t))) (splice (fun s t => U (g₀' (stripPointIn s t)))
        (fun s t => D (stripPointIn s t)) 0 b s t) ≤ δ) →
      ∀ ζ ∉ W, dist (f n (g' n ζ)) (U (g₀' ζ)) ≤ δ := by
    intro n b δ hb hd ζ hζ
    have : R ≤ G := by
      linarith [le_abs_self R, abs_nonneg RD, abs_nonneg R₀, abs_nonneg R₁, abs_nonneg c,
        abs_nonneg T, inv_pos.2 hε]
    have hlow : ∀ s t, t ≤ R → dist (f n (g' n (stripPointIn s t)))
        (U (g₀' (stripPointIn s t))) ≤ δ := fun s t ht => by
      have h1 := hd s t
      simp only [splice, sub_zero, zero_add] at h1
      have hle : t ≤ b / 2 := by linarith
      rwa [if_pos hle] at h1
    rcases StripPath.eq_or_mem_range ζ with e | e | ⟨⟨t, s⟩, e⟩
    · have hb' : Tendsto (fun t => stripPointIn (0 : Icc (0 : ℝ) 1) t) atBot
          (𝓝 (vertexPoint 2)) := Metric.tendsto_nhds.2 fun δ hδ => by
        obtain ⟨R', hR'⟩ := (hasLimits_stripPointIn
          (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))).atBot δ hδ
        filter_upwards [eventually_le_atBot R'] with t ht using hR' 0 t ht
      rw [show ζ = vertexPoint 2 from e.trans
        (Subtype.ext (by simp [StripPath.bottomPoint, vertexPoint]))]
      exact le_of_tendsto ((((f n).comp (g' n)).continuous.dist
        (U.comp g₀').continuous).continuousAt.tendsto.comp hb')
        ((eventually_le_atBot R).mono fun t ht => hlow 0 t ht)
    · refine absurd ?_ hζ
      rw [show ζ = vertexPoint 0 from e.trans
        (Subtype.ext (by simp [StripPath.topPoint, vertexPoint]))]
      exact mem_of_mem_nhds hWn
    · subst e
      exact hlow s t (not_lt.1 fun hlt => hζ (hR s t hlt.le))
  filter_upwards [hsurj, hπ, hTη, h (min (ε / 8) (2 * G)⁻¹) (by positivity),
    Metric.tendsto_nhds.1 hg (min (ρU / 2) (r / 3)) (by positivity),
    Metric.tendsto_nhds.1 hg' (min (ρU / 2) (r / 3)) (by positivity)] with n hs hp hn hnear hgn hgn'
  obtain ⟨b, δ, hδb, hb, hd⟩ := hnear
  replace hδb : δ ≤ ε / 8 := hδb.le.trans (min_le_left _ _)
  replace hb : 2 * G < b := lt_of_le_of_lt
    ((inv_inv (2 * G)).symm.trans_le (inv_anti₀ (by positivity) (min_le_right _ _))) hb
  have hread : ∀ z ζ, g n z = g' n ζ → dist (U (g₀' ζ)) (U (g₀ z)) < ε / 8 := fun z ζ e => by
    refine hU ?_
    have h1 := ((g n).dist_apply_le_dist (g := g₀) z).trans_lt (hgn.trans_le (min_le_left _ _))
    have h2 := ((g' n).dist_apply_le_dist (g := g₀') ζ).trans_lt (hgn'.trans_le (min_le_left _ _))
    rw [e] at h1
    linarith [dist_triangle_left (g₀' ζ) (g₀ z) (g' n ζ)]
  have := le_abs_self c
  have := neg_abs_le c
  have := le_abs_self R₀
  have := le_abs_self R₁
  have := neg_abs_le RD
  have := le_abs_self T
  have := abs_nonneg R
  have := abs_nonneg RD
  have := abs_nonneg R₀
  have := abs_nonneg R₁
  have := abs_nonneg T
  have := inv_pos.2 hε
  refine ⟨b - c, ε / 2, half_lt_self hε, by linarith, fun s t => ?_⟩
  simp only [splice, sub_zero, zero_add]
  by_cases hlow : t ≤ T
  · have hle : t ≤ (b - c) / 2 := by linarith
    rw [if_pos hle]
    obtain ⟨ζ, hζ⟩ := hs (g n (stripPointIn s t))
    have hout : ζ ∉ W := fun hin => by
      have h1 := hfar _ (hW₀' s t hlow)
      have h2 := ((g n).dist_apply_le_dist (g := g₀) (stripPointIn s t)).trans_lt
        (hgn.trans_le (min_le_right _ _))
      have h3 := ((g' n).dist_apply_le_dist (g := g₀') ζ).trans_lt
        (hgn'.trans_le (min_le_right _ _))
      have h4 : dist (g₀' ζ) (g₀' (vertexPoint 0)) < r / 3 := hin
      rw [hζ] at h3
      rw [← htop] at h4
      linarith [dist_triangle4 (g₀ (stripPointIn s t)) (g n (stripPointIn s t)) (g₀' ζ)
        (g₀ (vertexPoint 0)), dist_comm (g n (stripPointIn s t)) (g₀ (stripPointIn s t))]
    have h1 := hcl n b δ hb hd ζ hout
    rw [hζ] at h1
    linarith [dist_triangle (f n (g n (stripPointIn s t))) (U (g₀' ζ))
      (U (g₀ (stripPointIn s t))), hread _ _ hζ.symm]
  push Not at hlow
  have heq := hp s t ((le_max_left _ _).trans hlow.le)
  obtain ⟨e1, e2⟩ := hn s t ((le_max_right _ _).trans hlow.le)
  obtain ⟨e2l, e2r⟩ := abs_le.1 (e2.trans (min_le_right _ _))
  have h1 := hd (η n (s, t)).1 (η n (s, t)).2
  simp only [splice, sub_zero, zero_add] at h1
  rw [← heq] at h1
  set s' := (η n (s, t)).1
  set t' := (η n (s, t)).2
  have hmid : ∀ {P Q : X}, dist P y < ε / 8 → dist Q y < ε / 8 →
      dist (f n (g n (stripPointIn s t))) P ≤ δ →
      dist (f n (g n (stripPointIn s t))) Q ≤ ε / 2 := fun {P Q} hP hQ hfP => by
    linarith [dist_triangle (f n (g n (stripPointIn s t))) P Q, dist_triangle_right P Q y]
  split_ifs with hl
  · split_ifs at h1 with hl'
    · linarith [dist_triangle (f n (g n (stripPointIn s t))) (U (g₀' (stripPointIn s' t')))
        (U (g₀ (stripPointIn s t))), hread _ _ heq]
    · exact hmid (hRD s' (t' - b) (by linarith)) (hR₀ s t (by linarith)) h1
  · split_ifs at h1 with hl'
    · exact hmid (hR₁ s' t' (by linarith)) (hRD s (t - (b - c)) (by linarith)) h1
    · have h2 := hD s s' (t - (b - c)) (t' - b) (e1.trans (min_le_left _ _)) (by
        rw [show t' - b - (t - (b - c)) = t' - (t + c) by ring]
        exact e2.trans (min_le_left _ _))
      linarith [dist_triangle (f n (g n (stripPointIn s t))) (D (stripPointIn s' (t' - b)))
        (D (stripPointIn s (t - (b - c))))]

/-- The coordinates of a change of readings can be inverted deep in the strip. -/
theorem exists_inverse_coordinates
    {g g' : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    {g₀ g₀' : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hg : Tendsto g atTop (𝓝 g₀)) (hg' : Tendsto g' atTop (𝓝 g₀'))
    (hsurj : ∀ᶠ n in atTop, Function.Surjective (g n))
    (hinj' : ∀ᶠ n in atTop, Function.Injective (g' n)) (hinj : Function.Injective g₀)
    (htop : g₀ (vertexPoint 0) = g₀' (vertexPoint 0))
    (htopn : ∀ᶠ n in atTop, g n (vertexPoint 0) = g' n (vertexPoint 0))
    {η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 s ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hπ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t →
      g n (stripPointIn s t) = g' n (stripPointIn (η n (s, t)).1 (η n (s, t)).2)) :
    ∃ (η' : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (T₀' : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η' n (s, t)).1 s ≤ ε ∧ |(η' n (s, t)).2 - (t + -c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s t, T₀' ≤ t →
        g' n (stripPointIn s t) = g n (stripPointIn (η' n (s, t)).1 (η' n (s, t)).2) := by
  classical
  set η' : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ := fun n p =>
    if hq : ∃ q : Icc (0 : ℝ) 1 × ℝ, g' n (stripPointIn p.1 p.2) = g n (stripPointIn q.1 q.2)
      then hq.choose else p with hη'
  have key : ∀ T, ∃ T', ∀ᶠ n in atTop, ∀ s t, T' ≤ t →
      g' n (stripPointIn s t) = g n (stripPointIn (η' n (s, t)).1 (η' n (s, t)).2) ∧
        T < (η' n (s, t)).2 := by
    intro T
    obtain ⟨W₁, hW₁, hW₁'⟩ := exists_nhds_stripPointIn_notMem T
    have hb : (StripPath.bottomPoint : Metric.closedBall (0 : ℂ) 1) ≠ vertexPoint 0 := fun e => by
      have e' := congrArg Subtype.val e
      simp [StripPath.bottomPoint, vertexPoint, Complex.ext_iff] at e'
      linarith
    set W := W₁ ∩ {StripPath.bottomPoint}ᶜ
    have hWn : W ∈ 𝓝 (vertexPoint 0) :=
      inter_mem hW₁ (isOpen_compl_singleton.mem_nhds hb.symm)
    obtain ⟨r, hr, hfar⟩ := exists_forall_le_dist_of_notMem hinj hWn
    obtain ⟨T', hT'⟩ := exists_stripPointIn_mem
      (g₀'.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (show 0 < r / 3 by
        positivity)) : g₀' ⁻¹' Metric.ball (g₀' (vertexPoint 0)) (r / 3) ∈ 𝓝 (vertexPoint 0))
    refine ⟨T', ?_⟩
    filter_upwards [hsurj, hinj', htopn, Metric.tendsto_nhds.1 hg (r / 3) (by positivity),
      Metric.tendsto_nhds.1 hg' (r / 3) (by positivity)] with n hs hi htn hgn hgn' s t ht
    have hnear : ∀ z, g n z = g' n (stripPointIn s t) → z ∈ W := fun z hz => by
      by_contra hout
      have h1 := hfar z hout
      have h2 := ((g n).dist_apply_le_dist (g := g₀) z).trans_lt hgn
      have h3 := ((g' n).dist_apply_le_dist (g := g₀') (stripPointIn s t)).trans_lt hgn'
      have h4 : dist (g₀' (stripPointIn s t)) (g₀' (vertexPoint 0)) < r / 3 := hT' s t ht
      rw [hz] at h2
      rw [← htop] at h4
      linarith [dist_triangle4 (g₀ z) (g' n (stripPointIn s t)) (g₀' (stripPointIn s t))
        (g₀ (vertexPoint 0)), dist_comm (g₀ z) (g' n (stripPointIn s t))]
    have hex : ∃ q : Icc (0 : ℝ) 1 × ℝ,
        g' n (stripPointIn s t) = g n (stripPointIn q.1 q.2) := by
      obtain ⟨z, hz⟩ := hs (g' n (stripPointIn s t))
      rcases StripPath.eq_or_mem_range z with e | e | ⟨⟨t₁, s₁⟩, e⟩
      · exact absurd (mem_singleton_iff.2 e) (hnear z hz).2
      · have e' : z = vertexPoint 0 :=
          e.trans (Subtype.ext (by simp [StripPath.topPoint, vertexPoint]))
        rw [e', htn] at hz
        exact absurd ((hi hz).symm.trans
          (Subtype.ext (by simp [StripPath.topPoint, vertexPoint]) :
            vertexPoint 0 = StripPath.topPoint)) (StripPath.stripPoint_ne_topPoint (t, s))
      · exact ⟨(s₁, t₁), by subst e; exact hz.symm⟩
    have hq : g' n (stripPointIn s t) = g n (stripPointIn (η' n (s, t)).1 (η' n (s, t)).2) := by
      simp only [hη', dif_pos hex]
      exact hex.choose_spec
    exact ⟨hq, not_le.1 fun hle => hW₁' _ _ hle (hnear _ hq.symm).1⟩
  obtain ⟨T₁, hT₁⟩ := key T₀
  refine ⟨η', T₁, fun ε hε => ?_, hT₁.mono fun n hn s t ht => (hn s t ht).1⟩
  obtain ⟨Tε, hTε⟩ := hη ε hε
  obtain ⟨T, hT⟩ := key (max T₀ Tε)
  refine ⟨T, ?_⟩
  filter_upwards [hT, hπ, hTε, hinj'] with n hn hp hnε hi s t ht
  obtain ⟨hq, hbig⟩ := hn s t ht
  obtain ⟨e1, e2⟩ := hnε _ _ ((le_max_right _ _).trans hbig.le)
  have he := hi (hq.trans (hp _ _ ((le_max_left _ _).trans hbig.le)))
  obtain ⟨et, es⟩ := Prod.mk.injEq .. ▸ StripPath.stripPoint_injective he
  rw [Prod.mk.eta, ← es, dist_comm] at e1
  rw [Prod.mk.eta, ← et, abs_sub_comm] at e2
  refine ⟨e1, le_of_eq_of_le ?_ e2⟩
  congr 1
  ring

/-- The readings at the vertex `-i` of rectangles of converging heights and the half turn. -/
theorem exists_coordinates_vertexTurn_zero {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀))
    (hh₀ : 0 < h₀) :
    ∃ (η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
        dist (η n (s, t)).1 s ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → vertexTurn 0 (h n) (stripPointIn s t) =
        Duality.halfTurn (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))
          (stripPointIn (η n (s, t)).1 (η n (s, t)).2) := by
  obtain ⟨η, c, T₀, hη, hread⟩ := exists_rectangleReading_bottom hh hh₀
  refine ⟨fun n p => (unitInterval.symm (η n p).1, (η n p).2), c, T₀, fun ε hε => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hη ε hε
    refine ⟨T, hT.mono fun n hn s t ht => ⟨?_, (hn s t ht).2⟩⟩
    have h1 := (hn s t ht).1
    rw [Subtype.dist_eq, Real.dist_eq] at h1 ⊢
    simp only [unitInterval.coe_symm_eq] at h1 ⊢
    rwa [show (1 : ℝ) - ((η n (s, t)).1 : ℝ) - s = -(((η n (s, t)).1 : ℝ) - (1 - s)) by ring,
      abs_neg]
  · refine hread.mono fun n hn s t ht => (hn s t ht).trans (Subtype.ext ?_)
    have := endPoint_symm (unitInterval.symm (η n (s, t)).1) (η n (s, t)).2
    rw [unitInterval.symm_symm] at this
    exact this

/-! ### The two families of neighbourhoods -/

variable {A : Type*} {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {ℓ : A → ℝ} {h₀ : ℝ}
  {U D : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- Neighbourhoods that contain, from some index on, every sequence of the first family contain
one of them. -/
theorem exists_subset_of_forall_seq {N : ℝ → Set A} {S : Set A}
    (hmono : ∀ ε ε', 0 < ε → ε ≤ ε' → N ε ⊆ N ε')
    (h : ∀ a : ℕ → A, (∀ ε > 0, ∀ᶠ n in atTop, a n ∈ N ε) → ∀ᶠ n in atTop, a n ∈ S) :
    ∃ ε > 0, N ε ⊆ S := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ a, a ∈ N (1 / (n + 1 : ℝ)) ∧ a ∉ S := fun n =>
    not_subset.1 (hno _ (by positivity))
  choose a ha haS using hex
  obtain ⟨n, hn⟩ := (h a fun ε hε =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).mono fun n hn =>
      hmono _ _ (by positivity) hn.le (ha n)).exists
  exact haS n hn

/-- The neighbourhoods at the first vertex in its reading grow with the radius. -/
theorem vertexEndSet_subset_vertexEndSet (m : Fin 4) {ε ε' : ℝ} (hε : 0 < ε) (hle : ε ≤ ε') :
    vertexEndSet ev ℓ m h₀ U D ε ⊆ vertexEndSet ev ℓ m h₀ U D ε' :=
  fun _ ha => ⟨ha.1.trans_le hle, ha.2.mono hε hle⟩

/-- The neighbourhoods in the frame grow with the radius. -/
theorem frameEndSet_subset_frameEndSet (j : Bool) {ε ε' : ℝ} (hε : 0 < ε) (hle : ε ≤ ε') :
    frameEndSet ev ℓ j h₀ U D ε ⊆ frameEndSet ev ℓ j h₀ U D ε' :=
  fun _ ha => ⟨ha.1.trans_le hle, ha.2.mono hε hle⟩

/-- The ends of the first vertex in the two readings. -/
private theorem vertexTurn_zero_top (hh₀ : 0 < h₀) :
    vertexTurn 0 h₀ (vertexPoint 0) =
        Duality.halfTurn (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1)) (vertexPoint 0) ∧
      vertexTurn 0 h₀ (vertexPoint 0) = rectangleVertex h₀ 0 := by
  have e := vertexTurn_I 0 hh₀ (ζ := vertexPoint 0) (by simp [vertexPoint])
  refine ⟨e.trans (Subtype.ext ?_), e⟩
  simp [rectangleVertex, endVertex, Duality.halfTurn, vertexPoint, Duality.negDisk]

/-- The half turn of the disc is a bijection. -/
private theorem bijective_halfTurn_id :
    Function.Bijective (Duality.halfTurn (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1))) :=
  Function.bijective_iff_has_inverse.2
    ⟨_, fun z => DFunLike.congr_fun (Duality.halfTurn_halfTurn (ContinuousMap.id _)) z,
      fun z => DFunLike.congr_fun (Duality.halfTurn_halfTurn (ContinuousMap.id _)) z⟩

/-- **Near in the frame is near with the first vertex on top.** -/
theorem exists_frameEndSet_subset_vertexEndSet (hh₀ : 0 < h₀)
    (hnode : Duality.halfTurn D (vertexPoint 2) = U (rectangleVertex h₀ 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, frameEndSet ev ℓ true h₀ U D ε' ⊆
      vertexEndSet ev ℓ 0 h₀ U (Duality.halfTurn D) ε := by
  refine exists_subset_of_forall_seq (fun _ _ => frameEndSet_subset_frameEndSet true)
    fun a ha => ?_
  have hh : Tendsto (fun n => ℓ (a n)) atTop (𝓝 h₀) :=
    Metric.tendsto_nhds.2 fun δ hδ => (ha δ hδ).mono fun n hn => hn.1
  obtain ⟨η, c, T₀, hη, hπ⟩ := exists_coordinates_vertexTurn_zero hh hh₀
  obtain ⟨e₀, eV⟩ := vertexTurn_zero_top hh₀
  filter_upwards [Metric.tendsto_nhds.1 hh ε hε, eventually_isNearVertex_of_coordinates
    (f := fun n => ev (a n)) (U := U) (D := Duality.halfTurn D)
    (((continuousOn_vertexTurn 0).continuousAt (Ioi_mem_nhds hh₀)).tendsto.comp hh)
    (tendsto_const_nhds (x := Duality.halfTurn (ContinuousMap.id _)))
    (Eventually.of_forall fun _ => bijective_halfTurn_id.2) (injective_vertexTurn 0 h₀) e₀
    (eV ▸ hnode) hη hπ (fun δ hδ => (ha δ hδ).mono fun n hn => hn.2) hε] with n h1 h2
  exact ⟨h1, h2⟩

/-- **Near with the first vertex on top is near in the frame.** -/
theorem exists_vertexEndSet_subset_frameEndSet (hh₀ : 0 < h₀)
    (hnode : Duality.halfTurn D (vertexPoint 2) = U (rectangleVertex h₀ 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, vertexEndSet ev ℓ 0 h₀ U (Duality.halfTurn D) ε' ⊆
      frameEndSet ev ℓ true h₀ U D ε := by
  refine exists_subset_of_forall_seq (fun _ _ => vertexEndSet_subset_vertexEndSet 0)
    fun a ha => ?_
  have hh : Tendsto (fun n => ℓ (a n)) atTop (𝓝 h₀) :=
    Metric.tendsto_nhds.2 fun δ hδ => (ha δ hδ).mono fun n hn => hn.1
  obtain ⟨η, c, T₀, hη, hπ⟩ := exists_coordinates_vertexTurn_zero hh hh₀
  obtain ⟨e₀, eV⟩ := vertexTurn_zero_top hh₀
  have hg := ((continuousOn_vertexTurn 0).continuousAt (Ioi_mem_nhds hh₀)).tendsto.comp hh
  obtain ⟨η', T₁, hη', hπ'⟩ := exists_inverse_coordinates hg
    (tendsto_const_nhds (x := Duality.halfTurn (ContinuousMap.id _)))
    (Eventually.of_forall fun n => surjective_vertexTurn 0 _)
    (Eventually.of_forall fun _ => bijective_halfTurn_id.1) (injective_vertexTurn 0 h₀) e₀
    ((hh.eventually_const_lt hh₀).mono fun n hn => (vertexTurn_zero_top hn).1) hη hπ
  filter_upwards [Metric.tendsto_nhds.1 hh ε hε, eventually_isNearVertex_of_coordinates
    (f := fun n => ev (a n)) (U := U) (D := Duality.halfTurn D)
    (tendsto_const_nhds (x := Duality.halfTurn (ContinuousMap.id _))) hg
    (Eventually.of_forall fun n => surjective_vertexTurn 0 _) bijective_halfTurn_id.1 e₀.symm
    ((e₀.symm.trans eV) ▸ hnode) hη' hπ'
    (fun δ hδ => (ha δ hδ).mono fun n hn => hn.2) hε] with n h1 h2
  exact ⟨h1, h2⟩

end FloerAnalysis
