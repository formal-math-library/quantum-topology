/-
Sequences that break once at a vertex are near a triangle with a disc at that vertex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BrokenEnd
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing

/-!
# Breaking once at a vertex

A sequence that converges away from one vertex and breaks there into one strip is, in coordinates
that put the vertex on top, uniformly close to the limit followed by that strip at a late time:
it enters the neighbourhoods of the broken configuration (Ozsváth and Szabó, proof of
Theorem 8.12).  Any translate of the strip serves.

## Main results

* `FloerAnalysis.eventually_isNearVertex`: the neighbourhoods are entered.
* `FloerAnalysis.BreaksOnceAt.exists_isNearVertex_top`, `..._side`, `..._bottom`: at the three
  vertices of the triangle, in their coordinates on top.
-/

open Complex Filter Set Topology
open FloerAnalysis.CornerBreaking

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X]

/-- The value at a time is near the value of a constant arc. -/
theorem dist_apply_le_of_dist_le {p : C(Icc (0 : ℝ) 1, X)} {z : X} {δ : ℝ}
    (h : dist p (ContinuousMap.const _ z) ≤ δ) (s : Icc (0 : ℝ) 1) : dist (p s) z ≤ δ :=
  (ContinuousMap.dist_apply_le_dist (g := ContinuousMap.const _ z) s).trans h

/-- **A single breaking is near the configuration.**  The coordinates `π` are, deep in the end,
the slices of the end reflected by `φ` and moved by `c` up to a small error, and at bounded times
avoid the vertex. -/
theorem eventually_isNearVertex {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U : C(Metric.closedBall (0 : ℂ) 1, X)}
    {π : Icc (0 : ℝ) 1 → ℝ → Metric.closedBall (0 : ℂ) 1}
    {η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ s t, T ≤ t →
      dist (η (s, t)).1 (φ s) ≤ ε ∧ |(η (s, t)).2 - (t + c)| ≤ ε)
    (hπ : ∀ s t, T₀ ≤ t → π s t = endPoint r σ (η (s, t)))
    (havoid : ∀ T, ∃ W ∈ 𝓝 (endVertex r σ hσ), ∀ s t, t ≤ T → π s t ∉ W)
    (hoff : ConvergesOff f (fun _ => U) {endVertex r σ hσ}) {a : ℝ} {τ : ℕ → ℝ}
    {w : ℝ → C(Icc (0 : ℝ) 1, X)} (hwc : Continuous w) {p : X}
    (h : IsSingleBreak (fun n => endSlice r σ (f n)) (fun _ => a) τ w
      (ContinuousMap.const _ (U (endVertex r σ hσ))) (ContinuousMap.const _ p))
    (c' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearVertex (fun s t => U (π s t)) (fun s t => w (t + c') (φ s)) ε
      fun s t => f n (π s t) := by
  set z := U (endVertex r σ hσ) with hz
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨L₀, hgap⟩ := h.gap (ε / 4) hδ
  obtain ⟨L₁, htail⟩ := h.tail (ε / 4) hδ
  obtain ⟨L₂, hbot⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h.atBot (ε / 4) hδ)
  obtain ⟨L₃, htop⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h.atTop (ε / 4) hδ)
  obtain ⟨TU, hTU⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ U) (ε / 4) hδ)
  set L := |L₀| + |L₁| + |L₂| + |L₃| + 2 with hLdef
  have hL : 0 < L ∧ L₀ ≤ L ∧ L₁ ≤ L ∧ 1 - L ≤ L₂ ∧ L₃ ≤ L - 1 := by
    have := le_abs_self L₀
    have := le_abs_self L₁
    have := neg_abs_le L₂
    have := le_abs_self L₃
    have := abs_nonneg L₀
    have := abs_nonneg L₁
    have := abs_nonneg L₂
    have := abs_nonneg L₃
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hL0, hL₀, hL₁, hL₂, hL₃⟩ := hL
  have hwe : Continuous fun q : ℝ × Icc (0 : ℝ) 1 => w q.1 q.2 :=
    continuous_eval.comp ((hwc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨ρ, hρ, hwu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(L + 1)) (b := L + 1)).prod (isCompact_univ (X := Icc (0 : ℝ) 1))
      |>.uniformContinuousOn_of_continuous hwe.continuousOn) (ε / 4) hδ
  obtain ⟨T₂, hT₂⟩ := hη (ρ / 2) (half_pos hρ)
  obtain ⟨T₃, hT₃⟩ := hη 1 one_pos
  set T₁ := max (max T₀ T₃) (max (a + L₀ - c + 1) (TU - c + 1)) with hT₁
  have hT₀ : T₀ ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₃' : T₃ ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hTa : a + L₀ - c + 1 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hTU' : TU - c + 1 ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨W, hW, hWπ⟩ := havoid T₁
  have hτ : Tendsto τ atTop atTop :=
    (tendsto_atTop_add_const_right _ a h.times).congr fun n => sub_add_cancel _ _
  filter_upwards [hgap, htail, hoff W (by rwa [nhdsSet_singleton]) (ε / 4) hδ,
    h.translates L (ε / 4) hδ,
    hτ.eventually_gt_atTop (max (max (ε⁻¹ + c - c') (2 * T₁ + c - c'))
      (max (2 * (L + 1) + c + c') (T₂ + L + 1 + c)))]
    with n hg ht hf hw hn
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ : ε⁻¹ + c - c' < τ n ∧ 2 * T₁ + c - c' < τ n ∧
      2 * (L + 1) + c + c' < τ n ∧ T₂ + L + 1 + c < τ n :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hn,
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hn,
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn⟩
  refine ⟨τ n - c + c', ε / 2, half_lt_self hε, by linarith, fun s t => ?_⟩
  simp only [GLUB.splice, sub_zero, zero_add]
  by_cases hlow : t ≤ T₁
  · rw [if_pos (by linarith)]
    exact (hf _ (hWπ s t hlow)).trans (by linarith)
  push Not at hlow
  obtain ⟨h1, h2⟩ := hT₃ s t (hT₃'.trans hlow.le)
  rw [hπ s t (hT₀.trans hlow.le)]
  have h2' := abs_le.1 h2
  set s' := (η (s, t)).1
  set t' := (η (s, t)).2
  change dist (endSlice r σ (f n) t' s') _ ≤ ε / 2
  have hwt : ∀ u, t - (τ n - c + c') + c' = u → w (t - (τ n - c + c') + c') = w u :=
    fun u hu => by rw [hu]
  rcases le_or_gt t' (τ n - L) with hA | hA
  · have hfz := dist_apply_le_of_dist_le (hg t' (by linarith) (by linarith)) s'
    refine (dist_triangle_right _ _ z).trans
      ((add_le_add hfz (?_ : _ ≤ ε / 4)).trans (by linarith))
    split_ifs
    · exact dist_apply_le_of_dist_le (p := endSlice r σ U t') (hTU t' (by linarith)).le s'
    · rw [hwt (t + c - τ n) (by ring)]
      exact dist_apply_le_of_dist_le (hbot _ (by linarith)).le _
  rw [if_neg (by linarith), hwt (t + c - τ n) (by ring)]
  rcases le_or_gt t' (τ n + L) with hB | hB
  · have hmem : t' - τ n ∈ Icc (-L) L := ⟨by linarith, by linarith⟩
    have h3 := hw (t' - τ n) hmem
    rw [add_sub_cancel] at h3
    refine (dist_triangle _ (w (t' - τ n) s') _).trans
      ((add_le_add ((ContinuousMap.dist_apply_le_dist s').trans h3) ?_).trans
        (by linarith : ε / 4 + ε / 4 ≤ ε / 2))
    obtain ⟨e1, e2⟩ := hT₂ s t (by linarith)
    refine (hwu (t' - τ n, s') ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ (t + c - τ n, φ s)
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ (lt_of_le_of_lt ?_ (half_lt_self hρ))).le
    rw [Prod.dist_eq]
    refine max_le ?_ e1
    rw [Real.dist_eq]
    rw [show t' - τ n - (t + c - τ n) = t' - (t + c) by ring]
    exact e2
  · exact (dist_triangle_right _ _ p).trans
      ((add_le_add (dist_apply_le_of_dist_le (ht t' (by linarith)) s')
        (dist_apply_le_of_dist_le (htop _ (by linarith)).le (φ s))).trans (by linarith))

variable {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U : C(Metric.closedBall (0 : ℂ) 1, X)}
  {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} {p : X}

/-- **Breaking once at `i`**: the configuration is the limit followed by a line of the chain. -/
theorem BreaksOnceAt.exists_isNearVertex_top (hL : ∀ w, Line w → Continuous w)
    (h : BreaksOnceAt 1 (σ := 1) (Or.inl rfl) Line f U a (ContinuousMap.const _ p)) :
    ∃ w, Line w ∧ (∃ t, w t ≠ ContinuousMap.const _ (U (vertexPoint 0))) ∧
      ∀ c : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (vertexReading 0 s t))
        (fun s t => w (t + c) s) ε fun s t => f n (vertexReading 0 s t) := by
  have hv : endVertex 1 1 (Or.inl rfl) = vertexPoint 0 :=
    Subtype.ext (by simp [endVertex, vertexPoint])
  obtain ⟨hoff, τ, w, hw, hne, hb⟩ := h
  refine ⟨w, hw, by rwa [← hv], fun c ε hε => ?_⟩
  exact eventually_isNearVertex (Or.inl rfl) (η := id) (φ := id) (c := 0) (T₀ := 0)
    (fun ε hε => ⟨0, fun s t _ => by simp [hε.le]⟩) (fun s t _ => vertexReading_zero s t)
    (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 0 T) hoff (hL w hw) hb c hε

/-- **Breaking once at `-1`**: the configuration is the limit followed by a reflected line. -/
theorem BreaksOnceAt.exists_isNearVertex_side (hL : ∀ w, Line w → Continuous w)
    (h : BreaksOnceAt circleNegI (σ := -1) (Or.inr rfl) Line f U a (ContinuousMap.const _ p)) :
    ∃ w, Line w ∧ (∃ t, w t ≠ ContinuousMap.const _ (U (vertexPoint 1))) ∧
      ∀ c : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (vertexReading 1 s t))
        (fun s t => w (t + c) (unitInterval.symm s)) ε fun s t => f n (vertexReading 1 s t) := by
  have hv : endVertex circleNegI (-1) (Or.inr rfl) = vertexPoint 1 :=
    Subtype.ext (by simp [endVertex, vertexPoint, circleNegI])
  obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_side
  obtain ⟨hoff, τ, w, hw, hne, hb⟩ := h
  refine ⟨w, hw, by rwa [← hv], fun c ε hε => ?_⟩
  exact eventually_isNearVertex (Or.inr rfl) hη hπ
    (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 1 T) hoff (hL w hw) hb c hε

/-- **Breaking once at `-i`**: the configuration is the limit followed by a reflected line. -/
theorem BreaksOnceAt.exists_isNearVertex_bottom (hL : ∀ w, Line w → Continuous w)
    (h : BreaksOnceAt 1 (σ := -1) (Or.inr rfl) Line f U a (ContinuousMap.const _ p)) :
    ∃ w, Line w ∧ (∃ t, w t ≠ ContinuousMap.const _ (U (vertexPoint 2))) ∧
      ∀ c : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (vertexReading 2 s t))
        (fun s t => w (t + c) (unitInterval.symm s)) ε fun s t => f n (vertexReading 2 s t) := by
  have hv : endVertex 1 (-1) (Or.inr rfl) = vertexPoint 2 :=
    Subtype.ext (by simp [endVertex, vertexPoint])
  obtain ⟨η, T₀, hη, hπ⟩ := exists_vertexCoordinate_bottom
  obtain ⟨hoff, τ, w, hw, hne, hb⟩ := h
  refine ⟨w, hw, by rwa [← hv], fun c ε hε => ?_⟩
  exact eventually_isNearVertex (Or.inr rfl) hη hπ
    (fun T => by rw [hv]; exact exists_nhds_vertexReading_notMem 2 T) hoff (hL w hw) hb c hε

end FloerAnalysis
