/-
Labels of the free boundary at a stage in the gluing of two surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Stages

/-!
# Free labels of a gluing stage

When a special point is forgotten, the labels on its two sides agree, and the point itself gets
their common value.  So the labels stay locally constant away from the special points.

## Main results

* `stageLabel`: the labels of `S` and `T`, with the common value of the two sides where they agree.
* `eventually_stageLabel`: it is locally constant where the two sides agree.
* `before_stageLabel`, `after_stageLabel`: it has the old labels on the two sides of every point.
-/

open Filter Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

/-- The points just after a point of the circle tend to it. -/
theorem tendsto_mul_exp (ζ : Circle) :
    Tendsto (fun t => ζ * Circle.exp t) (𝓝[>] 0) (𝓝[≠] ζ) := by
  have hc : Continuous fun t => ζ * Circle.exp t := continuous_const.mul Circle.exp.continuous
  refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 0 ζ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with t ht h
  exact exp_ne_one ht (mul_eq_left.1 h)

/-- The points just before a point of the circle tend to it. -/
theorem tendsto_mul_exp_neg (ζ : Circle) :
    Tendsto (fun t => ζ * Circle.exp (-t)) (𝓝[>] 0) (𝓝[≠] ζ) := by
  have hc : Continuous fun t => ζ * Circle.exp (-t) :=
    continuous_const.mul (Circle.exp.continuous.comp continuous_neg)
  refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 0 ζ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with t ht h
  exact exp_ne_one ht (by rw [← inv_inv (Circle.exp t), ← Circle.exp_neg, mul_eq_left.1 h, inv_one])

/-- A label with one value on both sides of a point has it at all other points near it. -/
theorem eventually_of_sides {L : Type*} {F : Circle → L} {ζ : Circle} {l : L} (hb : Before F ζ l)
    (ha : After F ζ l) : ∀ᶠ η in 𝓝[≠] ζ, F η = l := by
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F (ζ * Circle.exp t) = l := by
    rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
    refine ⟨?_, ha⟩
    have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
    filter_upwards [hn.eventually hb] with t ht
    rwa [neg_neg] at ht
  have h2 : 𝓝 ζ = map (fun t => ζ * Circle.exp t) (𝓝 0) := by
    rw [← map_mul_left_nhds_one ζ, ← Circle.exp_zero, ← isLocalHomeomorph_circleExp.map_nhds_eq 0,
      map_map]
    rfl
  rw [eventually_nhdsWithin_iff, h2, eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with t ht h
  refine ht ?_
  rintro rfl
  exact h (by simp)

/-- The labels along a circle that is not closed are locally constant off a few points. -/
theorem eventually_circleLabel {i : Fin S.holes ⊕ Fin T.holes} (hi : ∀ c, i ≠ .inr (T.closedOut c))
    (ζ : Circle) :
    ∀ᶠ η in 𝓝[≠] ζ, ∀ᶠ η' in 𝓝 η, circleLabel S T i η' = circleLabel S T i η := by
  rcases i with i | i
  · refine eventually_label S (i := i) ?_ ζ
    rintro ⟨c, -⟩
    exact (Fin.cast T.numClosed_in_eq_zero c).elim0
  · refine eventually_label T (i := i) ?_ ζ
    rintro ⟨c, rfl⟩
    exact hi c rfl

/-- At a point that is not special the labels are locally constant. -/
theorem eventually_circleLabel_of_notMem {p : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (hp : ∀ c, p.1 ≠ .inr (T.closedOut c)) (h : p ∉ (nodal S T).special p.1) :
    ∀ᶠ η in 𝓝 p.2, circleLabel S T p.1 η = circleLabel S T p.1 p.2 := by
  obtain ⟨i | i, ζ⟩ := p
  · refine S.label_locallyConstant i ζ (fun ⟨c, _⟩ => (Fin.cast T.numClosed_in_eq_zero c).elim0)
      fun hs => h ((mem_special_nodal_inl i (i, ζ)).2 ⟨rfl, hs⟩)
  · refine T.label_locallyConstant i ζ ?_
      fun hs => h ((mem_special_nodal_inr i (i, ζ)).2 ⟨rfl, hs⟩)
    rintro ⟨c, rfl⟩
    exact hp c rfl

variable (S T) in
open Classical in
/-- The labels of `S` and `T` along a boundary circle, with the common value of the two sides at a
special point where they agree. -/
def stageLabel (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) : Λ :=
  if h : (i, ζ) ∈ (nodal S T).special i ∧
      ∃ l, Before (circleLabel S T i) ζ l ∧ After (circleLabel S T i) ζ l then h.2.choose
  else circleLabel S T i ζ

/-- The label is the old one except at special points. -/
theorem stageLabel_of_notMem {p : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (h : p ∉ (nodal S T).special p.1) : stageLabel S T p.1 p.2 = circleLabel S T p.1 p.2 :=
  dif_neg fun h' => h h'.1

/-- The value at a point where the two sides agree. -/
theorem stageLabel_of_sides {i : Fin S.holes ⊕ Fin T.holes} (hi : ∀ c, i ≠ .inr (T.closedOut c))
    {ζ : Circle} {l : Λ} (hb : Before (circleLabel S T i) ζ l)
    (ha : After (circleLabel S T i) ζ l) : stageLabel S T i ζ = l := by
  by_cases h : (i, ζ) ∈ (nodal S T).special i
  · have h' : (i, ζ) ∈ (nodal S T).special i ∧
        ∃ l, Before (circleLabel S T i) ζ l ∧ After (circleLabel S T i) ζ l := ⟨h, l, hb, ha⟩
    rw [stageLabel, dif_pos h']
    exact h'.2.choose_spec.1.unique hb
  · exact (stageLabel_of_notMem (p := (i, ζ)) h).trans
      ((before_and_after (eventually_circleLabel_of_notMem (p := (i, ζ)) hi h)).1.unique hb)

/-- Near every point of a circle that is not closed the label is the old one, except perhaps at the
point. -/
theorem eventually_stageLabel_eq {i : Fin S.holes ⊕ Fin T.holes}
    (hi : ∀ c, i ≠ .inr (T.closedOut c)) (ζ : Circle) :
    ∀ᶠ η in 𝓝[≠] ζ, stageLabel S T i η = circleLabel S T i η :=
  (eventually_circleLabel hi ζ).mono fun _ hη => stageLabel_of_sides hi (before_and_after hη).1
    (before_and_after hη).2

/-- **The label is locally constant where the two sides agree.** -/
theorem eventually_stageLabel {i : Fin S.holes ⊕ Fin T.holes}
    (hi : ∀ c, i ≠ .inr (T.closedOut c)) {ζ : Circle} {l : Λ}
    (hb : Before (circleLabel S T i) ζ l) (ha : After (circleLabel S T i) ζ l) :
    ∀ᶠ η in 𝓝 ζ, stageLabel S T i η = stageLabel S T i ζ := by
  rw [stageLabel_of_sides hi hb ha]
  have h := (eventually_stageLabel_eq hi ζ).and (eventually_of_sides hb ha)
  filter_upwards [eventually_nhdsWithin_iff.1 h] with η hη
  by_cases hne : η = ζ
  · rw [hne, stageLabel_of_sides hi hb ha]
  · exact (hη hne).1.trans (hη hne).2

/-- The label just before a point. -/
theorem before_stageLabel {i : Fin S.holes ⊕ Fin T.holes} (hi : ∀ c, i ≠ .inr (T.closedOut c))
    {ζ : Circle} {l : Λ} (h : Before (circleLabel S T i) ζ l) : Before (stageLabel S T i) ζ l := by
  filter_upwards [h, (tendsto_mul_exp_neg ζ).eventually
    (eventually_stageLabel_eq hi ζ)] with t h1 h2
  exact h2.trans h1

/-- The label just after a point. -/
theorem after_stageLabel {i : Fin S.holes ⊕ Fin T.holes} (hi : ∀ c, i ≠ .inr (T.closedOut c))
    {ζ : Circle} {l : Λ} (h : After (circleLabel S T i) ζ l) : After (stageLabel S T i) ζ l := by
  filter_upwards [h, (tendsto_mul_exp ζ).eventually (eventually_stageLabel_eq hi ζ)] with t h1 h2
  exact h2.trans h1

end ComplementaryLemmas.GluingStage
