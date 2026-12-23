/-
Tests for the Seifert smoothing of a plane diagram.
-/
import Canon.Diagram.SeifertSmoothing
import Canon.Diagram.SeifertCircles
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.KinkSmoothing
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneNested

/-!
# Tests for `Diagram.PlaneDiagram.IsSeifertSmoothing`

* A diagram without crossings is its own smoothing; the round circle is smoothed neither by
  itself run backwards, nor by the empty diagram, nor with a circle added.
* Each disc contains one crossing, a component entering it passes through that crossing, and every
  smoothed curve runs along the diagram somewhere.
* The figure-eight curve with its crossing is smoothed by two loops, as many as its code has
  Seifert circles; it is not its own smoothing, and two loops with a small circle between them are
  not one.
-/

noncomputable section

namespace Diagram

namespace SeifertSmoothingSanity

open scoped ContDiff

open Set PlaneDiagram KinkSmoothing

variable {k m : ℕ}

/-! ### Diagrams without crossings -/

/-- Example. A diagram without crossings is its own Seifert smoothing. -/
theorem isSeifertSmoothing_self {D : PlaneDiagram k} (h : D.crossings = ∅)
    (r : EuclideanSpace ℝ (Fin 2) → ℝ) : D.IsSeifertSmoothing r D := by
  refine ⟨h, ?_, ?_, ?_, ?_, fun i t _ => ⟨i, t, 1, one_pos, rfl, (one_smul ℝ _).symm⟩,
    fun j u _ => ⟨j, u, rfl⟩⟩ <;> simp [h, Set.Pairwise]

/-- Non-example. The round circle is not smoothed by the circle run backwards: the directions are
part of the notion. -/
theorem not_isSeifertSmoothing_reverse (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ Example.roundPlane.IsSeifertSmoothing r Example.roundPlane.reverse := by
  rintro ⟨-, -, -, -, -, h, -⟩
  obtain ⟨j, u, c, hc, h1, h2⟩ := h 0 0 (by simp [Example.roundPlane_crossings])
  have hd : deriv (Example.roundPlane.reverse 0) 0 = -deriv roundCurve 0 := by
    change deriv (fun t => roundCurve (flipParam true t)) 0 = _
    rw [deriv_comp_flipParam]
    simp [flipParam]
  have e1 : roundCurve u = roundCurve 0 := by
    have h3 : roundCurve u = roundCurve (-0) := h1
    rwa [neg_zero] at h3
  have h4 : deriv roundCurve u = c • deriv (Example.roundPlane.reverse 0) 0 := h2
  have hcs : Real.cos u = 1 := by
    have := congrFun (congrArg WithLp.ofLp e1) 0
    simpa [roundCurve] using this
  rw [hd, (hasDerivAt_roundCurve u).deriv, (hasDerivAt_roundCurve 0).deriv] at h4
  have := congrFun (congrArg WithLp.ofLp h4) 1
  simp [hcs] at this
  linarith

/-- Non-example. The round circle is not smoothed by the empty diagram. -/
theorem not_isSeifertSmoothing_empty (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : PlaneDiagram 0) :
    ¬ Example.roundPlane.IsSeifertSmoothing r S := by
  rintro ⟨-, -, -, -, -, -, h⟩
  obtain ⟨i, -, -⟩ := h 0 0 (by simp [Example.roundPlane_crossings])
  exact i.elim0

/-- Non-example. The round circle is not smoothed by itself with a concentric circle added. -/
theorem not_isSeifertSmoothing_extra (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ Example.roundPlane.IsSeifertSmoothing r Example.nestedPlane := by
  rintro ⟨-, -, -, -, -, h, -⟩
  obtain ⟨j, u, c, -, h1, -⟩ := h 1 0 (by simp [Example.roundPlane_crossings])
  have h2 : ‖roundCurve u‖ = ‖nestedCurve 1 0‖ := congrArg norm h1
  rw [norm_roundCurve, norm_nestedCurve] at h2
  norm_num at h2

/-- Non-example. A diagram with a crossing is never its own smoothing. -/
theorem not_isSeifertSmoothing_kink_self (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ Example.kinkPlane.IsSeifertSmoothing r Example.kinkPlane := by
  rintro ⟨h, -⟩
  rw [Example.kinkPlane_crossings] at h
  simp at h

/-! ### Consequences -/

/-- Property. The disc about a crossing contains no other crossing. -/
theorem crossings_inter_closedBall {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : PlaneDiagram m} (h : D.IsSeifertSmoothing r S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) : D.crossings ∩ Metric.closedBall p (r p) = {p} := by
  ext q
  constructor
  · rintro ⟨hq, hqp⟩
    by_contra hne
    exact Set.disjoint_left.1 (h.2.2.1 hq hp hne) (Metric.mem_closedBall_self (h.2.1 q hq).le) hqp
  · rintro rfl
    exact ⟨hp, Metric.mem_closedBall_self (h.2.1 q hp).le⟩

/-- Property. Both branches through a crossing are cut out by different arcs: a component of the
diagram that enters the disc about a crossing passes through that crossing, so the disc hides
neither a further component nor a whole curl. -/
theorem exists_eq_of_mem_ball {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : PlaneDiagram m} (h : D.IsSeifertSmoothing r S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) {l : Fin k} {u : ℝ} (hu : D l u ∈ Metric.ball p (r p)) :
    ∃ v, D l v = p := by
  obtain ⟨i, j, a, b, a', b', ⟨-, -, -, -, -, -, hball⟩, ⟨s, -, hs⟩, ⟨t, -, ht⟩⟩ :=
    h.2.2.2.1 p hp
  rcases (hball l u).1 hu with h1 | h1
  · exact ⟨s, h1.1 ▸ hs⟩
  · exact ⟨t, h1.1 ▸ ht⟩

theorem not_inArc_right (i : Fin k) {a b : ℝ} (hb : b < a + 2 * Real.pi) : ¬ InArc i a b i b := by
  rintro ⟨-, n, h1, h2⟩
  have hpi := Real.pi_pos
  have hn : (n : ℝ) < 0 := by
    by_contra hcon
    have := mul_nonneg (not_lt.1 hcon) (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    linarith
  have hn1 : (n : ℝ) ≤ -1 := by
    exact_mod_cast (show n ≤ -1 by have := (Int.cast_lt_zero (R := ℝ)).1 hn; omega)
  nlinarith

/-- Property. A curve of the smoothing has points outside each of the open discs. -/
theorem exists_not_mem_ball {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : PlaneDiagram m} (h : D.IsSeifertSmoothing r S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) (l : Fin m) : ∃ t, S l t ∉ Metric.ball p (r p) := by
  obtain ⟨i, j, a, b, a', b', ⟨hab, hb, hab', hb', hdis, -, hball⟩⟩ := h.2.2.2.2.1 p hp
  by_cases hli : l = i
  · subst hli
    refine ⟨b, fun hmem => ?_⟩
    rcases (hball l b).1 hmem with h1 | h1
    · exact not_inArc_right l hb h1
    · exact hdis l b ⟨rfl, 0, by simpa using hab.le⟩
        ⟨h1.1, h1.2.imp fun _ h2 => Set.Ioo_subset_Icc_self h2⟩
  · by_cases hlj : l = j
    · subst hlj
      refine ⟨b', fun hmem => ?_⟩
      rcases (hball l b').1 hmem with h1 | h1
      · exact hli h1.1
      · exact not_inArc_right l hb' h1
    · refine ⟨0, fun hmem => ?_⟩
      rcases (hball l 0).1 hmem with h1 | h1
      · exact hli h1.1
      · exact hlj h1.1

/-- Property. Every curve of the smoothing runs along the diagram somewhere: it does not lie in
the union of the open discs. -/
theorem exists_outside {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    {S : PlaneDiagram m} (h : D.IsSeifertSmoothing r S) (l : Fin m) :
    ∃ t, ∀ p ∈ D.crossings, S l t ∉ Metric.ball p (r p) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hp0⟩ := hcon 0
  obtain ⟨t, ht⟩ := exists_not_mem_ball h hp l
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ q ∈ D.crossings \ {p}, Metric.ball q (r q) with hU
  have hsub : range (S l) ⊆ Metric.ball p (r p) ∪ U := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨q, hq, hqu⟩ := hcon u
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hqu)
    · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ hqu)
  have hdisj : Metric.ball p (r p) ∩ U = ∅ := by
    rw [← Set.disjoint_iff_inter_eq_empty, hU, Set.disjoint_iUnion₂_right]
    exact fun q hq => (h.2.2.1 hp hq.1 (Ne.symm hq.2)).mono Metric.ball_subset_closedBall
      Metric.ball_subset_closedBall
  obtain ⟨x, -, hx⟩ := (isPreconnected_range (S.contDiff l).continuous) _ _ Metric.isOpen_ball
    (isOpen_biUnion fun q _ => Metric.isOpen_ball) hsub ⟨_, mem_range_self 0, hp0⟩
    ⟨_, mem_range_self t, (hsub (mem_range_self t)).resolve_left ht⟩
  rw [hdisj] at hx
  exact hx

/-! ### Two loops -/

/-- Example. With the disc of radius `√3 / 2` about its crossing, the figure-eight diagram is
smoothed by the two loops. -/
theorem isSeifertSmoothing_kinkPlane_twoLoops :
    Example.kinkPlane.IsSeifertSmoothing discRadius twoLoops := by
  have hpi := Real.pi_pos
  refine ⟨crossings_ofDisjoint .., fun _ _ => Real.sqrt_pos.2 (by norm_num), ?_, ?_, ?_,
    fun i u hu => ?_, fun j u hu => ?_⟩
  · rw [Example.kinkPlane_crossings]
    exact pairwise_singleton _ _
  · intro p hp
    rw [Example.kinkPlane_crossings, mem_singleton_iff] at hp
    subst hp
    exact ⟨0, 0, -(Real.pi / 4), Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4,
      ⟨by linarith, by linarith, by linarith, by linarith, kinkPlane_arcs_disjoint_meetsDisc.1,
        kinkPlane_arcs_disjoint_meetsDisc.2⟩,
      ⟨0, ⟨by linarith, by linarith⟩, (kinkCurve_eq_zero_iff 0).2 Real.sin_zero⟩,
      ⟨Real.pi, ⟨by linarith, by linarith⟩, (kinkCurve_eq_zero_iff _).2 Real.sin_pi⟩⟩
  · intro p hp
    rw [Example.kinkPlane_crossings, mem_singleton_iff] at hp
    subst hp
    exact ⟨0, 1, -(Real.pi / 2), Real.pi / 2, -(Real.pi / 2), Real.pi / 2,
      by linarith, by linarith, by linarith, by linarith,
      fun l u h h' => absurd (h.1.symm.trans h'.1) (by decide), twoLoops_meetsDisc⟩
  · obtain ⟨t, h1, h2⟩ :=
      exists_kinkCurve_eq_loopCurve i u (hu 0 (by simp [Example.kinkPlane_crossings]))
    exact ⟨0, t, 2, two_pos, h1, h2⟩
  · obtain ⟨i, hi⟩ :=
      exists_loopCurve_eq_kinkCurve u (hu 0 (by simp [Example.kinkPlane_crossings]))
    exact ⟨i, 2 * u, hi⟩

/-- Non-example. A disc that contains a whole component does not meet a diagram in two arcs: here
the disc about `(5 / 4, 0)` through the top of the larger of two concentric circles. -/
theorem not_meetsInTwoArcs_nestedPlane :
    ¬ ∃ i j a b a' b', Example.nestedPlane.MeetsInTwoArcs !₂[5 / 4, 0] (√(89 / 16))
      i j a b a' b' := by
  rintro ⟨i, j, a, b, a', b', hab0, hb, -, hb', hdis, -, hball⟩
  have hin : ∀ u, Example.nestedPlane 0 u ∈ Metric.ball !₂[(5 / 4 : ℝ), 0] (√(89 / 16)) := by
    intro u
    rw [Metric.mem_ball, dist_eq_norm, Real.lt_sqrt (norm_nonneg _), plane_norm_sq]
    show (nestedCurve 0 u - !₂[(5 / 4 : ℝ), 0]) 0 ^ 2 +
      (nestedCurve 0 u - !₂[(5 / 4 : ℝ), 0]) 1 ^ 2 < _
    simp [nestedCurve, roundCurve]
    nlinarith [Real.sin_sq_add_cos_sq u, Real.neg_one_le_cos u]
  have key : ∀ (i' j' : Fin 2) (c c' d c'' : ℝ), c' < c + 2 * Real.pi →
      (∀ l u, Example.nestedPlane l u ∈ Metric.ball !₂[(5 / 4 : ℝ), 0] (√(89 / 16)) →
        InArc i' c c' l u ∨ InArc j' d c'' l u) →
      0 = i' → InArc j' d c'' i' c' := by
    rintro i' j' c c' d c'' hc hb rfl
    exact (hb 0 c' (hin c')).resolve_left (not_inArc_right 0 hc)
  by_cases hi : (0 : Fin 2) = i
  · have h := key i j a b a' b' hb (fun l u => (hball l u).1) hi
    exact hdis i b ⟨rfl, 0, by simpa using hab0.le⟩
      ⟨h.1, h.2.imp fun _ hh => Ioo_subset_Icc_self hh⟩
  · rcases (hball 0 b').1 (hin b') with h1 | h1
    · exact hi h1.1
    · obtain rfl := h1.1
      exact not_inArc_right 0 hb' h1

/-- Value. The code of the figure-eight diagram has as many Seifert circles as the smoothing has
curves. -/
theorem numSeifertCircles_kinkPlane :
    (Example.kinkCode true).Presents (Example.kinkCodeOrientation true) Example.kinkPlane ∧
      (Example.kinkCode true).numSeifertCircles (Example.kinkCodeOrientation true) = 2 :=
  ⟨PD.PresentsSanity.presents_kinkCode_true, by decide⟩

/-! ### A small circle between the loops -/

/-- Non-example. Two loops with a small circle between them are not a smoothing of the
figure-eight diagram, although outside the disc they are the diagram. -/
theorem not_isSeifertSmoothing_loopsWithCircle (S : PlaneDiagram 3)
    (hS : ∀ i, S i = loopsWithCircle i) :
    ¬ Example.kinkPlane.IsSeifertSmoothing discRadius S := by
  intro h
  obtain ⟨t, ht⟩ := exists_not_mem_ball h
    (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ Example.kinkPlane.crossings by
      simp [Example.kinkPlane_crossings]) 2
  apply ht
  rw [(mem_closedBall_iff _ _ rfl).2, hS]
  show ‖(1 / 8 : ℝ) • roundCurve t‖ ^ 2 < 3 / 4
  rw [norm_smul, norm_roundCurve]
  norm_num

end SeifertSmoothingSanity

end Diagram

end
