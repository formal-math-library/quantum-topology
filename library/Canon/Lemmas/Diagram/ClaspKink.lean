/-
The clasp of a circle and a finger together with a separate circle, with or without a kink.
-/
import Canon.Lemmas.Diagram.ConsKnot
import Canon.Lemmas.Diagram.MarkedOverCount
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.WitnessMoves

/-!
# A clasp and a separate circle

The marked diagram `Diagram.MarkedDiagram.claspKink a` has three components in the plane: the
finger and the round circle of the clasp `Diagram.Witness.bigonDiagram true true false`, which
cross twice, each passing over the other once, and the round circle moved up by `10`, with a
kink at the top if `a` is true, which meets neither.  The two diagrams differ by a first move
on the third component.  In both, the first component passes over the second at exactly one
vertex, and the third component passes over no other and under no other.

## Main statements

* `Diagram.MarkedDiagram.addsKink_claspKink`: the kink is added on the third component.
* `Diagram.MarkedDiagram.claspKink_two_ne`: the third component meets no other.
* `Diagram.MarkedDiagram.overPoints_claspKink_zero_one`,
  `Diagram.MarkedDiagram.overPoints_claspKink_eq_empty`: the vertices at which a component
  passes over another.
-/

namespace Diagram

open scoped Manifold ContDiff

namespace Witness

/-- The vector by which the separate circle is moved. -/
noncomputable def claspShift : EuclideanSpace ℝ (Fin 2) := !₂[0, 10]

/-- The separate circle, with or without its kink, does not meet the clasp. -/
theorem kinkDiagram_add_ne_bigonDiagram (a : Bool) (i : Fin 2) (s t : ℝ) :
    kinkDiagram a false false false 0 s + claspShift ≠ bigonDiagram true true false i t := by
  intro h
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have hs := Real.neg_one_le_sin s
  have ht := Real.sin_le_one t
  fin_cases i
  · simp [kinkDiagram_apply, bigonDiagram_zero_apply, claspShift] at h1
    linarith
  · simp [kinkDiagram_apply, bigonDiagram_one_apply, claspShift] at h1
    linarith

/-- The plane diagram with three components formed by the round circle moved up by `10`, with
a kink at the top if `a` is true, and the two curves of the clasp: the separate circle has the
number `0`, the round circle of the clasp the number `1` and the finger the number `2`. -/
noncomputable def claspKinkPlane (a : Bool) : PlaneDiagram 3 :=
  (kinkDiagram a false false false).consKnot claspShift (bigonDiagram true true false)
    (kinkDiagram_add_ne_bigonDiagram a)

/-- No point of the clasp lies in the disc of the kink of the separate circle. -/
theorem bigonDiagram_notMem_closedBall (i : Fin 2) (t : ℝ) :
    bigonDiagram true true false i t ∉ Metric.closedBall (kinkCentre + claspShift) (197 / 100) := by
  intro h
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  have h1 := PiLp.norm_apply_le (bigonDiagram true true false i t - (kinkCentre + claspShift)) 1
  have ht := Real.sin_le_one t
  have h2 : (bigonDiagram true true false i t - (kinkCentre + claspShift)) 1 =
      Real.sin t - 10 := by
    fin_cases i
    · simp [bigonDiagram_zero_apply, kinkCentre, claspShift]
    · simp [bigonDiagram_one_apply, kinkCentre, claspShift]
  rw [h2, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h1
  linarith

/-- The separate circle gets its kink by a first move of plane diagrams, inside the round disc
with centre `(99 / 100, 10)` and radius `197 / 100`. -/
theorem addsKink_claspKinkPlane :
    PlaneDiagram.AddsKink (claspKinkPlane false) (claspKinkPlane true)
      (kinkCentre + claspShift) (197 / 100) 0 (-kinkArc) kinkArc (Real.pi / 6)
      (5 * Real.pi / 6) := by
  obtain ⟨hout, ⟨hc0, ho0⟩, hc1, ho1⟩ := kinkDiagram_changed true false false false
  have hcl : ∀ x : EuclideanSpace ℝ (Fin 2),
      x + claspShift ∈ Metric.closedBall (kinkCentre + claspShift) (197 / 100) ↔
        x ∈ Metric.closedBall kinkCentre (197 / 100) := fun x => by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_add_right]
  have hop : ∀ x : EuclideanSpace ℝ (Fin 2),
      x + claspShift ∈ Metric.ball (kinkCentre + claspShift) (197 / 100) ↔
        x ∈ Metric.ball kinkCentre (197 / 100) := fun x => by
    rw [Metric.mem_ball, Metric.mem_ball, dist_add_right]
  have hsucc : ∀ (a : Bool) (i : Fin 2) (u : ℝ),
      claspKinkPlane a i.succ u = bigonDiagram true true false i u := fun a i u => by
    unfold claspKinkPlane
    rw [PlaneDiagram.consKnot_succ]
  have hzero : ∀ (a : Bool) (u : ℝ),
      claspKinkPlane a 0 u = kinkDiagram a false false false 0 u + claspShift := fun _ _ => rfl
  have hmeets : ∀ a : Bool,
      (∀ (j : Fin 1) (u : ℝ),
        kinkDiagram a false false false j u ∈ Metric.closedBall kinkCentre (197 / 100) ↔
          j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc) →
      (∀ (j : Fin 1) (u : ℝ),
        kinkDiagram a false false false j u ∈ Metric.ball kinkCentre (197 / 100) ↔
          j = 0 ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc) →
      (claspKinkPlane a).MeetsDisc (kinkCentre + claspShift) (197 / 100)
        (PlaneDiagram.OnArc 0 (-kinkArc) kinkArc) (PlaneDiagram.InArc 0 (-kinkArc) kinkArc) := by
    intro a hc ho
    constructor
    · refine Fin.cases (fun u => ?_) fun i u => ?_
      · rw [hzero, hcl, hc 0 u]
        exact ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
      · rw [hsucc]
        exact ⟨fun h => absurd h (bigonDiagram_notMem_closedBall i u),
          fun h => absurd h.1 (Fin.succ_ne_zero i)⟩
    · refine Fin.cases (fun u => ?_) fun i u => ?_
      · rw [hzero, hop, ho 0 u]
        exact ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨rfl, h.2⟩⟩
      · rw [hsucc]
        exact ⟨fun h => absurd (Metric.ball_subset_closedBall h)
          (bigonDiagram_notMem_closedBall i u), fun h => absurd h.1 (Fin.succ_ne_zero i)⟩
  have hself : ∀ a : Bool, (claspKinkPlane a).arcSelfMeet 0 (-kinkArc) kinkArc =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-kinkArc) kinkArc ∧ p.2 ∈ Set.Icc (-kinkArc) kinkArc ∧
        p.1 < p.2 ∧ kinkDiagram a false false false 0 p.1 =
          kinkDiagram a false false false 0 p.2} := by
    intro a
    ext p
    simp only [PlaneDiagram.arcSelfMeet, Set.mem_ofPred_eq, hzero, add_left_inj]
  refine ⟨⟨?_, hmeets false hc0 ho0, hmeets true hc1 ho1⟩, ?_, ?_⟩
  · refine Fin.cases (fun u hu => ?_) fun i u _ => ?_
    · obtain ⟨h1, h2⟩ := hout 0 u fun h => hu ⟨rfl, h.2⟩
      exact ⟨by rw [hzero, hzero, h1], h2⟩
    · refine ⟨by rw [hsucc, hsucc], ?_⟩
      unfold claspKinkPlane
      rw [PlaneDiagram.consKnot_isOver_succ, PlaneDiagram.consKnot_isOver_succ]
  · rw [hself]
    exact kinkDiagram_doublePoints_false_false false false
  · rw [hself]
    exact kinkDiagram_doublePoints_true_false false false

end Witness

namespace MarkedDiagram

open Witness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {m n : ℕ}

/-- A kink added to a marked diagram is a kink added to the diagram with its components
renumbered, on the component with the corresponding number. -/
theorem AddsKink.reindex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i a b s t) (σ : Fin m ≃ Fin n) :
    (D.reindex σ).AddsKink (D'.reindex σ) e (σ.symm i) a b s t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hon : ∀ j u, PlaneDiagram.OnArc i a b (σ j) u ↔ PlaneDiagram.OnArc (σ.symm i) a b j u :=
    fun j u => ⟨fun hj => ⟨by rw [← hj.1, σ.symm_apply_apply], hj.2⟩,
      fun hj => ⟨by rw [hj.1, σ.apply_symm_apply], hj.2⟩⟩
  have hself : ∀ X : MarkedDiagram J F n,
      (X.reindex σ).arcSelfMeet (σ.symm i) a b = X.arcSelfMeet i a b := by
    intro X
    show {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 ≠ p.2 ∧
      X (σ (σ.symm i)) p.1 = X (σ (σ.symm i)) p.2} = _
    rw [σ.apply_symm_apply]
    rfl
  refine ⟨h1, fun j u hu => h2 (σ j) u fun hj =>
      hu ⟨by rw [← hj.1, σ.symm_apply_apply], hj.2⟩,
    fun j u => (h3 (σ j) u).trans (hon j u), fun j u => (h4 (σ j) u).trans (hon j u), ?_, ?_⟩
  · rw [hself, h5]
  · rw [hself, h6]

/-- The clasp of the finger and the round circle together with the round circle moved up by
`10`, which has a kink at the top if `a` is true, as a marked diagram with three components in
the plane: the finger has the number `0`, the round circle of the clasp the number `1` and the
separate circle the number `2`. -/
noncomputable def claspKink (a : Bool) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3 :=
  (ofPlane (claspKinkPlane a)).reindex (Equiv.swap 0 2)

/-- The finger of the clasp. -/
theorem claspKink_zero_apply (a : Bool) (t : ℝ) :
    claspKink a 0 t = bigonDiagram true true false 1 t := by
  show claspKinkPlane a (Equiv.swap (0 : Fin 3) 2 0) t = _
  rw [Equiv.swap_apply_left]
  show claspKinkPlane a (1 : Fin 2).succ t = _
  unfold claspKinkPlane
  rw [PlaneDiagram.consKnot_succ]

/-- The round circle of the clasp. -/
theorem claspKink_one_apply (a : Bool) (t : ℝ) :
    claspKink a 1 t = !₂[Real.cos t, Real.sin t] := by
  show claspKinkPlane a (Equiv.swap (0 : Fin 3) 2 1) t = _
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  show claspKinkPlane a (0 : Fin 2).succ t = _
  unfold claspKinkPlane
  rw [PlaneDiagram.consKnot_succ]
  rfl

/-- The separate circle, with or without its kink. -/
theorem claspKink_two_apply (a : Bool) (t : ℝ) :
    claspKink a 2 t = kinkDiagram a false false false 0 t + claspShift := by
  show claspKinkPlane a (Equiv.swap (0 : Fin 3) 2 2) t = _
  rw [Equiv.swap_apply_right]
  rfl

/-- The separate circle gets its kink by a first move on the third component, inside the round
disc with centre `(99 / 100, 10)` and radius `197 / 100`. -/
theorem addsKink_claspKink :
    (claspKink false).AddsKink (claspKink true)
      (discChart (kinkCentre + claspShift) (197 / 100) (by norm_num)) 2 (-kinkArc) kinkArc
      (Real.pi / 6) (5 * Real.pi / 6) := by
  have h := (addsKink_ofPlane addsKink_claspKinkPlane).reindex (Equiv.swap (0 : Fin 3) 2)
  rwa [Equiv.symm_swap, Equiv.swap_apply_left] at h

/-- In the clasp with a separate circle the finger passes over the round circle at exactly one
vertex, the upper crossing. -/
theorem overPoints_claspKink_zero_one (a : Bool) :
    (claspKink a).overPoints 0 1 = {bigonDiagram true true false 1 (2 * Real.pi / 3)} := by
  have hpi := Real.pi_pos
  have hU : (bigonDiagram true true false).IsOver 1 (2 * Real.pi / 3) :=
    (bigonDiagram_isOver_one_upper true false).2 rfl
  have hupper : bigonDiagram true true false 1 (2 * Real.pi / 3) =
      bigonDiagram true true false 0 (Real.pi / 3) :=
    ((bigonDiagram_zero_eq_one_iff_of_mem true true false
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  have h21 : ∀ s t : ℝ, ¬ SameParam (2 : Fin 3) 1 s t := fun s t hs' => absurd hs'.1 (by decide)
  have e2 : ∀ u, claspKinkPlane a 2 u = bigonDiagram true true false 1 u := fun u => by
    show claspKinkPlane a (1 : Fin 2).succ u = _
    unfold claspKinkPlane
    rw [PlaneDiagram.consKnot_succ]
  have e1 : ∀ u, claspKinkPlane a 1 u = bigonDiagram true true false 0 u := fun u => by
    show claspKinkPlane a (0 : Fin 2).succ u = _
    unfold claspKinkPlane
    rw [PlaneDiagram.consKnot_succ]
  have o2 : ∀ u, (claspKinkPlane a).IsOver 2 u ↔ (bigonDiagram true true false).IsOver 1 u :=
    fun u => by
      show (claspKinkPlane a).IsOver (1 : Fin 2).succ u ↔ _
      unfold claspKinkPlane
      rw [PlaneDiagram.consKnot_isOver_succ]
  have hre : (claspKink a).overPoints 0 1 = (ofPlane (claspKinkPlane a)).overPoints 2 1 := by
    unfold claspKink
    rw [overPoints_reindex, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  rw [hre]
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hst : claspKinkPlane a 2 s = claspKinkPlane a 1 t := hs.trans ht.symm
    have ho : (bigonDiagram true true false).IsOver 1 s :=
      (o2 s).1 ((planeDet_aheadSign_ofPlane_pos_iff hst (h21 s t)).1 hp)
    have hs' : claspKinkPlane a 2 s = x := hs
    rw [e2] at hs'
    exact hs'.symm.trans (clasp_apply_eq_of_isOver ho hU)
  · rintro rfl
    have hst : claspKinkPlane a 2 (2 * Real.pi / 3) = claspKinkPlane a 1 (Real.pi / 3) := by
      rw [e2, e1, hupper]
    exact ⟨2 * Real.pi / 3, Real.pi / 3, e2 _, (e1 _).trans hupper.symm,
      (planeDet_aheadSign_ofPlane_pos_iff hst (h21 _ _)).2 ((o2 _).2 hU)⟩

/-- In the clasp with a separate circle, the separate circle meets no other component. -/
theorem claspKink_two_ne (a : Bool) {k : Fin 3} (hk : k ≠ 2) (s t : ℝ) :
    claspKink a 2 s ≠ claspKink a k t := by
  intro hst
  rw [claspKink_two_apply] at hst
  have hk' : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hk
  rcases hk' with rfl | rfl
  · rw [claspKink_zero_apply] at hst
    exact kinkDiagram_add_ne_bigonDiagram a 1 s t hst
  · rw [claspKink_one_apply] at hst
    exact kinkDiagram_add_ne_bigonDiagram a 0 s t hst

/-- In the clasp with a separate circle, the separate circle passes over no other component
and under no other component. -/
theorem overPoints_claspKink_eq_empty (a : Bool) {i j : Fin 3} (hij : i ≠ j)
    (h2 : i = 2 ∨ j = 2) : (claspKink a).overPoints i j = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨s, t, hs, ht, -⟩
  rcases h2 with rfl | rfl
  · exact claspKink_two_ne a (fun h => hij h.symm) s t (hs.trans ht.symm)
  · exact claspKink_two_ne a hij t s (ht.trans hs.symm)

end MarkedDiagram

end Diagram
