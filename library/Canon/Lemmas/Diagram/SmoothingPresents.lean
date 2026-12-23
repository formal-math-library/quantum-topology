/-
The oriented smoothing of a crossing of a marked plane diagram presents the smoothed code.
-/
import Canon.Lemmas.Diagram.SmoothingRun
import Canon.Lemmas.Diagram.SmoothingLoops
import Canon.Lemmas.Diagram.SmoothingFrameSelf
import Canon.Lemmas.Diagram.SmoothingFrameMerge
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Diagram.Skein

/-!
# The oriented smoothing of a crossing of a plane diagram

Let an oriented code `(P, o)` be read off a plane diagram `D`, and let `c` be a crossing of `P`.
Smoothing the corresponding crossing of `D` along the orientation gives a plane diagram off which
the code `P.resolve c (P.orientedState o c)` is read, with every orientation induced by `o`.

## Main results

* `Diagram.PlaneDiagram.SmoothingFrame.IsAt.isMarking_resolve`: the marking of the smoothed code
  on the smoothed diagram of a frame.
* `Diagram.PD.IsMarking.exists_presents_resolve`: the smoothed code is the code of a plane
  diagram.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

namespace SmoothingFrame

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {Q : Type} {F : D.SmoothingFrame Q} {c : P.Crossing}

/-- A plane diagram has a smoothing frame at every crossing marked by a crossing of a code. -/
theorem exists_isAt (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ∃ (Q : Type) (_ : Fintype Q) (F : D.SmoothingFrame Q), F.IsAt comp par c := by
  have hp := h.apply_eq c
  have hne := h.not_sameParam c
  by_cases hij : comp (c, 0) = comp (c, 1)
  · rw [← hij] at hp hne
    obtain ⟨F, h1, h2, -⟩ := D.exists_smoothingFrame_self hp hne one_pos
    refine ⟨Bool, inferInstance, F, h1.symm, ?_⟩
    rw [← hij]
    exact h2.symm
  · obtain ⟨F, h1, h2, -⟩ := D.exists_smoothingFrame_merge hij hp one_pos
    refine ⟨Unit, inferInstance, F, ?_, ?_⟩
    · rw [h1]
      exact SameParam.refl _ _
    · rw [h2]
      exact SameParam.refl _ _

/-- A point of the new curves that has the parameter point `x` of `D` as its origin, if there is
one. -/
noncomputable def newPt (F : D.SmoothingFrame Q) (x : Fin k × ℝ) : F.Index × ℝ :=
  open Classical in
  if h : ∃ z : F.Index × ℝ, F.Org x z.1 z.2 then h.choose else (Sum.inr (F.comp false), 0)

/-- Outside the corners, `newPt` is a point with the given origin. -/
theorem org_newPt (F : D.SmoothingFrame Q) {x : Fin k × ℝ} (hx : F.OffZone x) :
    F.Org x (F.newPt x).1 (F.newPt x).2 := by
  obtain ⟨j, θ, hj⟩ := F.exists_org hx
  have h : ∃ z : F.Index × ℝ, F.Org x z.1 z.2 := ⟨(j, θ), hj⟩
  unfold newPt
  rw [dif_pos h]
  exact h.choose_spec

/-- The new curves do not pass through the smoothed crossing. -/
theorem newCurve_ne_cut (F : D.SmoothingFrame Q) (j : F.Index) (θ : ℝ) :
    F.newCurve j θ ≠ D (F.cut false).1 (F.cut false).2 := by
  rcases F.exists_org_or_corner j θ with ⟨x, hx⟩ | ⟨a, t, m, rfl, ht, rfl⟩
  · rw [hx.apply_eq]
    exact hx.apply_ne
  · rw [F.newCurve_corner a ht m]
    exact F.win_ne a ht _ _

/-- A point of a new curve is a crossing of the smoothed diagram exactly when it is a crossing
of `D`. -/
theorem newCurve_mem_crossings_iff (F : D.SmoothingFrame Q) {m : ℕ} (e : Fin m ≃ F.Index)
    (j : F.Index) (θ : ℝ) :
    F.newCurve j θ ∈ (F.diagram e).crossings ↔ F.newCurve j θ ∈ D.crossings := by
  rw [F.crossings_diagram e]
  exact ⟨fun hh => hh.1, fun hh => ⟨hh, F.newCurve_ne_cut j θ⟩⟩

/-- The determinant of positive multiples of two vectors has the sign of their determinant. -/
theorem planeDet_smul_pos_iff {u v : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : 0 < planeDet (a • u) (b • v) ↔ 0 < planeDet u v := by
  have e : planeDet (a • u) (b • v) = a * b * planeDet u v := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos_iff_of_pos_left (mul_pos ha hb)

/-- **The marking of the smoothed code.**  Let the oriented code `(P, o)` be placed on `D`, let
the frame `F` smooth the crossing of `D` marked by `c`, and let the orientation `o'` of the
smoothed code have the directions of `o` at all darts.  Then the smoothed code is placed on the
smoothed diagram: every dart sits at the new point whose origin is its old place. -/
theorem IsAt.isMarking_resolve [Finite Q] (hF : F.IsAt comp par c)
    (h : P.IsMarking o D comp par) {m : ℕ} (e : Fin m ≃ F.Index)
    (o' : (P.resolve c (P.orientedState o c)).Orientation)
    (ho' : ∀ x, o'.out x = o.out (P.resolveDart c (P.orientedState o c) x)) :
    (P.resolve c (P.orientedState o c)).IsMarking o' (F.diagram e)
      (fun x => e.symm (F.newPt (comp (P.resolveDart c (P.orientedState o c) x),
        par (P.resolveDart c (P.orientedState o c) x))).1)
      (fun x => (F.newPt (comp (P.resolveDart c (P.orientedState o c) x),
        par (P.resolveDart c (P.orientedState o c) x))).2) := by
  set rd : (P.resolve c (P.orientedState o c)).Dart → P.Dart :=
    P.resolveDart c (P.orientedState o c) with hrd
  set Z : (P.resolve c (P.orientedState o c)).Dart → F.Index × ℝ :=
    fun x => F.newPt (comp (rd x), par (rd x)) with hZdef
  have hZ : ∀ x, F.Org (comp (rd x), par (rd x)) (Z x).1 (Z x).2 := fun x =>
    F.org_newPt (hF.offZone h (P.resolveDart_fst_ne c _ x))
  have hval : ∀ x, F.diagram e (e.symm (Z x).1) (Z x).2 = D (comp (rd x)) (par (rd x)) := by
    intro x
    rw [F.diagram_apply, e.apply_symm_apply]
    exact (hZ x).apply_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the two darts of a strand
    intro x
    have e1 : rd ((P.resolve c (P.orientedState o c)).opp x) = P.opp (rd x) := rfl
    have e2 : Z ((P.resolve c (P.orientedState o c)).opp x) = Z x := by
      show F.newPt (comp (rd ((P.resolve c (P.orientedState o c)).opp x)),
        par (rd ((P.resolve c (P.orientedState o c)).opp x))) = F.newPt (comp (rd x), par (rd x))
      rw [e1, (h.1 (rd x)).1, (h.1 (rd x)).2]
    show e.symm (Z ((P.resolve c (P.orientedState o c)).opp x)).1 = e.symm (Z x).1 ∧
      (Z ((P.resolve c (P.orientedState o c)).opp x)).2 = (Z x).2
    rw [e2]
    exact ⟨rfl, rfl⟩
  · -- the two parameter points of a crossing
    intro c'
    refine ⟨?_, ?_⟩
    · show F.diagram e (e.symm (Z (c', 0)).1) (Z (c', 0)).2 =
        F.diagram e (e.symm (Z (c', 1)).1) (Z (c', 1)).2
      rw [hval, hval]
      exact h.apply_eq (PD.skip c c')
    · rintro ⟨h1, l, hl⟩
      have h2 : (Z (c', 0)).1 = (Z (c', 1)).1 := e.symm.injective h1
      have h3 := hZ (c', 1)
      rw [← h2] at h3
      exact h.not_sameParam (PD.skip c c')
        ((hZ (c', 0)).sameParam (h3.congr_right l (by linarith)))
  · -- the overcrossing strand
    intro c'
    have h3 := hZ (c', 1)
    have h4 : (F.diagram e).IsOver (e.symm (Z (c', 1)).1) (Z (c', 1)).2 ↔
        D.IsOver (comp (rd (c', 1))) (par (rd (c', 1))) :=
      F.isOver_diagram_iff e (by rw [e.apply_symm_apply]; exact h3)
    show P.oddOver (PD.skip c c') = true ↔ _
    rw [h.oddOver_iff]
    exact h4.symm
  · -- the counterclockwise order
    intro c'
    obtain ⟨a0, ha0, hd0⟩ := (hZ (c', 0)).exists_deriv_eq
    obtain ⟨a1, ha1, hd1⟩ := (hZ (c', 1)).exists_deriv_eq
    have hd : ∀ x, deriv (F.diagram e (e.symm (Z x).1)) (Z x).2 =
        deriv (F.newCurve (Z x).1) (Z x).2 := by
      intro x
      have : F.diagram e (e.symm (Z x).1) = F.newCurve (Z x).1 := by
        funext θ
        rw [F.diagram_apply, e.apply_symm_apply]
      rw [this]
    show o'.out (c', 0) = o'.out (c', 1) ↔
      0 < planeDet (deriv (F.diagram e (e.symm (Z (c', 0)).1)) (Z (c', 0)).2)
        (deriv (F.diagram e (e.symm (Z (c', 1)).1)) (Z (c', 1)).2)
    rw [hd, hd, hd0, hd1, planeDet_smul_pos_iff ha0 ha1, ho', ho']
    exact h.out_eq_iff (PD.skip c c')
  · -- the crossings
    have hb5 := h.bijOn
    have hfun : (fun c' : (P.resolve c (P.orientedState o c)).Crossing =>
        F.diagram e (e.symm (Z (c', 0)).1) (Z (c', 0)).2) =
        fun c' => D (comp (PD.skip c c', 0)) (par (PD.skip c c', 0)) :=
      funext fun c' => hval (c', 0)
    show Set.BijOn (fun c' : (P.resolve c (P.orientedState o c)).Crossing =>
      F.diagram e (e.symm (Z (c', 0)).1) (Z (c', 0)).2) Set.univ (F.diagram e).crossings
    rw [hfun, F.crossings_diagram e, hF.apply_cut false]
    refine ⟨?_, ?_, ?_⟩
    · intro c' _
      refine ⟨hb5.mapsTo (Set.mem_univ _), fun heq => ?_⟩
      exact PD.skip_ne c c' (hb5.injOn (Set.mem_univ _) (Set.mem_univ _) heq)
    · intro c₁ _ c₂ _ heq
      exact PD.skip_injective c (hb5.injOn (Set.mem_univ _) (Set.mem_univ _) heq)
    · rintro p ⟨hp, hne⟩
      obtain ⟨c₁, -, rfl⟩ := hb5.surjOn hp
      have hc₁ : c₁ ≠ c := by
        rintro rfl
        exact hne rfl
      exact ⟨PD.unskip c c₁ hc₁, Set.mem_univ _, by simp only [PD.skip_unskip]⟩
  · -- the next crossing
    intro x hx
    have ho : o.out (rd x) = true := by
      rw [← ho']
      exact hx
    obtain ⟨δ, hδ, horg, hfree⟩ := hF.exists_run h (P.resolveDart_fst_ne c _ x) ho (hZ x)
    have hrdE : rd ((P.resolve c (P.orientedState o c)).edge x) =
        P.resolveEdge c (P.orientedState o c) (rd x) := P.resolveDart_edge c _ x
    have h1 := hZ ((P.resolve c (P.orientedState o c)).edge x)
    rw [hrdE] at h1
    obtain ⟨h2, l, hl⟩ := h1.unique horg
    refine ⟨δ, hδ, ⟨congrArg e.symm h2, l, hl⟩, fun s hs => ?_⟩
    show F.diagram e (e.symm (Z x).1) ((Z x).2 + s) ∉ (F.diagram e).crossings
    rw [F.diagram_apply, e.apply_symm_apply, F.newCurve_mem_crossings_iff e]
    exact hfree s hs
  · -- the loops
    show P.loops + P.resolveLoops c (P.orientedState o c) = _
    rw [h.loops_eq, ← hF.natCard_free h]
    refine Nat.card_congr (e.symm.subtypeEquiv fun j => ?_)
    refine forall_congr' fun θ => ?_
    rw [F.diagram_apply, e.apply_symm_apply, F.newCurve_mem_crossings_iff e]

end SmoothingFrame

end PlaneDiagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **The oriented smoothing of a crossing of a plane diagram.**  Let the oriented code `(P, o)`
be read off the plane diagram `D`, and let `c` be a crossing of `P`.  Then the code in which `c`
is replaced by the smoothing that respects the orientation, with an orientation induced by `o`,
is read off a plane diagram with at least one component: the diagram `D` with the corresponding
crossing smoothed. -/
theorem IsMarking.exists_presents_resolve (h : P.IsMarking o D comp par) (c : P.Crossing)
    (o' : (P.resolve c (P.orientedState o c)).Orientation)
    (ho' : o.IsInduced c (P.orientedState o c) o') :
    ∃ (m : ℕ) (D' : PlaneDiagram (m + 1)),
      (P.resolve c (P.orientedState o c)).Presents o' D' := by
  classical
  obtain ⟨Q, hQ, F, hF⟩ := PlaneDiagram.SmoothingFrame.exists_isAt h c
  have : Nonempty F.Index := ⟨Sum.inr (F.comp false)⟩
  have hne : Fintype.card F.Index ≠ 0 := Fintype.card_ne_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  let e : Fin (m + 1) ≃ F.Index := (finCongr hm.symm).trans (Fintype.equivFin F.Index).symm
  exact ⟨m, F.diagram e, _, _, hF.isMarking_resolve h e o' ho'.1⟩

end PD

end Diagram
