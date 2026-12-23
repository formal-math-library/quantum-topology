/-
Vertices of marked diagrams under isotopies and moves.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedBridge
import Canon.Lemmas.Diagram.MarkedCyclic
import Canon.Lemmas.Diagram.MarkedWitness
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Knot.StandardCurves

/-!
# Vertices of marked diagrams under isotopies and moves

An isotopy of the surface matches the points of the circles of two marked diagrams, and with
them their vertices.  A second move creates two vertices at different points of the surface,
and the disc of a third move contains a vertex.  Two curls added to a plane diagram give the
data of two kinks added to its marked diagram.

## Main statements

* `Diagram.MarkedDiagram.IsotopicVia.exists_param`: the matching of the points of the circles.
* `Diagram.MarkedDiagram.IsotopicVia.vertex_iff`: isotopic diagrams have vertices together.
* `Diagram.MarkedDiagram.AddsBigon.vertices`, `Diagram.MarkedDiagram.IsTriangle.vertex`: the
  vertices of a second and of a third move.
* `Diagram.MarkedDiagram.twoCurls_ofPlane`: the arc of two curls, read in the marked diagram.
* `Diagram.MarkedDiagram.markedRound_sameParam`, `Diagram.MarkedDiagram.markedKink_vertex`: the
  round circle has no vertex, and the circle with a kink has its vertices at one point.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-- An isotopy matches the points of the circles of the two diagrams, in both directions: there
are maps `θ i` of the parameter line, from the `i`-th circle of `D` to the `e i`-th circle of
`D'`, and maps `θ' i` back, under which two parameters are the same point of the circles, and
have the same image on the surface, exactly if the corresponding parameters do. -/
theorem IsotopicVia.exists_param {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') :
    ∃ θ θ' : Fin n → ℝ → ℝ,
      (∀ i j s t, (D' (e i) (θ i s) = D' (e j) (θ j t) ↔ D i s = D j t) ∧
        (SameParam (e i) (e j) (θ i s) (θ j t) ↔ SameParam i j s t)) ∧
      ∀ i j s t, (D i (θ' i s) = D j (θ' j t) ↔ D' (e i) s = D' (e j) t) ∧
        (SameParam i j (θ' i s) (θ' j t) ↔ SameParam (e i) (e j) s t) := by
  obtain ⟨ε, φ, hφ, hiso, -⟩ := h
  have hflip : ∀ (b : Bool) (s : ℝ),
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam b s) = s := by
    intro b s
    cases b <;> simp [PlaneDiagram.flipParam]
  have key : ∀ (i j : Fin n) (s t : ℝ), D' (e i) (PlaneDiagram.flipParam (ε i) s) =
      D' (e j) (PlaneDiagram.flipParam (ε j) t) ↔ D i (φ i s) = D j (φ j t) :=
    fun i j s t => hiso.apply_eq_iff (x := (i, s)) (y := (j, t))
  have hsame : ∀ (i j : Fin n) (s t : ℝ), SameParam (e i) (e j) s t ↔ SameParam i j s t :=
    fun i j s t => and_congr_left fun _ => e.apply_eq_iff_eq
  refine ⟨fun i s => PlaneDiagram.flipParam (ε i) (Function.invFun (φ i) s),
    fun i s => φ i (PlaneDiagram.flipParam (ε i) s), fun i j s t => ⟨?_, ?_⟩,
    fun i j s t => ⟨?_, ?_⟩⟩
  · have h1 := key i j (Function.invFun (φ i) s) (Function.invFun (φ j) t)
    rwa [(hφ i).apply_invFun, (hφ j).apply_invFun] at h1
  · rw [hsame, PlaneDiagram.sameParam_flipParam ε, ← sameParam_reparam_iff hφ,
      (hφ i).apply_invFun, (hφ j).apply_invFun]
  · have h1 := key i j (PlaneDiagram.flipParam (ε i) s) (PlaneDiagram.flipParam (ε j) t)
    rw [hflip, hflip] at h1
    exact h1.symm
  · rw [hsame, sameParam_reparam_iff hφ, PlaneDiagram.sameParam_flipParam ε]

/-- Isotopic marked diagrams have vertices together. -/
theorem IsotopicVia.vertex_iff {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') :
    (∃ i j s t, D i s = D j t ∧ ¬ SameParam i j s t) ↔
      ∃ i j s t, D' i s = D' j t ∧ ¬ SameParam i j s t := by
  obtain ⟨θ, θ', hθ, hθ'⟩ := h.exists_param
  constructor
  · rintro ⟨i, j, s, t, hv, hne⟩
    exact ⟨e i, e j, θ i s, θ j t, (hθ i j s t).1.2 hv, fun hs => hne ((hθ i j s t).2.1 hs)⟩
  · rintro ⟨i, j, s, t, hv, hne⟩
    have h1 := hθ' (e.symm i) (e.symm j) s t
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact ⟨e.symm i, e.symm j, θ' _ s, θ' _ t, h1.1.2 hv, fun hs => hne (h1.2.1 hs)⟩

/-- A second move creates two vertices: the two points where the arcs of `D'` meet are passed
at different points of the circles, and they are different points of the surface. -/
theorem AddsBigon.vertices {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i j a b a' b' p q) :
    D' i p.1 = D' j p.2 ∧ D' i q.1 = D' j q.2 ∧ ¬ SameParam i j p.1 p.2 ∧
      ¬ SameParam i j q.1 q.2 ∧ D' i p.1 ≠ D' i q.1 := by
  obtain ⟨-, -, -, -, -, -, -, hs1, hs2, hpq, hne, hOp, hOq⟩ := h
  obtain ⟨p1, p2, ep⟩ : p ∈ D'.arcMeet i a b j a' b' := hpq ▸ Set.mem_insert p {q}
  obtain ⟨q1, q2, eq⟩ : q ∈ D'.arcMeet i a b j a' b' :=
    hpq ▸ Set.mem_insert_of_mem p (Set.mem_singleton q)
  refine ⟨ep, eq, hOp.not_sameParam, hOq.not_sameParam, fun hcon => hne ?_⟩
  have e1 : p.1 = q.1 := by
    by_contra h1
    have : (p.1, q.1) ∈ D'.arcSelfMeet i a b := ⟨p1, q1, h1, hcon⟩
    rw [hs1] at this
    exact this
  have e2 : p.2 = q.2 := by
    by_contra h2
    have : (p.2, q.2) ∈ D'.arcSelfMeet j a' b' := ⟨p2, q2, h2, by rw [← ep, ← eq, hcon]⟩
    rw [hs2] at this
    exact this
  exact Prod.ext e1 e2

/-- The disc of a third move contains a vertex: the point where the top arc meets the middle
arc is passed at two different points of the circles. -/
theorem IsTriangle.vertex {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle e i j k a b a' b' a'' b'' x y z) :
    D i x.1 = D j x.2 ∧ ¬ SameParam i j x.1 x.2 := by
  obtain ⟨-, -, -, -, hx, -, -, ox, -, -⟩ := h
  obtain ⟨-, -, ex⟩ : x ∈ D.arcMeet i a b j a' b' := hx ▸ Set.mem_singleton x
  exact ⟨ex, ox.not_sameParam⟩

/-- Two curls added to a plane diagram inside a round disc, read in the marked diagrams: the
chart of the round disc is a chart of a disc; outside the open arc the marked diagrams have the
same curves and the same marks; a point of the circles is mapped into the disc exactly if it
lies on the closed arc; the arc of the first marked diagram has no double point, and the double
points of the arc of the second are the two of the plane diagram, each in both orders. -/
theorem twoCurls_ofPlane {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b : ℝ} {p q : ℝ × ℝ}
    (h : PlaneDiagram.ChangedInDisc D D' c r (PlaneDiagram.OnArc i a b)
      (PlaneDiagram.InArc i a b)) (hr : 0 < r) (h0 : D.arcSelfMeet i a b = ∅)
    (h2 : D'.arcSelfMeet i a b = {p, q}) :
    IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (discChart c r hr.ne') ∧
      (∀ j u, ¬ PlaneDiagram.InArc i a b j u →
        ofPlane D' j u = ofPlane D j u ∧ ((ofPlane D').IsAhead j u ↔ (ofPlane D).IsAhead j u)) ∧
      (∀ j u, ofPlane D j u ∈ disc (discChart c r hr.ne') ↔ PlaneDiagram.OnArc i a b j u) ∧
      (∀ j u, ofPlane D' j u ∈ disc (discChart c r hr.ne') ↔ PlaneDiagram.OnArc i a b j u) ∧
      (ofPlane D).arcSelfMeet i a b = ∅ ∧
      (ofPlane D').arcSelfMeet i a b = {(p.1, p.2), (p.2, p.1), (q.1, q.2), (q.2, q.1)} := by
  refine ⟨isDiscChart_discChart c r _, fun j u hu => ⟨(h.1 j u hu).1, ?_⟩, fun j u => ?_,
    fun j u => ?_, arcSelfMeet_ofPlane_eq_empty h0, ?_⟩
  · exact ofPlane_isAhead_iff_of_changedInDisc h
      (fun x hx hc => absurd hx (h.2.1.notMem_crossings h0 hc)) hu
  · rw [disc_discChart c hr]
    exact h.2.1.1 j u
  · rw [disc_discChart c hr]
    exact h.2.2.1 j u
  · rw [arcSelfMeet_ofPlane, h2, Set.image_pair]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.eta]
    tauto

/-! ### The round circle and the circle with a kink -/

/-- The marked round circle has no vertex: two parameters with the same image are the same
point of the circle. -/
theorem markedRound_sameParam {i j : Fin 1} {s t : ℝ} (h : markedRound i s = markedRound j t) :
    SameParam i j s t := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [markedRound_apply, markedRound_apply] at h
  have hc : Real.cos s = Real.cos t := by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simpa using this
  have hs : Real.sin s = Real.sin t := by
    have := congrFun (congrArg WithLp.ofLp h) 1
    simpa using this
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩

/-- The marked circle with a kink has its vertices at one point of the plane, the point
`(0, 1 / 2)`. -/
theorem markedKink_vertex (m₁ m₂ : Bool) {i j : Fin 1} {s t : ℝ}
    (h : markedKink m₁ m₂ i s = markedKink m₁ m₂ j t) (hne : ¬ SameParam i j s t) :
    markedKink m₁ m₂ i s = !₂[0, 1 / 2] := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hval : ∀ u c : ℝ, SameParam (0 : Fin 1) 0 u c →
      markedKink m₁ m₂ 0 u = markedKink m₁ m₂ 0 c := by
    rintro u c ⟨-, k, hk⟩
    have e : u = c + k * (2 * Real.pi) := by linarith
    rw [e]
    exact ((markedKink m₁ m₂).periodic 0).int_mul k c
  rcases markedKink_double m₁ m₂ h hne with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hval _ _ h1]
    exact Witness.kinkDiagram_pi_div_six false false false 0
  · rw [hval _ _ h1]
    exact Witness.kinkDiagram_five_pi_div_six false false false 0

end MarkedDiagram

end Diagram
