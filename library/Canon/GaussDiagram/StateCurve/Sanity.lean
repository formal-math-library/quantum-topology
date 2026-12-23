import Canon.GaussDiagram.StateCurve
import Canon.GaussDiagram.States.Sanity
import Canon.Lemmas.GaussDiagram.StateCurve
import Canon.Lemmas.GaussDiagram.BasedCut
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Tests for the curve of a state

Every point of the curve has two neighbours, so every component is a closed curve; the components
are counted by `GaussDiagramB.stateCircles`; the curves of the kink and of the left trefoil have
the numbers of components that the source gives.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- Neighbours on the curve are exchanged by a step in either direction. -/
theorem curveGraph_adj (D : GaussDiagramB n) (s : D.State) (u v : D.CurvePoint) :
    (D.curveGraph s).Adj u v ↔ u ≠ v ∧ (D.curveStep s u v ∨ D.curveStep s v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Every point of the curve has exactly two neighbours: the curve is closed, and it has no end
and no branching. -/
theorem curveGraph_degree_two (D : GaussDiagramB n) (s : D.State) (u : D.CurvePoint) :
    ∃ v w, v ≠ w ∧ ∀ z, (D.curveGraph s).Adj u z ↔ z = v ∨ z = w := by
  rcases u with ⟨e, b⟩ | e | ⟨i, a⟩
  · refine ⟨.inl (D.doublePerm s (e, b)), .inr (.inl (if b then e else D.next.symm e)),
      Sum.inl_ne_inr, fun z => ?_⟩
    rw [curveGraph_adj]
    rcases z with y | f | q
    · simp only [curveStep, Sum.inl.injEq, reduceCtorEq, or_false, ne_eq]
      constructor
      · rintro ⟨-, h | h⟩
        · exact h.symm
        · rw [← h]
          exact (doublePerm_doublePerm D s y).symm
      · rintro rfl
        exact ⟨fun h => doublePerm_ne D s (e, b) h.symm, Or.inl rfl⟩
    · cases b <;> simp only [curveStep, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or,
        or_false, and_true, ne_eq, reduceCtorEq, not_false_eq_true, true_and, Sum.inr.injEq,
        Sum.inl.injEq, if_false, if_true]
      · exact ⟨fun h => by rw [h, Equiv.symm_apply_apply],
          fun h => by rw [h, Equiv.apply_symm_apply]⟩
      · exact ⟨Eq.symm, Eq.symm⟩
    · simp [curveStep]
  · refine ⟨.inl (e, true), .inl (D.next e, false), by simp, fun z => ?_⟩
    rw [curveGraph_adj]
    rcases z with y | f | q <;> simp [curveStep]
  · refine ⟨.inr (.inr (i, a + 1)), .inr (.inr (i, a - 1)), ?_, fun z => ?_⟩
    · simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      revert a
      decide
    rw [curveGraph_adj]
    rcases z with y | f | ⟨j, c⟩
    · simp [curveStep]
    · simp [curveStep]
    · simp only [curveStep, ne_eq, Sum.inr.injEq, Prod.mk.injEq]
      have key : ∀ a c : ZMod 3, (a ≠ c ∧ (c = a + 1 ∨ a = c + 1)) ↔ (c = a + 1 ∨ c = a - 1) := by
        decide
      constructor
      · rintro ⟨hne, ⟨hij, h⟩ | ⟨hij, h⟩⟩
        · exact Or.inl ⟨hij.symm, h⟩
        · rcases (key a c).1 ⟨fun h' => hne ⟨hij.symm, h'⟩, Or.inr h⟩ with h' | h'
          · exact Or.inl ⟨hij, h'⟩
          · exact Or.inr ⟨hij, h'⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact ⟨fun h' => ((key a c).2 (Or.inl h)).1 h'.2, Or.inl ⟨rfl, h⟩⟩
        · obtain ⟨hne, h' | h'⟩ := (key a c).2 (Or.inr h)
          · exact ⟨fun e => hne e.2, Or.inl ⟨rfl, h'⟩⟩
          · exact ⟨fun e => hne e.2, Or.inr ⟨rfl, h'⟩⟩

/-- The components of the curve are counted by `GaussDiagramB.stateCircles`. -/
theorem curveGraph_components_eq_stateCircles (D : GaussDiagramB n) (s : D.State) :
    Nat.card (D.curveGraph s).ConnectedComponent = D.stateCircles s :=
  natCard_connectedComponent_curveGraph D s

/-- The curve is connected exactly if the state gives one closed curve. -/
theorem curveGraph_connected_iff (D : GaussDiagramB n) (s : D.State) :
    (D.curveGraph s).Connected ↔ D.stateCircles s = 1 := by
  rw [← natCard_connectedComponent_curveGraph, Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    obtain ⟨u⟩ := h.nonempty
    exact ⟨h.preconnected.subsingleton_connectedComponent, ⟨SimpleGraph.connectedComponentMk _ u⟩⟩
  · rintro ⟨hs, ⟨c⟩⟩
    obtain ⟨u, -⟩ := c.nonempty_supp
    exact (SimpleGraph.connected_iff _).2
      ⟨fun u v => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _), ⟨u⟩⟩

/-- The unknot diagram without arrows gives one closed curve. -/
theorem curveGraph_unknotDiagram_connected :
    ∀ s : unknotDiagram.State, (unknotDiagram.curveGraph s).Connected := fun s =>
  (curveGraph_connected_iff _ s).2 (stateCircles_unknotDiagram s)

/-- The curve of a kink is connected for the value `-1` of the state, where the strands cross, and
has two components for the value `1`. -/
theorem curveGraph_kinkDiagram_connected (σ : ℤˣ) (s : (kinkDiagram σ).State) :
    ((kinkDiagram σ).curveGraph s).Connected ↔ s 0 = -1 := by
  rw [curveGraph_connected_iff, stateCircles_kinkDiagram]
  rcases Int.units_eq_one_or (s 0) with h | h <;> simp [h]

/-- The eight curves of the left trefoil have `2`, `1`, `2`, `3` components according to the number
of arrows on which the state is `-1`. -/
theorem natCard_connectedComponent_curveGraph_trefoilDiagram (s : (trefoilDiagram (-1)).State) :
    Nat.card ((trefoilDiagram (-1)).curveGraph s).ConnectedComponent =
      if (Finset.univ.filter fun c => s c = -1).card = 0 then 2
      else if (Finset.univ.filter fun c => s c = -1).card = 1 then 1
      else if (Finset.univ.filter fun c => s c = -1).card = 2 then 2 else 3 :=
  (natCard_connectedComponent_curveGraph _ s).trans (stateCircles_trefoilDiagram s)

/-- The signs of the arrows play no part in the curve. -/
theorem curveGraph_sign_irrelevant (D : GaussDiagramB n) (f : Fin D.arrows → ℤˣ) (s : D.State) :
    ({ D with sign := f } : GaussDiagramB n).curveGraph s = D.curveGraph s := by
  unfold curveGraph
  congr 1
  funext u v
  rcases u with x | e | p <;> rcases v with y | g | q <;> rfl

/-! ### The curve in the plane -/

/-- The ends of a knot diagram can be numbered in the order of the circle. -/
theorem nonempty_numbering (G : GaussDiagramB 1) : Nonempty G.Numbering := by
  have hnd := G.nodup 0
  have hall : ∀ e, e ∈ G.circle 0 := fun e => by
    obtain ⟨i, hi⟩ := G.mem_iff e
    exact (hi 0).2 (Subsingleton.elim _ _)
  suffices ∀ c : Cycle (Fin G.arrows × Bool), c.Nodup → (∀ e, e ∈ c) →
      ∃ e : Fin (2 * G.arrows) ≃ Fin G.arrows × Bool, c = ↑(List.ofFn e) by
    obtain ⟨e, he⟩ := this _ hnd hall
    exact ⟨⟨e, he⟩⟩
  intro c
  induction c using Quotient.inductionOn' with
  | h l =>
    intro hl hm
    have hl' : l.Nodup := hl
    let f := List.Nodup.getEquivOfForallMemList l hl' hm
    have hlen : l.length = 2 * G.arrows := by
      simpa [Fintype.card_prod, mul_comm] using Fintype.card_congr f
    refine ⟨(finCongr hlen.symm).trans f, congrArg _ ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
    simp [f, List.Nodup.getEquivOfForallMemList]

/-- The number of the next end is one more, the last being followed by the first. -/
theorem numbering_next (G : GaussDiagramB 1) (ρ : G.Numbering) (e : Fin G.arrows × Bool) :
    ((ρ.1.symm (G.next e) : ℕ)) = ((ρ.1.symm e : ℕ) + 1) % (2 * G.arrows) := by
  have hnd : (List.ofFn ρ.1).Nodup := List.nodup_ofFn.2 ρ.1.injective
  have hi : ((ρ.1.symm e : ℕ)) < (List.ofFn ρ.1).length := by simp
  have h := List.formPerm_apply_getElem (List.ofFn ρ.1) hnd _ hi
  rw [← BasedGaussDiagram.next_eq_formPerm G _ ρ.2] at h
  simp only [List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply, List.length_ofFn] at h
  rw [h, Equiv.symm_apply_apply]

/-- Two angles `π x / a` name one point of the circle exactly if `x` and `y` differ by a multiple
of `2 a`. -/
theorem exp_place_eq_iff {a : ℕ} (ha : 0 < a) (x y : ℝ) :
    (Circle.exp (Real.pi * x / a) : ℂ) = Circle.exp (Real.pi * y / a) ↔
      ∃ m : ℤ, x = y + 2 * a * m := by
  rw [Circle.coe_inj, Circle.exp_eq_exp]
  have hπ := Real.pi_ne_zero
  have ha' : (a : ℝ) ≠ 0 := by positivity
  refine exists_congr fun m => ?_
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    field_simp

/-- Four times the place of a point, in steps between ends. -/
def quarter (G : GaussDiagramB 1) (ρ : G.Numbering) : G.CurvePoint → ℤ
  | .inl (e, b) => 4 * (ρ.1.symm e : ℕ) + if b then 1 else -1
  | .inr (.inl e) => 4 * (ρ.1.symm e : ℕ) + 2
  | .inr (.inr _) => 0

/-- A knot diagram with an arrow has no bare circle. -/
theorem no_bare_circle (G : GaussDiagramB 1) (e : Fin G.arrows × Bool)
    (i : {i : Fin 1 // (G.circle i).length = 0}) : False := by
  obtain ⟨i, hi⟩ := i
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  obtain ⟨j, hj⟩ := G.mem_iff e
  have hmem : e ∈ G.circle 0 := (hj 0).2 (Subsingleton.elim _ _)
  obtain ⟨⟨r, hr⟩⟩ := nonempty_numbering G
  rw [hr, Cycle.length_coe, List.length_ofFn] at hi
  have := (r.symm e).2
  omega

/-- The places of the points of the curve are different: no edge and no strand has length `0`. -/
theorem stateCurve_injective (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State) :
    Function.Injective (G.stateCurve ρ s).2 := by
  show Function.Injective (G.curvePlace ρ)
  intro u v h
  have hq : ∀ e : Fin G.arrows × Bool, ∀ w : G.CurvePoint,
      G.curvePlace ρ w = (Circle.exp (Real.pi * ((G.quarter ρ w : ℝ) / 4) / G.arrows) : ℂ) := by
    rintro e (⟨f, b⟩ | f | ⟨i, -⟩)
    · cases b <;> simp only [curvePlace, quarter, Bool.false_eq_true, if_false, if_true] <;>
        push_cast <;> congr 3 <;> ring
    · simp only [curvePlace, quarter]
      push_cast
      congr 3
      ring
    · exact (G.no_bare_circle e i).elim
  have main : ∀ e : Fin G.arrows × Bool, u = v := by
    intro e
    have ha : 0 < G.arrows := e.1.pos
    rw [hq e u, hq e v, exp_place_eq_iff ha] at h
    obtain ⟨m, hm⟩ := h
    have hm' : G.quarter ρ u = G.quarter ρ v + 8 * (G.arrows : ℤ) * m := by
      have : (G.quarter ρ u : ℝ) = G.quarter ρ v + 8 * (G.arrows : ℝ) * m := by linarith
      exact_mod_cast this
    have hb : ∀ w : G.CurvePoint, -1 ≤ G.quarter ρ w ∧
        G.quarter ρ w ≤ 8 * (G.arrows : ℤ) - 2 := by
      rintro (⟨f, b⟩ | f | ⟨i, -⟩)
      · have := (ρ.1.symm f).2
        cases b <;> simp only [quarter, Bool.false_eq_true, if_false, if_true] <;> omega
      · have := (ρ.1.symm f).2
        simp only [quarter]
        omega
      · exact (G.no_bare_circle e i).elim
    have h1 := hb u
    have h2 := hb v
    have hm0 : m = 0 := by
      have ha' : (0 : ℤ) < 8 * G.arrows := by positivity
      rcases lt_trichotomy m 0 with hlt | heq | hgt
      · nlinarith [(show m ≤ -1 by omega)]
      · exact heq
      · nlinarith [(show 1 ≤ m by omega)]
    rw [hm0, mul_zero, add_zero] at hm'
    rcases u with ⟨f, b⟩ | f | ⟨i, -⟩ <;> rcases v with ⟨g, c⟩ | g | ⟨k, -⟩
    all_goals first | exact (G.no_bare_circle e i).elim | exact (G.no_bare_circle e k).elim | skip
    · have hfg : b = c ∧ (ρ.1.symm f : ℕ) = ρ.1.symm g := by
        cases b <;> cases c <;>
          simp only [quarter, Bool.false_eq_true, if_false, if_true] at hm' <;>
          constructor <;> first | rfl | omega
      rw [hfg.1, ρ.1.symm.injective (Fin.ext hfg.2)]
    · cases b <;> simp only [quarter, Bool.false_eq_true, if_false, if_true] at hm' <;> omega
    · cases c <;> simp only [quarter, Bool.false_eq_true, if_false, if_true] at hm' <;> omega
    · simp only [quarter] at hm'
      rw [ρ.1.symm.injective (Fin.ext (show (ρ.1.symm f : ℕ) = ρ.1.symm g by omega))]
  rcases u with ⟨f, _⟩ | f | ⟨i, a⟩
  · exact main f
  · exact main f
  rcases v with ⟨g, _⟩ | g | ⟨j, b⟩
  · exact main g
  · exact main g
  obtain rfl : i = j := Subtype.ext (Subsingleton.elim _ _)
  simp only [curvePlace] at h
  rw [Circle.coe_inj, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hab : ((a.val : ℕ) : ℤ) = (b.val : ℕ) + 3 * m := by
    have : ((a.val : ℕ) : ℝ) = (b.val : ℕ) + 3 * m := by
      field_simp at hm
      linarith
    exact_mod_cast this
  have := a.val_lt
  have := b.val_lt
  have : a.val = b.val := by omega
  rw [ZMod.val_injective 3 this]

/-- The points lie on the unit circle. -/
theorem stateCurve_norm (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    (u : G.CurvePoint) : ‖(G.stateCurve ρ s).2 u‖ = 1 := by
  rcases u with ⟨_, _⟩ | _ | _ <;> exact Circle.norm_coe _

/-- The curve never turns back: two edges that meet at a point lie on different lines, so the
closed polygons are immersed. -/
theorem stateCurve_not_collinear (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    {u v w : G.CurvePoint} (hv : (G.stateCurve ρ s).1.Adj u v)
    (hw : (G.stateCurve ρ s).1.Adj u w) (hvw : v ≠ w) :
    ¬ Collinear ℝ ({(G.stateCurve ρ s).2 u, (G.stateCurve ρ s).2 v,
      (G.stateCurve ρ s).2 w} : Set ℂ) := by
  have hi := G.stateCurve_injective ρ s
  have hs : EuclideanGeometry.Cospherical
      ({(G.stateCurve ρ s).2 u, (G.stateCurve ρ s).2 v, (G.stateCurve ρ s).2 w} : Set ℂ) :=
    ⟨0, 1, by
      intro p hp
      rcases hp with rfl | rfl | rfl <;> rw [dist_zero_right, stateCurve_norm]⟩
  exact affineIndependent_iff_not_collinear_set.1
    (hs.affineIndependent_of_ne (hi.ne hv.ne) (hi.ne hw.ne) (hi.ne hvw))

/-- The arc after an end is the short one: it leaves the free end after the end and reaches, a
quarter of a full turn divided by the number of arrows further on, the free end before the next
end, with its point half way. -/
theorem stateCurve_arc (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    (e : Fin G.arrows × Bool) :
    (G.stateCurve ρ s).2 (.inr (.inl e)) =
        (G.stateCurve ρ s).2 (.inl (e, true)) * Circle.exp (Real.pi / (4 * G.arrows)) ∧
      (G.stateCurve ρ s).2 (.inl (G.next e, false)) =
        (G.stateCurve ρ s).2 (.inl (e, true)) * Circle.exp (Real.pi / (2 * G.arrows)) := by
  have ha : 0 < G.arrows := e.1.pos
  have ha' : (G.arrows : ℝ) ≠ 0 := by positivity
  simp only [stateCurve, curvePlace, Bool.false_eq_true, if_false, if_true]
  refine ⟨?_, ?_⟩
  · rw [← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    field_simp
    ring
  · rw [← Circle.coe_mul, ← Circle.exp_add, numbering_next,
      show Real.pi * ((((ρ.1.symm e : ℕ)) : ℝ) + 1 / 4) / G.arrows + Real.pi / (2 * G.arrows) =
        Real.pi * ((((ρ.1.symm e : ℕ)) : ℝ) + 3 / 4) / G.arrows by field_simp; ring,
      exp_place_eq_iff ha]
    refine ⟨-((((ρ.1.symm e : ℕ) + 1) / (2 * G.arrows) : ℕ) : ℤ), ?_⟩
    have h := Nat.mod_add_div ((ρ.1.symm e : ℕ) + 1) (2 * G.arrows)
    have h' : (((((ρ.1.symm e : ℕ) + 1) % (2 * G.arrows) : ℕ)) : ℝ) +
        2 * G.arrows * ((((ρ.1.symm e : ℕ) + 1) / (2 * G.arrows) : ℕ) : ℝ) =
        ((ρ.1.symm e : ℕ) : ℝ) + 1 := by exact_mod_cast h
    generalize ((ρ.1.symm e : ℕ) + 1) / (2 * G.arrows) = q at h' ⊢
    generalize ((ρ.1.symm e : ℕ) + 1) % (2 * G.arrows) = r at h' ⊢
    push_cast
    linarith

/-- Where the state is `1` the two strands of a chord do not meet. -/
theorem stateCurve_strands_disjoint (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    (c : Fin G.arrows) (hc : s c = 1) :
    Disjoint
      (segment ℝ ((G.stateCurve ρ s).2 (.inl ((c, false), false)))
        ((G.stateCurve ρ s).2 (.inl (G.doublePerm s ((c, false), false)))))
      (segment ℝ ((G.stateCurve ρ s).2 (.inl ((c, false), true)))
        ((G.stateCurve ρ s).2 (.inl (G.doublePerm s ((c, false), true))))) := by
  have ha : 0 < G.arrows := c.pos
  have ha' : (G.arrows : ℝ) ≠ 0 := by positivity
  have hπ := Real.pi_pos
  set x : ℝ := ((ρ.1.symm (c, false) : ℕ) : ℝ) with hx
  set y : ℝ := ((ρ.1.symm (c, true) : ℕ) : ℝ) with hy
  have hd : ∀ x : Fin G.arrows × Bool × Bool, G.doublePerm s ((x.1, x.2.1), x.2.2) =
      ((x.1, !x.2.1), if s x.1 = 1 then !x.2.2 else x.2.2) := fun _ => rfl
  rw [hd (c, false, false), hd (c, false, true)]
  simp only [stateCurve, curvePlace, hc, if_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, ← hx, ← hy]
  -- the component along the middle direction of the chord separates the two strands
  set φ : ℝ := Real.pi * ((x + y) / 2) / G.arrows with hφ
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulLeft ℝ (Circle.exp (-φ) : ℂ))
  have hL : ∀ z, L (Circle.exp (Real.pi * z / G.arrows) : ℂ) =
      Real.cos (Real.pi * (z - (x + y) / 2) / G.arrows) := by
    intro z
    show ((Circle.exp (-φ) : ℂ) * Circle.exp (Real.pi * z / G.arrows)).re = _
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    congr 1
    rw [hφ]
    field_simp
    ring
  have hne : (ρ.1.symm (c, false) : ℕ) ≠ (ρ.1.symm (c, true) : ℕ) := fun h => by
    simpa using ρ.1.symm.injective (Fin.ext h)
  have hxl : x < 2 * G.arrows := by
    rw [hx]; exact_mod_cast (ρ.1.symm (c, false)).2
  have hyl : y < 2 * G.arrows := by
    rw [hy]; exact_mod_cast (ρ.1.symm (c, true)).2
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have hcos : Real.cos (Real.pi * (x + -(1 / 4) - (x + y) / 2) / G.arrows) ≠
      Real.cos (Real.pi * (x + 1 / 4 - (x + y) / 2) / G.arrows) := by
    intro h
    obtain ⟨m, hm | hm⟩ := (Real.cos_eq_cos_iff).1 h
    · field_simp at hm
      have : (2 * (2 * (m : ℝ)) * G.arrows : ℝ) = 1 := by linarith
      have h1 : ((4 * m * G.arrows : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : 4 * m * (G.arrows : ℤ) = 1 := by exact_mod_cast h1
      rw [mul_assoc] at h2
      omega
    · field_simp at hm
      have : (x - y : ℝ) = 2 * m * G.arrows := by linarith
      have h1 : (((ρ.1.symm (c, false) : ℕ) : ℤ) - ((ρ.1.symm (c, true) : ℕ) : ℤ) : ℤ) =
          2 * G.arrows * m := by
        have : ((((ρ.1.symm (c, false) : ℕ) : ℤ) - ((ρ.1.symm (c, true) : ℕ) : ℤ) : ℤ) : ℝ) =
            ((2 * (G.arrows : ℤ) * m : ℤ) : ℝ) := by
          push_cast
          rw [← hx, ← hy]
          linarith
        exact_mod_cast this
      have := (ρ.1.symm (c, false)).2
      have := (ρ.1.symm (c, true)).2
      rcases lt_trichotomy m 0 with hlt | heq | hgt
      · nlinarith [(show m ≤ -1 by omega)]
      · subst heq; exact hne (by omega)
      · nlinarith [(show 1 ≤ m by omega)]
  rw [Set.disjoint_left]
  intro z hz hz'
  have hz1 : L z = Real.cos (Real.pi * (x + -(1 / 4) - (x + y) / 2) / G.arrows) := by
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
    rw [map_add, map_smul, map_smul, hL, hL, smul_eq_mul, smul_eq_mul,
      show Real.cos (Real.pi * (y + 1 / 4 - (x + y) / 2) / G.arrows) =
        Real.cos (Real.pi * (x + -(1 / 4) - (x + y) / 2) / G.arrows) by
        rw [← Real.cos_neg]; congr 1; ring, ← add_mul, hpq, one_mul]
  have hz2 : L z = Real.cos (Real.pi * (x + 1 / 4 - (x + y) / 2) / G.arrows) := by
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz'
    rw [map_add, map_smul, map_smul, hL, hL, smul_eq_mul, smul_eq_mul,
      show Real.cos (Real.pi * (y + -(1 / 4) - (x + y) / 2) / G.arrows) =
        Real.cos (Real.pi * (x + 1 / 4 - (x + y) / 2) / G.arrows) by
        rw [← Real.cos_neg]; congr 1; ring, ← add_mul, hpq, one_mul]
  exact hcos (hz1.symm.trans hz2)

/-- Where the state is `-1` the two strands of a chord meet. -/
theorem stateCurve_strands_cross (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    (c : Fin G.arrows) (hc : s c = -1) :
    ∃ z : ℂ,
      z ∈ segment ℝ ((G.stateCurve ρ s).2 (.inl ((c, false), false)))
        ((G.stateCurve ρ s).2 (.inl (G.doublePerm s ((c, false), false)))) ∧
      z ∈ segment ℝ ((G.stateCurve ρ s).2 (.inl ((c, false), true)))
        ((G.stateCurve ρ s).2 (.inl (G.doublePerm s ((c, false), true)))) := by
  have ha : 0 < G.arrows := c.pos
  have hπ := Real.pi_pos
  have hne : (ρ.1.symm (c, false) : ℕ) ≠ (ρ.1.symm (c, true) : ℕ) := fun h => by
    simpa using ρ.1.symm.injective (Fin.ext h)
  have hxl := (ρ.1.symm (c, false)).2
  have hyl := (ρ.1.symm (c, true)).2
  have hd : ∀ x : Fin G.arrows × Bool × Bool, G.doublePerm s ((x.1, x.2.1), x.2.2) =
      ((x.1, !x.2.1), if s x.1 = 1 then !x.2.2 else x.2.2) := fun _ => rfl
  have hc' : ¬ s c = 1 := by rw [hc]; decide
  rw [hd (c, false, false), hd (c, false, true)]
  simp only [stateCurve, curvePlace, hc', if_true, Bool.not_false, Bool.false_eq_true, if_false]
  generalize (ρ.1.symm (c, false) : ℕ) = j at hne hxl ⊢
  generalize (ρ.1.symm (c, true) : ℕ) = k at hne hyl ⊢
  have ha' : (0 : ℝ) < G.arrows := by exact_mod_cast ha
  set A : ℝ := Real.pi * (((j : ℝ) - k) / 2 - 1 / 4) / G.arrows with hA
  set B : ℝ := Real.pi * (((j : ℝ) - k) / 2 + 1 / 4) / G.arrows with hB
  set φ : ℝ := Real.pi * (((j : ℝ) + k) / 2) / G.arrows with hφ
  have hP : ∀ w θ : ℝ, φ + θ = Real.pi * w / G.arrows →
      (Circle.exp (Real.pi * w / G.arrows) : ℂ) = (Circle.exp φ : ℂ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    intro w θ h
    rw [← h, Circle.exp_add, Circle.coe_mul, Circle.coe_exp θ, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hP ((j : ℝ) + -(1 / 4)) A (by rw [hφ, hA]; field_simp; ring),
    hP ((k : ℝ) + -(1 / 4)) (-B) (by rw [hφ, hB]; field_simp; ring),
    hP ((j : ℝ) + 1 / 4) B (by rw [hφ, hB]; field_simp; ring),
    hP ((k : ℝ) + 1 / 4) (-A) (by rw [hφ, hA]; field_simp; ring)]
  have hS : 0 < Real.sin A * Real.sin B := by
    rcases lt_or_gt_of_ne hne with hjk | hjk
    · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      have h2 : (k : ℝ) + 1 ≤ 2 * G.arrows := by exact_mod_cast hyl
      have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
        (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_) <;>
      · simp only [hA, hB, div_lt_iff₀ ha', lt_div_iff₀ ha']
        nlinarith
    · have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      have h2 : (j : ℝ) + 1 ≤ 2 * G.arrows := by exact_mod_cast hxl
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine mul_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
      · simp only [hA, hB, div_lt_iff₀ ha', lt_div_iff₀ ha']
        nlinarith
  have hne0 : Real.sin A + Real.sin B ≠ 0 := fun h => by
    have : Real.sin B = -Real.sin A := by linarith
    rw [this] at hS
    nlinarith [mul_self_nonneg (Real.sin A)]
  set t : ℝ := Real.sin A / (Real.sin A + Real.sin B) with ht
  have ht0 : 0 ≤ t ∧ 0 ≤ 1 - t := by
    have e : 1 - t = Real.sin B / (Real.sin A + Real.sin B) := by rw [ht]; field_simp; ring
    rw [e, ht]
    rcases mul_pos_iff.1 hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_nonneg h1.le (by linarith), div_nonneg h2.le (by linarith)⟩
    · exact ⟨div_nonneg_of_nonpos h1.le (by linarith), div_nonneg_of_nonpos h2.le (by linarith)⟩
  refine ⟨_, ⟨1 - t, t, ht0.2, ht0.1, by ring, rfl⟩, t, 1 - t, ht0.1, ht0.2, by ring, ?_⟩
  have key : (1 - t) * Real.sin A - t * Real.sin B = 0 := by
    rw [ht]; field_simp; ring
  simp only [Complex.real_smul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have key' : ((1 - t : ℝ) : ℂ) * (Real.sin A : ℂ) - (t : ℂ) * (Real.sin B : ℂ) = 0 := by
    exact_mod_cast key
  linear_combination (-2 * (Circle.exp φ : ℂ) * Complex.I) * key'

/-- Another numbering turns the picture about the centre. -/
theorem stateCurve_numbering_turn (G : GaussDiagramB 1) (ρ ρ' : G.Numbering) (s : G.State) :
    ∃ z : Circle, ∀ u : G.CurvePoint,
      (G.stateCurve ρ' s).2 u = z * (G.stateCurve ρ s).2 u := by
  by_cases ha : G.arrows = 0
  · refine ⟨1, fun u => ?_⟩
    rcases u with ⟨e, _⟩ | e | p
    · exact (Fin.cast ha e.1).elim0
    · exact (Fin.cast ha e.1).elim0
    · simp [stateCurve, curvePlace]
  have ha0 : 0 < G.arrows := Nat.pos_of_ne_zero ha
  have hN : 0 < 2 * G.arrows := by omega
  let e₀ := ρ.1 ⟨0, hN⟩
  let d : ℕ := (ρ'.1.symm e₀ : ℕ)
  have hstep : ∀ m : ℕ, ∀ hm : m < 2 * G.arrows,
      (ρ'.1.symm (ρ.1 ⟨m, hm⟩) : ℕ) = (m + d) % (2 * G.arrows) := by
    intro m
    induction m with
    | zero => intro hm; rw [Nat.zero_add, Nat.mod_eq_of_lt (ρ'.1.symm e₀).2]
    | succ m ih =>
      intro hm
      have hm' : m < 2 * G.arrows := by omega
      have h1 : G.next (ρ.1 ⟨m, hm'⟩) = ρ.1 ⟨m + 1, hm⟩ := by
        rw [← Equiv.symm_apply_eq]
        refine Fin.ext ?_
        rw [numbering_next, Equiv.symm_apply_apply]
        exact Nat.mod_eq_of_lt hm
      rw [← h1, numbering_next, ih hm', Nat.mod_add_mod, Nat.add_right_comm]
  have hshift : ∀ e, ∃ q : ℕ,
      ((ρ'.1.symm e : ℕ) : ℝ) = ((ρ.1.symm e : ℕ) : ℝ) + d - 2 * G.arrows * q := by
    intro e
    have h := hstep (ρ.1.symm e : ℕ) (ρ.1.symm e).2
    rw [Fin.eta, Equiv.apply_symm_apply] at h
    refine ⟨((ρ.1.symm e : ℕ) + d) / (2 * G.arrows), ?_⟩
    have h' := Nat.mod_add_div ((ρ.1.symm e : ℕ) + d) (2 * G.arrows)
    rw [← h] at h'
    generalize ((ρ.1.symm e : ℕ) + d) / (2 * G.arrows) = q at h' ⊢
    have h'' : ((ρ'.1.symm e : ℕ) : ℝ) + 2 * G.arrows * (q : ℝ) =
        ((ρ.1.symm e : ℕ) : ℝ) + d := by exact_mod_cast h'
    linarith
  refine ⟨Circle.exp (Real.pi * d / G.arrows), fun u => ?_⟩
  have ha' : (G.arrows : ℝ) ≠ 0 := by positivity
  have move : ∀ (e : Fin G.arrows × Bool) (δ : ℝ),
      (Circle.exp (Real.pi * (((ρ'.1.symm e : ℕ) : ℝ) + δ) / G.arrows) : ℂ) =
        (Circle.exp (Real.pi * d / G.arrows) : ℂ) *
          Circle.exp (Real.pi * (((ρ.1.symm e : ℕ) : ℝ) + δ) / G.arrows) := by
    intro e δ
    obtain ⟨q, hq⟩ := hshift e
    rw [← Circle.coe_mul, ← Circle.exp_add,
      show Real.pi * d / G.arrows + Real.pi * (((ρ.1.symm e : ℕ) : ℝ) + δ) / G.arrows =
        Real.pi * (d + (((ρ.1.symm e : ℕ) : ℝ) + δ)) / G.arrows by field_simp,
      exp_place_eq_iff ha0]
    refine ⟨-(q : ℤ), ?_⟩
    push_cast
    linarith
  rcases u with ⟨e, b⟩ | e | p
  · exact move e _
  · exact move e _
  · exact (G.no_bare_circle e₀ p.1).elim

/-- The components of the plane curve are counted by `GaussDiagramB.stateCircles`. -/
theorem stateCurve_components (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State) :
    Nat.card (G.stateCurve ρ s).1.ConnectedComponent = G.stateCircles s :=
  natCard_connectedComponent_curveGraph G s

/-- Every end point of an edge of the plane curve has exactly two edges: the polygons are
closed. -/
theorem stateCurve_degree_two (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State)
    (u : G.CurvePoint) :
    ∃ v w, v ≠ w ∧ ∀ z, (G.stateCurve ρ s).1.Adj u z ↔ z = v ∨ z = w :=
  curveGraph_degree_two G s u

/-- On the kink the value `1` gives two polygons and the value `-1` one, whatever the sign. -/
theorem stateCurve_kinkDiagram (σ : ℤˣ) (ρ : (kinkDiagram σ).Numbering)
    (s : (kinkDiagram σ).State) :
    ((kinkDiagram σ).stateCurve ρ s).1.Connected ↔ s 0 = -1 :=
  curveGraph_kinkDiagram_connected σ s

/-- The table of the source: the curves of the eight states of the left trefoil have `2`, `1`,
`2`, `3` components according to the number of values `-1`. -/
theorem stateCurve_trefoilDiagram (ρ : (trefoilDiagram (-1)).Numbering)
    (s : (trefoilDiagram (-1)).State) :
    Nat.card ((trefoilDiagram (-1)).stateCurve ρ s).1.ConnectedComponent =
      if (Finset.univ.filter fun c => s c = -1).card = 0 then 2
      else if (Finset.univ.filter fun c => s c = -1).card = 1 then 1
      else if (Finset.univ.filter fun c => s c = -1).card = 2 then 2 else 3 :=
  natCard_connectedComponent_curveGraph_trefoilDiagram s

/-- The eight states of the left trefoil: its curve is not the same for all of them. -/
theorem stateCurve_trefoilDiagram_not_constant (ρ : (trefoilDiagram (-1)).Numbering) :
    Nat.card ((trefoilDiagram (-1)).stateCurve ρ fun _ => 1).1.ConnectedComponent ≠
      Nat.card ((trefoilDiagram (-1)).stateCurve ρ fun _ => -1).1.ConnectedComponent := by
  rw [stateCurve_components, stateCurve_components]
  decide

/-- The diagram of the left trefoil has numberings, and in the picture of any one of them no two
points coincide and the eight states have the curves of the table. -/
theorem exists_stateCurve_trefoilDiagram :
    ∃ ρ : (trefoilDiagram (-1)).Numbering, ∀ s : (trefoilDiagram (-1)).State,
      Function.Injective ((trefoilDiagram (-1)).stateCurve ρ s).2 ∧
        Nat.card ((trefoilDiagram (-1)).stateCurve ρ s).1.ConnectedComponent =
          if (Finset.univ.filter fun c => s c = -1).card = 0 then 2
          else if (Finset.univ.filter fun c => s c = -1).card = 1 then 1
          else if (Finset.univ.filter fun c => s c = -1).card = 2 then 2 else 3 := by
  obtain ⟨ρ⟩ := nonempty_numbering (trefoilDiagram (-1))
  exact ⟨ρ, fun s => ⟨stateCurve_injective _ ρ s, stateCurve_trefoilDiagram ρ s⟩⟩

/-- The states of every knot diagram have curves with two edges at each point, the points
different. -/
theorem exists_stateCurve (G : GaussDiagramB 1) (s : G.State) :
    ∃ ρ : G.Numbering, Function.Injective (G.stateCurve ρ s).2 ∧
      ∀ u, ∃ v w, v ≠ w ∧ ∀ z, (G.stateCurve ρ s).1.Adj u z ↔ z = v ∨ z = w := by
  obtain ⟨ρ⟩ := nonempty_numbering G
  exact ⟨ρ, stateCurve_injective G ρ s, stateCurve_degree_two G ρ s⟩

/-- The signs of the arrows play no part in the plane curve. -/
theorem stateCurve_sign_irrelevant (G : GaussDiagramB 1) (f : Fin G.arrows → ℤˣ)
    (ρ : G.Numbering) (s : G.State) :
    ({ G with sign := f } : GaussDiagramB 1).stateCurve ρ s = G.stateCurve ρ s :=
  Prod.ext (curveGraph_sign_irrelevant G f s) (funext fun u => by
    rcases u with x | e | p <;> rfl)

end GaussDiagramB
