import Canon.Lemmas.ThreeDIndex.Homology.Turning

/-!
# The circles around the ends of the edges of an ideal triangulation

A small circle on a cusp around an end of an edge, anticlockwise as seen from the cusp, cuts off
the corners at that end once each. Its turning numbers are the coefficients of the equation of the
edge, and it is a boundary.

* `Checks.EdgeCircle.edgeCircle`: the circle as a normal multicurve.
* `Checks.EdgeCircle.turningNumber_edgeCircle`
* `Checks.EdgeCircle.homologyClass_edgeCircle`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace Checks.EdgeCircle

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The arcs of the circle around the end `v` of an edge: one at each corner there. -/
def circleArcs (v : T.CuspVertex) (t : T.Tet) (a c : Fin 4) : List Bool :=
  if h : a ≠ c then if T.vertexAt ⟨(t, a, c), h⟩ = v then [true] else [] else []

/-- The arcs at glued corners are the same. -/
theorem circleArcs_perm (v : T.CuspVertex) (f : T.Face) {a c : Fin 4}
    (ha : a ≠ (T.side (f, false)).2) (hc : c ≠ (T.side (f, false)).2) :
    circleArcs v (T.side (f, true)).1 (T.perm f a) (T.perm f c) =
      circleArcs v (T.side (f, false)).1 a c := by
  unfold circleArcs
  by_cases h : a = c
  · simp [h]
  · have e : T.vertexAt ⟨((T.side (f, false)).1, a, c), h⟩ =
        T.vertexAt ⟨((T.side (f, true)).1, T.perm f a, T.perm f c), (T.perm f).injective.ne h⟩ :=
      Quot.sound ⟨f, rfl, ha, hc, rfl⟩
    rw [dif_pos h, dif_pos ((T.perm f).injective.ne h), e]

/-- The circle around the end `v` of an edge, anticlockwise as seen from the cusp. -/
def edgeCircle (h : T.IsOrientedIdeal) (v : T.CuspVertex) : T.NormalMulticurve where
  arcs := circleArcs v
  arcs_self t a := by simp [circleArcs]
  arcs_ideal t a c hn := absurd (h.1 t a) hn
  sign_perm := h.2
  glue f π hπ hb := by
    have hne : ∀ i, i ≠ 1 → π i ≠ (T.side (f, false)).2 := fun i hi => hb ▸ π.injective.ne hi
    have h2 := circleArcs_perm v f (hne 0 (by decide)) (hne 2 (by decide))
    have h3 := circleArcs_perm v f (hne 0 (by decide)) (hne 3 (by decide))
    simp only [sideCrossings, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      swap_apply_left, swap_apply_right, h2, h3]
    simp [List.map_reverse, Function.comp_def]

open Classical in
/-- The circle turns once at each corner at its end and nowhere else. -/
theorem cornerTurning_edgeCircle (h : T.IsOrientedIdeal) (v : T.CuspVertex) :
    (edgeCircle h v).cornerTurning = T.vertexWeight (Pi.single v 1) := by
  funext t a c
  simp only [NormalMulticurve.cornerTurning, edgeCircle, circleArcs, vertexWeight, Pi.single_apply]
  split_ifs <;> simp [signedCount]

/-- **The edge equation as a turning number**: the turning numbers of the circle around an end of
an edge are the coefficients of the equation of that edge. -/
theorem turningNumber_edgeCircle (h : T.IsOrientedIdeal) (v : T.CuspVertex) (t : T.Tet)
    (j : Fin 3) :
    (edgeCircle h v).turningNumber t j = T.edgeCount (CuspVertex.edge T v) t j := by
  classical
  have hs := sum_cornerWeight_eq h (Pi.single v 1) 0 t j
  simp only [Pi.zero_apply, add_zero, sum_const_zero] at hs
  rw [NormalMulticurve.turningNumber, cornerTurning_edgeCircle, hs,
    sum_eq_single (CuspVertex.edge T v)]
  · rw [sum_eq_single v (fun w _ hw => Pi.single_eq_of_ne hw 1) (by simp), Pi.single_eq_same,
      one_mul]
  · intro e _ he
    rw [sum_eq_zero, zero_mul]
    intro w hw
    exact Pi.single_eq_of_ne (fun e' => he (by rw [← (mem_filter.1 hw).2, e'])) 1
  · simp

/-- The circle around an end of an edge is a boundary. -/
theorem homologyClass_edgeCircle (h : T.IsOrientedIdeal) (v : T.CuspVertex) :
    (edgeCircle h v).homologyClass = 0 := by
  classical
  rw [NormalMulticurve.homologyClass, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨Pi.single v 1, congrArg T.sideFlux (cornerTurning_edgeCircle h v).symm⟩

end Checks.EdgeCircle
