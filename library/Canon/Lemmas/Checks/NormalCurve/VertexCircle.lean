/-
Small circles around the vertices of the cusp triangulations.
-/
import Canon.Lemmas.Checks.EdgeCircleSpan
import Canon.Lemmas.Checks.NormalCurve.Components
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.InducedClass

/-!
# Circles around an end of an edge

The anticlockwise circle around an end of an edge is a single closed curve, and it is not essential.
Two multicurves are homologous exactly when their signed numbers of arcs differ by numbers of such
circles and by constants in the triangles.

## Main results

* `Checks.NormalCurve.sameComponent_edgeCircle`: the circle is connected.
* `Checks.NormalCurve.not_isEssential_edgeCircle`
* `Checks.NormalCurve.homologyClass_eq_iff`: when two multicurves are homologous.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra Checks.EdgeCircle

namespace Checks.NormalCurve

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)
  (v : T.CuspVertex)

/-- The arcs at a corner of the vertex. -/
theorem arcs_edgeCircle_of_eq {t : T.Tet} {a c : Fin 4} (hac : a ≠ c)
    (hv : T.vertexAt ⟨(t, a, c), hac⟩ = v) : (edgeCircle h v).arcs t a c = [true] := by
  show circleArcs v t a c = _
  rw [circleArcs, dif_pos hac, if_pos hv]

/-- An arc of the circle is the only one at its corner, and the corner is at the vertex. -/
theorem exists_corner_of_arc (x : Arc (edgeCircle h v)) :
    ∃ y : T.Corner, T.vertexAt y = v ∧ x.place = (y.1.1, y.1.2.1, y.1.2.2, 0) := by
  obtain ⟨⟨t, a, c⟩, i, hi⟩ := x
  change i < (circleArcs v t a c).length at hi
  rw [circleArcs] at hi
  split_ifs at hi with hac hv
  · exact ⟨⟨(t, a, c), hac⟩, hv, by simp [Arc.place, Nat.lt_one_iff.1 hi]⟩
  · simp at hi
  · simp at hi

/-- **The circle is one closed curve.** -/
theorem sameComponent_edgeCircle (x y : Arc (edgeCircle h v)) :
    (edgeCircle h v).SameComponent x.place y.place := by
  obtain ⟨p, hp, ex⟩ := exists_corner_of_arc h v x
  obtain ⟨q, hq, ey⟩ := exists_corner_of_arc h v y
  rw [ex, ey, ← hp]
  exact EdgeCircle.sameComponent_edgeCircle h p q (hp.trans hq.symm)

/-- The circle is not essential. -/
theorem not_isEssential_edgeCircle : ¬(edgeCircle h v).IsEssential := by
  obtain ⟨⟨⟨t, a, c⟩, hac⟩, hx⟩ : ∃ x, T.vertexAt x = v := Quot.exists_rep v
  have hl : 0 < ((edgeCircle h v).arcs t a c).length := by
    rw [arcs_edgeCircle_of_eq h v hac hx]
    exact Nat.one_pos
  exact fun hess => (isEssential_iff_homologyClass_ne_zero h _ ⟨(t, a, c), ⟨0, hl⟩⟩
    (sameComponent_edgeCircle h v)).1 hess (homologyClass_edgeCircle h v)

/-- **Homologous multicurves:** two multicurves have one class exactly when their signed numbers of
arcs differ by integers `u` at the vertices, the numbers of small circles, and by integers `κ` in
the triangles, an arc around each of the three corners of a triangle bounding the rest of it. -/
theorem homologyClass_eq_iff (γ δ : T.NormalMulticurve) :
    γ.homologyClass = δ.homologyClass ↔
      ∃ (u : T.CuspVertex → ℤ) (κ : T.Tet → Fin 4 → ℤ), ∀ x : T.Corner,
        δ.cornerTurning x.1.1 x.1.2.1 x.1.2.2 =
          γ.cornerTurning x.1.1 x.1.2.1 x.1.2.2 + u (T.vertexAt x) + κ x.1.1 x.1.2.1 := by
  rw [NormalMulticurve.homologyClass, NormalMulticurve.homologyClass, QuotientAddGroup.eq,
    AddSubgroup.mem_addSubgroupOf]
  change (∃ u, T.sideFlux (T.vertexWeight u) = -T.sideFlux γ.cornerTurning +
    T.sideFlux δ.cornerTurning) ↔ _
  simp only [sideFlux_neg_add, sideFlux_eq_sideFlux_iff]
  refine exists_congr fun u => ⟨fun H => ?_, fun ⟨κ, H⟩ t a c d hac had => ?_⟩
  · refine ⟨fun t a => δ.cornerTurning t a (a + 1) - γ.cornerTurning t a (a + 1) -
      T.vertexWeight u t a (a + 1), fun ⟨⟨t, a, c⟩, hac⟩ => ?_⟩
    have e := H t a c (a + 1) hac ((by decide : ∀ a : Fin 4, a ≠ a + 1) a)
    simp only [Pi.add_apply, Pi.neg_apply] at e
    rw [vertexWeight_of_ne u t hac] at e
    simp only
    linarith
  · have e₁ := H ⟨(t, a, c), hac⟩
    have e₂ := H ⟨(t, a, d), had⟩
    simp only at e₁ e₂
    rw [vertexWeight_of_ne u t hac, vertexWeight_of_ne u t had]
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith

end Checks.NormalCurve

end
