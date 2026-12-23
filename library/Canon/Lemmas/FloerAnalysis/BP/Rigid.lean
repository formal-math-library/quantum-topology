/-
Diagrams in which the second basepoints filter and see every periodic domain.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.BP.RigidAdmissible
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Rigid diagrams

A pointed diagram with a finite set `z` of further points is rigid when `z` filters its hat
complex and no periodic domain other than zero vanishes at all basepoints and at all points of
`z`.  Diagrams of knots in the three-sphere with several pairs of basepoints have this property
(Manolescu, Ozsváth and Sarkar, p.7), it implies admissibility, and it is followed along moves.

## Main results

* `FloerAnalysis.BP.notMem_circleSet_of_vanishesOnPeriodic`: points that filter are off the
  circles.
* `FloerAnalysis.BP.IsRigid.isAdmissible`: rigid diagrams are admissible.
-/

open Set

namespace FloerAnalysis.BP

/-- The points `z` filter the hat complex of `D`, and a periodic domain which vanishes at every
basepoint and at every point of `z` is zero. -/
structure IsRigid (D : PointedDiagram) (z : Finset D.Surface) : Prop where
  /-- The total multiplicity at `z` vanishes on periodic domains that avoid the basepoints. -/
  vanishes : D.VanishesOnPeriodic z
  /-- A periodic domain that vanishes at both kinds of basepoints is zero off the circles. -/
  eq_zero : ∀ P : D.Surface → ℤ,
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) P →
    (∀ p ∈ z, P p = 0) →
    ∀ y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, P y = 0

/-- A point of a finite set that filters lies off the circles: the function which is one at a
point of a circle and zero elsewhere is a periodic domain. -/
theorem notMem_circleSet_of_vanishesOnPeriodic {D : PointedDiagram} {z : Finset D.Surface}
    (h : D.VanishesOnPeriodic z) {p : D.Surface} (hp : p ∈ z) :
    p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := by
  classical
  intro hcirc
  have hzero : ∀ y, y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      (Pi.single p 1 : D.Surface → ℤ) y = 0 := fun y hy =>
    Pi.single_eq_of_ne (fun e : y = p => hy (e ▸ hcirc)) 1
  have hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) (Pi.single p 1) := by
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun q _ c hc u hu => ?_⟩
    · rw [hzero y (connectedComponentIn_subset _ _ hy).2, hzero x hx.2]
    · obtain ⟨m, rfl⟩ := hy
      exact hzero _ (D.w_notMem m)
    · exact Finset.sum_eq_zero fun j _ => by
        rw [hzero _ (hc.cornerSet_subset j (hu j)).2, mul_zero]
  have := h _ hP
  rw [Finset.sum_eq_single_of_mem p hp fun q _ hq => Pi.single_eq_of_ne hq _,
    Pi.single_eq_same] at this
  exact one_ne_zero this

namespace IsRigid

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- The points of a rigid diagram's set lie off the circles. -/
theorem notMem_circleSet (h : IsRigid D z) {p : D.Surface} (hp : p ∈ z) :
    p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper :=
  notMem_circleSet_of_vanishesOnPeriodic h.vanishes hp

/-- The points of a rigid diagram's set avoid every circle. -/
theorem notMem_range (h : IsRigid D z) :
    ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i) := fun _ hp i hi =>
  h.notMem_circleSet hp (hi.imp (fun hl => mem_iUnion.2 ⟨i, hl⟩) fun hu => mem_iUnion.2 ⟨i, hu⟩)

/-- A rigid diagram is admissible: a periodic domain without negative coefficient has total zero
at `z`, hence vanishes at each point of `z`. -/
theorem isAdmissible (h : IsRigid D z) : D.IsAdmissible := by
  refine isAdmissible_of_rigid D (z := fun i : Fin z.card => ((z.equivFin.symm i : z) : D.Surface))
    (fun i => h.notMem_circleSet (z.equivFin.symm i).2)
    (fun P hP h0 => h.eq_zero P hP fun p hp => by simpa using h0 (z.equivFin ⟨p, hp⟩))
    fun P hP => ?_
  rw [← h.vanishes P hP, ← Finset.sum_coe_sort z P]
  exact Fintype.sum_equiv z.equivFin.symm _ _ fun _ => rfl

end IsRigid

end FloerAnalysis.BP
