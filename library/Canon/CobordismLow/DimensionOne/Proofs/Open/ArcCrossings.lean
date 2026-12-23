import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcFamily
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToLists

/-!
# The crossings of families of arcs

A point of an arc whose time stays at a moving centre, for one value of the parameter of the arc,
moves along the section of the crossings of the family of the arcs.  So a crossing under such a
point is carried to that point over every other parameter.

## Main results

* `CobordismLow.DimensionOne.Arcs.IsCut.transportPt_eq`: transport of crossings along arcs.
-/

open CategoryTheory Set Canon.Bordism

namespace CobordismLow.DimensionOne.Arcs

variable {P : Type*} [TopologicalSpace P] {m : ℕ} {A : Arcs P m} {k : Fin 1 → ℕ}
  {D : IntervalData P (k 0)} {a : SimplexCategory} (hA : A.IsCut D)
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- A point of an arc at a centre is a crossing of the family of the arcs. -/
theorem IsCut.mem_crossings {i : Fin A.num} {u : ℝ} (hu : u ∈ Icc 0 (A.stop i))
    {j : Fin (k 0 + 1)} {s : Canon.TopologicalSimplex a.len}
    (h : A.time i (u, g s) = D.centre j (g s)) :
    (A.point i (u, g s), s) ∈ crossings (hA.simplex (k := k) g).family j := by
  have ht : (A.point i (u, g s)).2 0 = (D.grid (k := k) g 0).midTime j s :=
    h.trans (D.mid_grid g j s).symm
  refine ⟨(hA.mem_total_family_iff g _).2 ⟨?_, i, u, hu, rfl⟩, ht⟩
  refine (IntervalData.mem_box_grid D g).2 ?_
  change A.time i (u, g s) ∈ _
  rw [h]
  exact ⟨(sub_lt_self _ (D.radius_pos _)).trans_le (D.monotone_centre _ (Fin.zero_le j)),
    (D.monotone_centre _ (Fin.le_last j)).trans_lt (lt_add_of_pos_right _ (D.radius_pos _))⟩

/-- A crossing under a point of an arc which stays at the centre is carried along the arcs. -/
theorem IsCut.transportPt_eq {s : Canon.TopologicalSimplex a.len} {p : Lists.Pt (k 0)}
    (hp : IsCrossing (hA.simplex (k := k) g).family (hA.simplex g).str s p) {i : Fin A.num}
    {u : ℝ} (hu : u ∈ Icc 0 (A.stop i)) (hpos : (A.point i (u, g s)).1 = p.2)
    (ht : ∀ t, A.time i (u, g t) = D.centre p.1.1 (g t)) (t : Canon.TopologicalSimplex a.len) :
    transportPt (hA.simplex (k := k) g).family (hA.simplex g).str s t p =
      (p.1, (A.point i (u, g t)).1) := by
  let F : C(Canon.TopologicalSimplex a.len, crossings (hA.simplex (k := k) g).family p.1.1) :=
    ⟨fun t ↦ ⟨(A.point i (u, g t), t), hA.mem_crossings g hu (ht t)⟩,
      (((inclLinear 1 A.coords).continuous.comp ((A.continuous_curve i).comp
        (continuous_const.prodMk g.continuous))).prodMk continuous_id).subtype_mk _⟩
  have he : (⟨crossingPos (hA.simplex (k := k) g).family s p, hp.mem⟩ :
      crossings (hA.simplex (k := k) g).family p.1.1) = F s :=
    Subtype.ext (Prod.ext (Prod.ext hpos.symm
      (time_ext ((D.mid_grid g p.1.1 s).trans (ht s).symm))) rfl)
  have hsec : crossingSection (hA.simplex (k := k) g).family p.1.1
      ⟨crossingPos (hA.simplex (k := k) g).family s p, hp.mem⟩ t = F t := by
    rw [he, crossingSection_eq _ _ F fun _ ↦ rfl]
  refine Prod.ext (transportPt_mark p) ?_
  rw [hp.transportPt_eq, hsec]
  rfl

end CobordismLow.DimensionOne.Arcs
