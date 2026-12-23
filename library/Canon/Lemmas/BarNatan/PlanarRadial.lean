/-
Planar arc diagrams: the radial diagram is planar, and planarity survives renaming the holes.
-/
import Canon.Lemmas.BarNatan.PlanarEuler

/-!
# Radial diagrams are planar

The radial diagram `BarNatan.ArcDiagram.radial k` has one hole, `k` marked points on the outer
circle and on the hole, and `k` radial arcs, the `q`-th of which joins the `q`-th marked points
of the two circles.  It can be drawn in the annulus, and this file proves that its code is planar
in the sense of `BarNatan.ArcDiagram.IsDrawable`, by the criterion
`BarNatan.ArcDiagram.isDrawable_of_forall_exists_potential`: a function on the marked points that
changes sign along the arcs and sums to zero over the outer circle is the difference, across the
arcs, of its partial sums around the outer circle, which are constant on the strips between
consecutive arcs.

## Main results

* `BarNatan.ArcDiagram.IsDrawable.reindex`: renaming the holes of a planar diagram gives a planar
  diagram.
* `BarNatan.ArcDiagram.sum_Iio_finRotate`: the partial sums of a family on a circle with
  vanishing total sum, before the successor of a point and up to the point.
* `BarNatan.ArcDiagram.isDrawable_radial`: the radial diagram is planar.
-/

namespace BarNatan

namespace ArcDiagram

/-- Renaming the holes of a planar diagram along a bijection gives a planar diagram. -/
theorem IsDrawable.reindex {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {ι' : Type}
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') {D : ArcDiagram ι ks k} (h : D.IsDrawable) :
    (D.reindex e).IsDrawable :=
  (isDrawable_reindex e D).2 h

/-- For a family of rational numbers indexed by the points of a circle whose total sum vanishes,
the sum over the points before the successor of `q` on the circle is the sum over the points up
to `q`. -/
theorem sum_Iio_finRotate {k : ℕ} (a : Fin k → ℚ) (ha : ∑ j, a j = 0) (q : Fin k) :
    ∑ j ∈ Finset.Iio (finRotate k q), a j = ∑ j ∈ Finset.Iic q, a j := by
  cases k with
  | zero => exact q.elim0
  | succ n =>
    rcases eq_or_ne q (Fin.last n) with rfl | hq
    · have h1 : Finset.Iio (finRotate (n + 1) (Fin.last n)) = ∅ := by
        rw [finRotate_last]
        ext j
        simp
      have h2 : Finset.Iic (Fin.last n) = Finset.univ := by
        ext j
        simp [Fin.le_last]
      rw [h1, h2, Finset.sum_empty, ha]
    · have h1 : Finset.Iio (finRotate (n + 1) q) = Finset.Iic q := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def,
          coe_finRotate_of_ne_last hq]
        omega
      rw [h1]

/-- The radial diagram is planar: every function on its marked points that changes sign along
the radial arcs and sums to zero over the outer circle is the difference across the arcs of its
partial sums around the outer circle. -/
theorem isDrawable_radial (k : ℕ) : (radial k).IsDrawable := by
  refine isDrawable_of_forall_exists_potential fun z hz hout _ => ?_
  have ha : ∑ j : Fin k, (z (Sum.inl j) : ℚ) = 0 := by
    rw [← Int.cast_sum, hout, Int.cast_zero]
  have hkey := sum_Iio_finRotate (fun j => (z (Sum.inl j) : ℚ)) ha
  refine ⟨Sum.elim (fun q => ∑ j ∈ Finset.Iic q, (z (Sum.inl j) : ℚ))
    (fun y => ∑ j ∈ Finset.Iio y.2, (z (Sum.inl j) : ℚ)), ?_, ?_⟩
  · rintro (q | ⟨i, p⟩)
    · exact hkey q
    · have h := hkey ((finRotate k).symm p)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
  · rintro (q | ⟨i, p⟩)
    · change (z (Sum.inl q) : ℚ) = ∑ j ∈ Finset.Iic q, (z (Sum.inl j) : ℚ) -
        ∑ j ∈ Finset.Iio q, (z (Sum.inl j) : ℚ)
      rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
      ring
    · have h1 : z (Sum.inr ⟨i, p⟩) = -z (Sum.inl p) := by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hz (Sum.inl p)
      change (z (Sum.inr ⟨i, p⟩) : ℚ) = ∑ j ∈ Finset.Iio p, (z (Sum.inl j) : ℚ) -
        ∑ j ∈ Finset.Iic p, (z (Sum.inl j) : ℚ)
      rw [h1, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
      push_cast
      ring

end ArcDiagram

end BarNatan
