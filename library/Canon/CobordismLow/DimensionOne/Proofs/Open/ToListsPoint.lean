import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToLists
import Canon.CobordismLow.DimensionOne.Proofs.Point

/-!
# The lists of the point

The segment over the unit interval crosses the centre once, at the origin, upwards: the point
goes to the family of one positive crossing of the name of the positive point of the pairing.

## Main results

* `CobordismLow.DimensionOne.crossingFamily_point`: the family of the point.
* `CobordismLow.DimensionOne.toListBord_openPoint`: the value of the map to lists at the point.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne

/-- The only named crossing of a framed segment is the origin, in the direction of its framing. -/
theorem isCrossing_point_iff_of_isPositive {a : SimplexCategory}
    (s : Canon.TopologicalSimplex a.len) (φ : Framing (BordismFamily.point 1 a.len).total)
    {b : Bool} (hb : ∀ q, isPositive φ q = b) {p : Lists.Pt 0} :
    IsCrossing (BordismFamily.point 1 a.len) φ s p ↔ p = ((0, b), Lists.posName) := by
  constructor
  · intro h
    have hx := (Set.ext_iff.1 BordismFamily.total_point _).1 h.mem.1
    exact Prod.ext (Prod.ext (Fin.eq_zero p.1.1) (h.2.trans (hb _))) hx.1
  · rintro rfl
    refine ⟨(Set.ext_iff.1 BordismFamily.total_point _).2 ⟨rfl, fun i => ?_⟩, (hb _).symm⟩
    simp only [crossingPos, BordismFamily.point, unitGrid, IntervalFamily.midTime]
    norm_num

/-- The family of a framed segment is one crossing in the direction of its framing. -/
theorem crossingFamily_point_of_isPositive {a : SimplexCategory}
    (h : HasNoCompactPiece (BordismFamily.point 1 a.len))
    (φ : Framing (BordismFamily.point 1 a.len).total) {b : Bool} (hb : ∀ q, isPositive φ q = b)
    (s : Canon.TopologicalSimplex a.len) :
    crossingFamily h φ s = Lists.singlePoint b Lists.posName := by
  refine Lists.Family.ext (funext fun (β : Fin 1) => Finset.ext fun (l : List (Lists.Pt 0)) => ?_)
  have key : ∀ p, p ∈ crossingPts _ φ s ↔ p = ((0, b), Lists.posName) := fun p =>
    (mem_crossingPts _ _ _).trans (isCrossing_point_iff_of_isPositive s φ hb)
  have hirr := (HasNoCompactPiece.isPrecedence (φ := φ) (s := s) h).irrefl
  rw [mem_lists_crossingFamily]
  simp only [Lists.singlePoint, Lists.Family.ofVec_lists, Finset.mem_singleton,
      Fin.fin_one_eq_zero β,
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨hne, hP, hpw, -⟩, -⟩
    match l, hne, hP, hpw with
    | [], hne, _, _ => exact absurd rfl hne
    | [x], _, hP, _ => rw [(key x).1 (hP x (List.mem_singleton_self x))]
    | x :: y :: w, _, hP, hpw =>
      have e : x = y := ((key x).1 (hP x (by simp))).trans ((key y).1 (hP y (by simp))).symm
      exact absurd (e ▸ (List.pairwise_cons.1 hpw).1 y (by simp)) (hirr y)
  · rintro rfl
    refine ⟨⟨by simp, fun p hp => ?_, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩,
      fun p hp => ?_⟩
    · exact (key p).2 (List.mem_singleton.1 hp)
    · refine List.mem_singleton.2 ((key q).1 ((mem_crossingPts _ _ _).2 ?_))
      exact hq.elim (fun e => e.2.1) fun e => e.1
    · have hc : IsCrossing _ φ s p :=
        (isCrossing_point_iff_of_isPositive s φ hb).2 (List.mem_singleton.1 hp)
      rw [hc.crossingLab_eq]
      exact congrArg some (Fin.fin_one_eq_zero _)

/-- The standard framing of the segment points upwards. -/
theorem isPositive_standard {a : SimplexCategory} (q : (BordismFamily.point 1 a.len).total) :
    isPositive (Framing.standard 1 a) q = true := by
  simp [isPositive, Framing.standard]

/-- The only named crossing of the segment is the origin, upwards. -/
theorem isCrossing_point_iff {a : SimplexCategory} (s : Canon.TopologicalSimplex a.len)
    {p : Lists.Pt 0} :
    IsCrossing (BordismFamily.point 1 a.len) (Framing.standard 1 a) s p ↔
      p = ((0, true), Lists.posName) :=
  isCrossing_point_iff_of_isPositive s _ isPositive_standard

/-- The family of the point is one positive crossing. -/
theorem crossingFamily_point {a : SimplexCategory}
    (h : HasNoCompactPiece (BordismFamily.point 1 a.len)) (s : Canon.TopologicalSimplex a.len) :
    crossingFamily h (Framing.standard 1 a) s = Lists.singlePoint true Lists.posName :=
  crossingFamily_point_of_isPositive h _ isPositive_standard s

/-- The map to lists takes the point to one positive crossing. -/
theorem toListBord_openPoint :
    (toListBord.app (Index.mk 1 0)).app (op ⦋0⦌) openPoint =
      Lists.familyVertex (Lists.singlePoint true Lists.posName) :=
  ComposableArrows.ext₀ (crossingFamily_point (a := ⦋0⦌) (hasNoCompactPiece_point 0) _)

/-- The positive point of the pairing and the point have the same component of lists. -/
theorem π₀_mk_baseToList_positive :
    SSet.π₀.mk ((baseToList.app (Index.mk 1 0)).app (op ⦋0⦌) dualBase.positive) =
      SSet.π₀.mk ((toListBord.app (Index.mk 1 0)).app (op ⦋0⦌) openPoint) :=
  congrArg SSet.π₀.mk (baseToList_positive.trans toListBord_openPoint.symm)

end CobordismLow.DimensionOne
