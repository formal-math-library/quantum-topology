import Canon.Lemmas.CobordismLow.Reflect
import Canon.Lemmas.CobordismLow.Transfer.DisjUnion
import Canon.Lemmas.CobordismLow.Zigzag.Axes

/-!
# The ends of the elbow and of its reflection

* `CobordismLow.positive_disjUnion_negative_eq`: the elbow starts at a positive and a negative
  point side by side.
* `CobordismLow.negative_disjUnion_positive_eq`: its reflection ends at a negative and a positive
  one.
-/

noncomputable section

namespace CobordismLow

open FramedPoints Models

/-- A positive and a negative point side by side are the source of the elbow. -/
theorem positive_disjUnion_negative_eq : positive.disjUnion negative = elbowSource := by
  have hc : ∀ x, x ∈ (positive.disjUnion negative).carrier ↔ x ∈ elbowSource.carrier := fun x ↦ by
    simp [mem_carrier_disjUnion, positive, negative, FramedPoints.singleton, elbowSource,
      pointTag_zero_zero, pointTag_one_zero, eq_comm]
  refine FramedPoints.ext (Finset.ext hc) (funext fun x ↦ ?_)
  by_cases hx : x ∈ (positive.disjUnion negative).carrier
  · have hax : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
    rcases mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      obtain rfl : u = 0 := Finset.mem_singleton.1 hu
    · rw [frame_disjUnion_pointTag_zero, pointTag_zero_zero]
      simp [positive, FramedPoints.singleton, elbowSource]
    · rw [frame_disjUnion_pointTag_one, pointTag_one_zero]
      simp [negative, FramedPoints.singleton, elbowSource, hax]
  · rw [(positive.disjUnion negative).frame_eq_zero x hx,
      elbowSource.frame_eq_zero x (mt (hc x).2 hx)]

/-- A negative and a positive point side by side are the reflected source of the elbow. -/
theorem negative_disjUnion_positive_eq :
    negative.disjUnion positive = reflectPoints elbowSource := by
  have hc : ∀ x, x ∈ (negative.disjUnion positive).carrier ↔
      x ∈ (reflectPoints elbowSource).carrier := fun x ↦ by
    simp [mem_carrier_disjUnion, positive, negative, FramedPoints.singleton, elbowSource,
      reflectPoints, pointTag_zero_zero, pointTag_one_zero, eq_comm]
  refine FramedPoints.ext (Finset.ext hc) (funext fun x ↦ ?_)
  by_cases hx : x ∈ (negative.disjUnion positive).carrier
  · have hax : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
    rcases mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      obtain rfl : u = 0 := Finset.mem_singleton.1 hu
    · rw [frame_disjUnion_pointTag_zero, pointTag_zero_zero]
      funext i
      fin_cases i <;> simp [negative, FramedPoints.singleton, elbowSource, reflectPoints]
    · rw [frame_disjUnion_pointTag_one, pointTag_one_zero]
      funext i
      fin_cases i <;> simp [positive, FramedPoints.singleton, elbowSource, reflectPoints, hax]
  · rw [(negative.disjUnion positive).frame_eq_zero x hx,
      (reflectPoints elbowSource).frame_eq_zero x (mt (hc x).2 hx)]

end CobordismLow
