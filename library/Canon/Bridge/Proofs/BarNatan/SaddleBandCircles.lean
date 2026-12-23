/-
The free circles after a saddle move.
-/
import Canon.Other.Proofs.Knot.Diagram.MorseMove

/-!
# Free circles after a saddle

A saddle keeps the slots and the free circles away from its band, and every other free circle
after it is a side of the band.

## Main results

* `Canon.LinkDiagram.SaddleBand.exists_point_or_newEnds`: the cases;
* `Canon.LinkDiagram.SaddleBand.point_injOn`, `point_ne_newEnds`: they exclude one another.
-/

namespace Canon.LinkDiagram.SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- The slots are kept. -/
theorem point_inl (x : Fin D.numCrossings × Fin 4) : b.point (.inl x) = .inl x := by
  cases b <;> rfl

/-- A free circle at an end goes to the first side. -/
theorem point_of_ends {k : Fin D.numFreeCircles} (hk : b.ends.1 = .inr k ∨ b.ends.2 = .inr k) :
    b.point (.inr k) = b.newEnds.1 := by
  cases b with
  | betweenEdges x u hx hu ne inFace => simp [ends] at hk
  | onEdge x => simp [ends] at hk
  | edgeCircle x i =>
    obtain rfl : i = k := by simpa [ends] using hk
    simp [point, newEnds]
  | betweenCircles i j ne =>
    rcases hk with hk | hk <;> simp only [ends, Sum.inr.injEq] at hk <;> subst hk <;>
      simp [point, newEnds, ne]
  | onCircle i =>
    obtain rfl : i = k := by simpa [ends] using hk
    rfl

/-- A free circle away from the band stays a free circle, and no side of the band. -/
theorem point_ne_newEnds {k : Fin D.numFreeCircles}
    (hk : b.ends.1 ≠ .inr k ∧ b.ends.2 ≠ .inr k) :
    ∃ q, b.point (.inr k) = .inr q ∧ b.newEnds.1 ≠ .inr q ∧ b.newEnds.2 ≠ .inr q := by
  cases b with
  | betweenEdges x u hx hu ne inFace => exact ⟨k, rfl, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  | onEdge x =>
    exact ⟨k.castSucc, rfl, Sum.inl_ne_inr,
      fun h => (Fin.castSucc_lt_last k).ne' (Sum.inr_injective h)⟩
  | edgeCircle x i =>
    have hne : k ≠ i := fun h => hk.2 (congrArg Sum.inr h.symm)
    exact ⟨skipEquiv i ⟨k, hne⟩, by simp [point, hne], Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  | betweenCircles i j ne =>
    have hj : k ≠ j := fun h => hk.2 (congrArg Sum.inr h.symm)
    have hi : (⟨i, ne⟩ : {l // l ≠ j}) ≠ ⟨k, hj⟩ := fun h =>
      hk.1 (congrArg (fun l : {l // l ≠ j} => Sum.inr l.1) h)
    exact ⟨skipEquiv j ⟨k, hj⟩, by simp [point, hj],
      fun h => hi ((skipEquiv j).injective (Sum.inr_injective h)),
      fun h => hi ((skipEquiv j).injective (Sum.inr_injective h))⟩
  | onCircle i =>
    exact ⟨k.castSucc, rfl,
      fun h => hk.1 (congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr_injective h))),
      fun h => (Fin.castSucc_lt_last k).ne' (Sum.inr_injective h)⟩

/-- Different free circles away from the band stay different. -/
theorem point_injOn {k k' : Fin D.numFreeCircles}
    (hk : b.ends.1 ≠ .inr k ∧ b.ends.2 ≠ .inr k) (hk' : b.ends.1 ≠ .inr k' ∧ b.ends.2 ≠ .inr k')
    (h : b.point (.inr k) = b.point (.inr k')) : k = k' := by
  cases b with
  | betweenEdges x u hx hu ne inFace => exact Sum.inr_injective h
  | onEdge x => exact Fin.castSucc_injective _ (Sum.inr_injective h)
  | edgeCircle x i =>
    have hne : k ≠ i := fun h => hk.2 (congrArg Sum.inr h.symm)
    have hne' : k' ≠ i := fun h => hk'.2 (congrArg Sum.inr h.symm)
    simp only [point, Sum.elim_inr, dif_neg hne, dif_neg hne'] at h
    exact congrArg Subtype.val ((skipEquiv i).injective (Sum.inr_injective h))
  | betweenCircles i j ne =>
    have hne : k ≠ j := fun h => hk.2 (congrArg Sum.inr h.symm)
    have hne' : k' ≠ j := fun h => hk'.2 (congrArg Sum.inr h.symm)
    have h' := ((dif_neg hne).symm.trans (Sum.inr_injective h)).trans (dif_neg hne')
    exact congrArg Subtype.val ((skipEquiv j).injective h')
  | onCircle i => exact Fin.castSucc_injective _ (Sum.inr_injective h)

/-- Every free circle after the saddle is kept or is a side of the band. -/
theorem exists_point_or_newEnds (q : Fin b.numFreeCircles) :
    (∃ k, (b.ends.1 ≠ .inr k ∧ b.ends.2 ≠ .inr k) ∧ b.point (.inr k) = .inr q) ∨
      b.newEnds.1 = .inr q ∨ b.newEnds.2 = .inr q := by
  cases b with
  | betweenEdges x u hx hu ne inFace => exact .inl ⟨q, ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩, rfl⟩
  | onEdge x =>
    refine Fin.lastCases ?_ (fun k => ?_) q
    · exact .inr (.inr rfl)
    · exact .inl ⟨k, ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩, rfl⟩
  | edgeCircle x i =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := (skipEquiv i).surjective q
    exact .inl ⟨k, ⟨Sum.inl_ne_inr, fun h => hk (Sum.inr_injective h).symm⟩, by simp [point, hk]⟩
  | betweenCircles i j ne =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := (skipEquiv j).surjective q
    by_cases hi : k = i
    · subst hi
      exact .inr (.inl rfl)
    · exact .inl ⟨k, ⟨fun h => hi (Sum.inr_injective h).symm,
        fun h => hk (Sum.inr_injective h).symm⟩, by simp [point, hk]⟩
  | onCircle i =>
    refine Fin.lastCases ?_ (fun k => ?_) q
    · exact .inr (.inr rfl)
    · by_cases hi : k = i
      · subst hi
        exact .inr (.inl rfl)
      · exact .inl ⟨k, ⟨fun h => hi (Sum.inr_injective h).symm,
          fun h => hi (Sum.inr_injective h).symm⟩, rfl⟩

end Canon.LinkDiagram.SaddleBand
