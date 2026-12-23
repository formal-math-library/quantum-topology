import Canon.Bridge.Proofs.BarNatan.StepData

/-!
# The places at the two ends and on the two sides of a band

The edges and free circles at the ends of the band of a saddle are those that the saddle changes;
the other free circles correspond one by one to the free circles after it that are on no side of
the band.

## Main results

* `Canon.LinkDiagram.SaddleBand.exists_point_of_not_isEndPlace`,
  `Canon.LinkDiagram.SaddleBand.exists_of_not_isSidePlace`;
* `Canon.LinkDiagram.OnEdge.eq_or_eq`.
-/

noncomputable section

namespace Canon.LinkDiagram

/-- Two slots on one edge are equal or its two ends. -/
theorem OnEdge.eq_or_eq {D : LinkDiagram} {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    {y y' : Fin D.numCrossings × Fin 4} (h : D.OnEdge p y) (h' : D.OnEdge p y') :
    y' = y ∨ y' = D.edge y := by
  obtain ⟨z, rfl, rfl | rfl⟩ := h <;> obtain ⟨z', e, rfl | rfl⟩ := h' <;>
    obtain rfl := Sum.inl_injective e <;> simp [D.edge_edge]

namespace SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- The edge or free circle at a marked point is at an end of the band. -/
def IsEndPlace : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → Prop
  | .inl x => D.OnEdge b.ends.1 x ∨ D.OnEdge b.ends.2 x
  | .inr k => b.ends.1 = .inr k ∨ b.ends.2 = .inr k

/-- The edge or free circle at a marked point after the saddle is on a side of the band. -/
def IsSidePlace : (Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles → Prop
  | .inl x => (D.saddle b).OnEdge b.newEnds.1 x ∨ (D.saddle b).OnEdge b.newEnds.2 x
  | .inr l => b.newEnds.1 = .inr l ∨ b.newEnds.2 = .inr l

/-- A free circle away from the band stays a free circle away from it. -/
theorem exists_point_of_not_isEndPlace {k : Fin D.numFreeCircles}
    (h : ¬ b.IsEndPlace (.inr k)) :
    ∃ l, b.point (.inr k) = .inr l ∧ ¬ b.IsSidePlace (.inr l) := by
  cases b with
  | betweenEdges x u hx hu ne inFace => exact ⟨k, rfl, by simp [IsSidePlace, newEnds]⟩
  | edgeCircle x i =>
    have hk : k ≠ i := fun e => h (.inr (congrArg Sum.inr e.symm))
    exact ⟨skipEquiv i ⟨k, hk⟩, by simp [point, hk], by simp [IsSidePlace, newEnds]⟩
  | onEdge x =>
    refine ⟨k.castSucc, rfl, ?_⟩
    rintro (e | e)
    · exact Sum.inl_ne_inr e
    · exact (Fin.castSucc_lt_last k).ne' (Sum.inr_injective e)
  | betweenCircles i j ne =>
    have hi : k ≠ i := fun e => h (.inl (congrArg Sum.inr e.symm))
    have hj : k ≠ j := fun e => h (.inr (congrArg Sum.inr e.symm))
    refine ⟨skipEquiv j ⟨k, hj⟩, by simp [point, hj], ?_⟩
    rintro (e | e) <;>
      exact hi.symm (congrArg Subtype.val ((skipEquiv j).injective (Sum.inr_injective e)))
  | onCircle i =>
    have hi : k ≠ i := fun e => h (.inl (congrArg Sum.inr e.symm))
    refine ⟨k.castSucc, rfl, ?_⟩
    rintro (e | e)
    · exact hi.symm (Fin.castSucc_injective _ (Sum.inr_injective e))
    · exact (Fin.castSucc_lt_last k).ne' (Sum.inr_injective e)

/-- A free circle after the saddle away from the band was one before it. -/
theorem exists_of_not_isSidePlace {l : Fin b.numFreeCircles} (h : ¬ b.IsSidePlace (.inr l)) :
    ∃ k, ¬ b.IsEndPlace (.inr k) ∧ b.point (.inr k) = .inr l := by
  cases b with
  | betweenEdges x u hx hu ne inFace => exact ⟨l, by simp [IsEndPlace, ends], rfl⟩
  | edgeCircle x i =>
    refine ⟨((skipEquiv i).symm l).1, ?_, ?_⟩
    · simp [IsEndPlace, ends, Ne.symm ((skipEquiv i).symm l).2]
    · simp only [point, Sum.elim_inr, dif_neg ((skipEquiv i).symm l).2]
      exact congrArg Sum.inr ((skipEquiv i).apply_symm_apply l)
  | onEdge x =>
    refine ⟨l.castPred fun e => h (.inr (congrArg Sum.inr e.symm)), by simp [IsEndPlace, ends], ?_⟩
    exact congrArg Sum.inr (Fin.castSucc_castPred _ _)
  | betweenCircles i j ne =>
    have hk : ((skipEquiv j).symm l).1 ≠ i := fun e => h (.inl (congrArg Sum.inr ?_))
    · refine ⟨((skipEquiv j).symm l).1, ?_, ?_⟩
      · simp [IsEndPlace, ends, Ne.symm hk, Ne.symm ((skipEquiv j).symm l).2]
      · simp only [point, Sum.map_inr]
        exact congrArg Sum.inr
          ((dif_neg ((skipEquiv j).symm l).2).trans ((skipEquiv j).apply_symm_apply l))
    · rw [← Equiv.apply_symm_apply (skipEquiv j) l]
      exact congrArg (skipEquiv j) (Subtype.ext e.symm)
  | onCircle i =>
    have hl : l ≠ Fin.last _ := fun e => h (.inr (congrArg Sum.inr e.symm))
    refine ⟨l.castPred hl, ?_, congrArg Sum.inr (Fin.castSucc_castPred _ hl)⟩
    simp only [IsEndPlace, ends, Sum.inr.injEq, or_self]
    exact fun e => h (.inl (congrArg Sum.inr
      ((congrArg Fin.castSucc e).trans (Fin.castSucc_castPred _ hl))))

end SaddleBand

end Canon.LinkDiagram

end
