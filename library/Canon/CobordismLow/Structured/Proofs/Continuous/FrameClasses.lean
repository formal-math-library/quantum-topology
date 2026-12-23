import Canon.Bordism.Higher.FrameRestriction
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison

/-!
# Classes of framed tuples along frames

A simplex of orthonormal frames turns a tuple of framed bordisms into one of bordisms with a
structure.  At a point over a parameter its class is that of the frame at the parameter and the
vectors of the framing at the point.

## Main results

* `CobordismLow.classAt_frame`
-/

open Set Bundle Canon.Bordism HigherBord

namespace CobordismLow

variable {n m l : ℕ} {k : Fin n → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The points of a tuple with the structure of a simplex of frames are those of the tuple. -/
theorem mem_total_of_frame (β : C(ExtSimplex l, OrthonormalFrameB n E)) (p : FramedTuple n m k l)
    (q : (p.frame β).forget.toFamily.total) : q.1 ∈ p.forget.toFamily.total :=
  StableStrTuple.forget_frame β p ▸ q.2

/-- The frame at the parameter and the vectors of the framing represent the class. -/
theorem isRepAt_frame (β : C(ExtSimplex l, OrthonormalFrameB n E)) (p : FramedTuple n m k l)
    (q : p.forget.toFamily.total) :
    IsRepAt (p.frame β) q.1 (β q.1.2, p.vec q) := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex γ
  obtain ⟨x, hx⟩ := p.exists_point hM hγ
  refine ⟨γ, fun c ↦ ⟨((FramedTuple.pointInf q.1, ∑ j, c j • p.vec q j),
    ⟨PUnit.unit, WithLp.toLp 2 c⟩), ?_, ?_⟩⟩
  · rw [← hG, σ.mem_graphInf_iff_sum_frame]
    exact ⟨x, hx, by rw [p.vec_eq hG x hx]⟩
  · exact Prod.ext rfl (frameTotal_eq_sum (⇑β) _)

/-- The class along a simplex of frames is that of the frame at the parameter and the vectors of
the framing. -/
theorem classAt_frame [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (β : C(ExtSimplex l, OrthonormalFrameB n E)) (p : FramedTuple n m k l)
    (q : (p.frame β).forget.toFamily.total) :
    classAt (p.frame β) q =
      Quotient.mk _ (β q.1.2, p.vec ⟨q.1, mem_total_of_frame β p q⟩) :=
  classAt_eq_of_isRepAt q (isRepAt_frame β p ⟨q.1, mem_total_of_frame β p q⟩)

end CobordismLow
