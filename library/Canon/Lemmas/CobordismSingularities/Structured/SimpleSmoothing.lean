import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.CobordismSingularities.Structured.SimpleData

/-!
# Smoothings over an empty link

## Main results

* `CobordismSingularities.SimpleData.isSmoothing_emptyDatum_iff`: the empty smoothing alone.
* `CobordismSingularities.SimpleData.exists_smoothFrame`: every frame has one.
* `CobordismSingularities.SimpleData.smoothFrames_emptyDatum_subsingleton`: one in dimension one.
-/

namespace CobordismSingularities.SimpleData

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

variable {n l : ℕ}

/-- Over empty links a smoothing is the empty one, and it is one along every family of frames. -/
theorem isSmoothing_emptyDatum_iff (n l : ℕ)
    (β : C(ExtSimplex l, (emptyDatum n).TopFrame)) (S : SmoothingGraph 0 l) :
    (emptyDatum n).IsSmoothing β S ↔ S = fun _ => ∅ := by
  have hD : ∀ j, (emptyDatum n).smoothingDomain β j = ∅ := fun j =>
    Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨w, hw, -⟩ := hp
      exact hw.elim
  constructor
  · intro h
    funext j
    obtain ⟨σ, hS, -⟩ := h.1 j
    rw [hS, hD, Set.image_empty]
  · rintro rfl
    refine ⟨fun j => ⟨fun _ => (0 : PointVector), by rw [hD, Set.image_empty],
      continuousOn_const,
      by rw [hD]; exact Set.injOn_empty _, fun p hp => ((hD j).subset hp).elim, fun s₀ =>
        ⟨Set.univ, isOpen_univ, trivial, 0, 0, fun _ _ => 0,
          isSmoothFamily_origin _ 0 0,
          fun p hp => ((hD j).subset hp).elim⟩⟩, ?_⟩
    refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    have e : ∀ α, ((emptyDatum n).smoothedCylinder α
        ((fun _ => ∅) : SmoothingGraph 0 l) 0 : Set _) = ∅ :=
      fun α => Set.eq_empty_of_forall_notMem fun z ⟨_, _, _, hz, _⟩ => hz.elim
    simp only [e]
    exact isBundleStratum_empty _

/-- There are smoothed frames over every frame. -/
theorem exists_smoothFrame (n : ℕ) (a : (emptyDatum n).TopFrame) :
    ∃ p : (emptyDatum n).smoothFrames _⦋0⦌, ∀ s, p.1.1 s = a :=
  ⟨⟨(ContinuousMap.const _ a, fun _ => ∅), (isSmoothing_emptyDatum_iff n _ _ _).2 rfl⟩,
    fun _ => rfl⟩

/-- In dimension one there is one smoothed frame over the empty link, in every degree. -/
theorem smoothFrames_emptyDatum_subsingleton {c : SimplexCategoryᵒᵖ}
    (p q : (emptyDatum 0).smoothFrames.obj c) : p = q := by
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
  · generalize p.1.1 s = a
    generalize q.1.1 s = b
    obtain ⟨x, u⟩ := a
    obtain ⟨y, v⟩ := b
    cases x
    cases y
    exact congrArg (TotalSpace.mk PUnit.unit)
      (DFunLike.ext u v fun i => absurd i.isLt (by omega))
  · exact ((isSmoothing_emptyDatum_iff 0 _ _ _).1 p.2).trans
      ((isSmoothing_emptyDatum_iff 0 _ _ _).1 q.2).symm

end CobordismSingularities.SimpleData
