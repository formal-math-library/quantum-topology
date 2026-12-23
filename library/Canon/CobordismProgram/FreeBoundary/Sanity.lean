import Canon.Bordism.Higher.ColouredPoint.Sanity
import Canon.Bordism.Higher.FramedBoundary.Sanity
import Canon.CobordismProgram.DomainWall.Sanity
import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismProgram.UnitSourceArrows.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.TrivialTheory
import Canon.Lemmas.CobordismProgram.DomainWall.Sides

/-!
# Tests for the framed half-interval and evaluation at it

The bordisms with free boundary.

* Along the free boundary the last coordinate of the framing vanishes exactly on the vectors
  tangent to it and is positive exactly on those that point inward.
* Over `⟨0⟩` there is only the empty tuple over given intervals.
* Non-example: the half of the framed circle, an arc with both ends free, is not among them.

The half-interval.

* It has the intervals `[0, 1/4] ≤ [3/4, 1]` in the direction `0` and `[0, 1]` in the others, and
  consists of the part `1/2 ≤ t_0` of the cube at the height `t_0 - 1/2`.
* Its frame sends the direction `0` to the last basis vector and the direction `j + 1` to the
  `j`-th, also as carried by its tangent vectors; in dimension one this is the standard frame.
* Its source is empty and its target is the whole cube, with empty free boundary; its free end is
  the slice `t_0 = 1/2`, where the last frame vector points inward; so it is not a framed bordism
  with empty free boundary.
* It is the positive part of the interval that crosses a domain wall.
* Non-examples: the interval with the standard frame, in dimension at least two, and the interval
  from the point to the empty object with the same frame.

Evaluation.

* It lies over evaluation at the half-interval, takes the identity functor to the half-interval,
  and tells it apart from every functor that factors through the point, whose value is the empty
  bordism.
* Its unit component is the value of the functor at the empty tuple.
-/

namespace CobordismProgram.FreeBoundarySanity

open CategoryTheory Opposite Bundle Simplicial HigherCat HigherBord

variable {n : ℕ}

/-! ### The bordisms with free boundary -/

section Bordisms

variable {m : SegalGamma} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The vectors tangent to the free boundary are those with last frame coordinate `0`. -/
theorem lastCoord_eq_zero_iff (p : (((freeBoundaryBord n).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) :
    GraphInf.lastCoord z = 0 ↔ z.1.2.1 0 = 0 :=
  FramedBoundarySanity.lastCoord_eq_zero_iff p β hz h0

/-- The vectors that point inward are those with positive last frame coordinate. -/
theorem lastCoord_pos_iff (p : (((freeBoundaryBord n).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) :
    0 < GraphInf.lastCoord z ↔ 0 < z.1.2.1 0 :=
  FramedBoundarySanity.lastCoord_pos_iff p β hz h0

end Bordisms

/-- Over `⟨0⟩` two objects with the same intervals agree: both are the empty tuple. -/
theorem eq_of_intervals_eq (p q : ((freeBoundaryBord n).obj (0 : ℕ)).Obj)
    (h : p.1.1.1 = q.1.1.1) : p = q :=
  Subtype.ext (Subtype.ext (Prod.ext h (funext fun β => Fin.elim0 β)))

/-- **Non-example.** The right half of the framed circle, with both ends free, is not a framed
bordism with free boundary. -/
theorem not_exists_arc :
    ¬ ∃ p : (((freeBoundaryBord 0).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      p.1.1.2 0 = PBordStrGamma.circle.1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} :=
  FramedBoundarySanity.not_exists_half_circle

/-! ### The half-interval -/

/-- In the direction `0` the half-interval has the two intervals `[0, 1/4]` and `[3/4, 1]`. -/
theorem intervals_zero : (halfInterval n).1.1.1 0 = cupIntervals := rfl

/-- In the other directions it has the interval `[0, 1]`. -/
theorem intervals_succ (i : Fin n) :
    (halfInterval n).1.1.1 i.succ = IntSimplex.unitFamily 0 0 := rfl

/-- The frame sends the direction of the interval to the last basis vector. -/
theorem frame_zero : halfIntervalFrame n 0 = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  rw [show (finRotate (n + 1)).symm 0 = Fin.last n from
    (Equiv.symm_apply_eq _).2 finRotate_last.symm]

/-- The frame sends the direction `j + 1` to the `j`-th basis vector. -/
theorem frame_succ (j : Fin n) :
    halfIntervalFrame n j.succ = EuclideanSpace.single j.castSucc (1 : ℝ) := by
  rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  congr 1
  rw [Equiv.symm_apply_eq, finRotate_apply]
  exact Fin.ext (by rw [Fin.val_succ, Fin.val_add_one_of_lt (Fin.castSucc_lt_last j),
    Fin.val_castSucc])

/-- In dimension one the frame is the standard one. -/
theorem frame_dimension_one : halfIntervalFrame 0 = EuclideanSpace.basisFun (Fin 1) ℝ := by
  refine DFunLike.ext _ _ fun i => ?_
  rw [Fin.fin_one_eq_zero i, frame_zero, EuclideanSpace.basisFun_apply]
  rfl

/-- The triples of the half-interval: a point of the cube with `1/2 ≤ t_0` at the height
`t_0 - 1/2`, a vector `u` lifted with height `u_0`, and its image under the frame. -/
theorem mem_iff
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    z ∈ (halfInterval n).1.1.2 0 ↔
      ∃ (y : Total 1 (n + 1) 0) (u : Fin (n + 1) → ℝ),
        (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧ y.1 0 = y.2.1 0 - 1 / 2 ∧ 1 / 2 ≤ y.2.1 0 ∧
        z = ((y.toInf, (extendZero 1 (fun _ => u 0), u)),
          ⟨PUnit.unit, ∑ i, u i • halfIntervalFrame n i⟩) :=
  ColouredPointSanity.mem_iff (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n) z

/-- The source is the empty manifold. -/
theorem source_empty :
    ((sourceMap ((freeBoundaryBord n).obj (1 : ℕ))).app (op ⦋0⦌) (halfInterval n)).1.1.2 0 = ∅ := by
  rw [sourceMap_halfInterval]
  exact Set.eq_empty_of_forall_notMem fun z hz =>
    Fin.elim0 (Set.mem_iUnion.1 hz).choose

/-- The end of the half-interval at large height. -/
noncomputable def targetEnd (n : ℕ) : ((freeBoundaryBord n).obj (1 : ℕ)).Obj :=
  (((freeBoundaryBord n).obj (1 : ℕ)).map
    (show zeroIndex (n + 1) ⟶ arrowIndex n from
      fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)).op).app (op ⦋0⦌) (halfInterval n)

/-- The box of the target is the part `3/4 < t_0` of the cube. -/
theorem targetEnd_box_iff (t : Fin (n + 1) → ℝ) (s : ExtSimplex 0) :
    (t, s) ∈ boxFamily (targetEnd n).1.1.1 ↔
      (∀ i, 0 < t i ∧ t i < 1) ∧ 3 / 4 < t 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, (h 0).1⟩
    cases i using Fin.cases with
    | zero => exact ⟨lt_trans (show (0 : ℝ) < 3 / 4 by norm_num) (h 0).1, (h 0).2⟩
    | succ j => exact h j.succ
  · rintro ⟨h1, h2⟩ i
    cases i using Fin.cases with
    | zero => exact ⟨h2, (h1 0).2⟩
    | succ j => exact h1 j.succ

/-- The target is the whole cube over the second interval: every point of it is there, with
every tangent vector and its image under the frame. -/
theorem targetEnd_mem (y : Total 1 (n + 1) 0) (u : Fin (n + 1) → ℝ)
    (h1 : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) (h2 : 3 / 4 < y.2.1 0)
    (h3 : y.1 0 = y.2.1 0 - 1 / 2) :
    ((y.toInf, (extendZero 1 (fun _ => u 0), u)),
      (⟨PUnit.unit, ∑ i, u i • halfIntervalFrame n i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))))) ∈ (targetEnd n).1.1.2 0 :=
  ⟨(mem_iff _).2 ⟨y, u, h1, h3, by linarith, rfl⟩,
    (targetEnd_box_iff _ _).2 ⟨h1, h2⟩⟩

/-- The target has empty free boundary. -/
theorem targetEnd_colouredBoundary :
    StableBdryTuple.colouredBoundary (targetEnd n).1 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨⟨hz1, hz2⟩, h0⟩
  obtain ⟨y, u, -, h2, -, rfl⟩ := (mem_iff z).1 hz1
  have h : 3 / 4 < y.2.1 0 := ((targetEnd_box_iff _ _).1 hz2).2
  have h0' : y.1 0 = 0 := (extendZero_one_zero y.1).symm.trans h0
  linarith

/-- The target is not the empty object: forgetting its manifold changes it. -/
theorem targetEnd_ne_empty :
    NUpleSimplicialSpace.objMap ((freeBoundaryBord n).map (SegalGamma.unitHom (1 : ℕ)))
        (NUpleSimplicialSpace.objMap ((freeBoundaryBord n).map (SegalGamma.ofFun (m' := 0) ![0]))
          (targetEnd n)) ≠ targetEnd n := by
  intro h
  let y : Total 1 (n + 1) 0 := (fun _ => 7 / 8 - 1 / 2, fun _ => 7 / 8, ExtSimplex.vertex 0)
  have h1 : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := fun i => ⟨by norm_num [y], by norm_num [y]⟩
  have hz := targetEnd_mem y 0 h1 (by norm_num [y]) (by norm_num [y])
  rw [← h] at hz
  exact Fin.elim0 (Set.mem_iUnion.1 hz).choose

/-- The free end is the slice `t_0 = 1/2` in the hyperplane. -/
theorem freeEnd_support :
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (StableBdryTuple.colouredBoundary (halfInterval n).1 0) =
      Total.toInf '' Set.ofPred (fun y : Total 1 (n + 1) 0 => (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧
        y.2.1 0 = 1 / 2 ∧ y.1 0 = 0) :=
  ColouredPointSanity.colouredBoundary_support (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n)

/-- At the free end the vector that goes to the last basis vector has height `1`: it points
inward. -/
theorem freeEnd_inward :
    ∃ z ∈ StableBdryTuple.colouredBoundary (halfInterval n).1 0,
      z.1.2.1 0 = 1 ∧ z.2 = ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟩ := by
  rw [← frame_zero]
  exact ColouredPointSanity.exists_inward (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n)

/-- The vectors that go to the first `n` basis vectors are tangent to the free boundary. -/
theorem freeEnd_tangent (j : Fin n)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hz : z ∈ (halfInterval n).1.1.2 0)
    (hv : z.2 = ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩) : z.1.2.1 0 = 0 :=
  ColouredPointSanity.tangent_of_frame_succ (X := PUnit)
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n) j hz
    (hv.trans (congrArg (TotalSpace.mk PUnit.unit) (frame_succ j).symm))

/-- The half-interval carries the frame `∂_1, …, ∂_n, ∂_0`: somewhere on it the coordinate vector
of the direction `j + 1` goes to the `j`-th basis vector. -/
theorem tangentFrame_mem (j : Fin n) :
    ∃ z ∈ (halfInterval n).1.1.2 0, z.1.2.2 = Pi.single j.succ 1 ∧
      z.2 = ⟨PUnit.unit, EuclideanSpace.single j.castSucc (1 : ℝ)⟩ := by
  let y : Total 1 (n + 1) 0 := (fun _ => 1 / 4, fun _ => 3 / 4, ExtSimplex.vertex 0)
  refine ⟨_, (mem_iff _).2 ⟨y, Pi.single j.succ 1, fun i => ⟨?_, ?_⟩, ?_, ?_, rfl⟩, rfl, ?_⟩
  · norm_num [y]
  · norm_num [y]
  · norm_num [y]
  · norm_num [y]
  · refine congrArg (TotalSpace.mk PUnit.unit) ?_
    rw [Finset.sum_eq_single j.succ (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same,
      one_smul, frame_succ]

/-- **Non-example.** The half-interval is not a framed bordism with empty free boundary. -/
theorem inclusion_ne
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) :
    (((PBordFrBdryGamma.inclusion n (n + 1)).app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) q ≠
      halfInterval n := by
  refine FramedBoundarySanity.inclusion_ne_of_mem (halfInterval n) 0 ?_ q
  obtain ⟨z, hz, -⟩ := freeEnd_inward (n := n)
  exact ⟨z, hz⟩

/-- The frame of the half-interval is that of the interval that crosses a domain wall. -/
theorem sum_frame_eq (u : Fin (n + 1) → ℝ) :
    ∑ i, u i • halfIntervalFrame n i = crossingFrame n u := by
  ext j
  show (∑ i, u i • halfIntervalFrame n i) j = u (finRotate (n + 1) j)
  have h : ∀ i, (u i • halfIntervalFrame n i) j =
      if i = finRotate (n + 1) j then u i else 0 := by
    intro i
    rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
    simp [eq_comm (a := j), sub_eq_iff_eq_add]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_ite_eq' Finset.univ (finRotate (n + 1) j) u, if_pos (Finset.mem_univ _)]

/-- The triples of the half-interval are those of the crossing over the half-space: its points at
height `0 ≤ t_0 - 1/2`, with the same tangent vectors and frame. -/
theorem mem_iff_crossing
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    z ∈ (halfInterval n).1.1.2 0 ↔
      z ∈ (PBordFrWallGamma.crossing n).1.1.2 0 ∧ 0 ≤ z.1.1.1 0 := by
  rw [mem_iff, DomainWallSanity.mem_iff]
  constructor
  · rintro ⟨y, u, hy, hv, hge, rfl⟩
    refine ⟨⟨y, u, hy, hv, by rw [sum_frame_eq]⟩, ?_⟩
    show 0 ≤ extendZero 1 y.1 0
    rw [extendZero_one_zero]
    linarith
  · rintro ⟨⟨y, u, hy, hv, rfl⟩, h0⟩
    have h0' : 0 ≤ extendZero 1 y.1 0 := h0
    rw [extendZero_one_zero] at h0'
    exact ⟨y, u, hy, hv, by linarith, by rw [sum_frame_eq]⟩

/-- The half-interval has the intervals of the crossing. -/
theorem intervals_crossing :
    (halfInterval n).1.1.1 = (PBordFrWallGamma.crossing n).1.1.1 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- The half-interval is the positive part of the interval that crosses a domain wall. -/
theorem plusPart_crossing :
    StableWallTuple.plus (PBordFrWallGamma.crossing n) = halfInterval n :=
  Subtype.ext (Subtype.ext (Prod.ext intervals_crossing.symm (funext fun β => Set.ext fun z => by
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (mem_iff_crossing z).symm)))

/-- **Non-example.** In dimension at least two the interval with one free end and the standard
frame has its first vector, not its last, pointing inward. -/
theorem standardFrame_not_mem :
    ¬ ∃ p : (((freeBoundaryBord (n + 1)).obj (1 : ℕ)).obj (op (arrowIndex (n + 1)))) _⦋0⦌,
      p.1 = PBordStrBdryGamma.colouredPoint PUnit.unit
        (EuclideanSpace.basisFun (Fin (n + 2)) ℝ) := by
  rintro ⟨p, hp⟩
  obtain ⟨z, ⟨hz, h0⟩, h1, h2⟩ := ColouredPointSanity.exists_inward
    (X := PUnit) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) PUnit.unit
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ)
  rw [← hp] at hz
  have h := (lastCoord_pos_iff p 0 hz h0).2 (h1 ▸ one_pos)
  have hl : GraphInf.lastCoord z = 0 := by
    have e : z.2.snd = EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0 := by rw [h2]
    unfold GraphInf.lastCoord
    rw [e, EuclideanSpace.basisFun_apply]
    exact Pi.single_eq_of_ne (Fin.last_pos).ne' 1
  exact h.ne' hl

/-- No bordism with free boundary has as coloured bordism the interval with the standard frame: the
free boundary constrains the framing. -/
theorem toColoured_ne_standardFrame
    (p : (((freeBoundaryBord (n + 1)).obj (1 : ℕ)).obj (op (arrowIndex (n + 1)))) _⦋0⦌) :
    freeBoundaryBord.toColoured p ≠
      PBordStrBdryGamma.colouredPoint PUnit.unit (EuclideanSpace.basisFun (Fin (n + 2)) ℝ) :=
  fun h => standardFrame_not_mem ⟨p, h⟩

/-- **Non-example.** The interval from the point to the empty object, `v = 1/2 - t_0`, with the
frame of the half-interval has its last vector pointing outward. -/
theorem reversed_not_mem :
    ¬ ∃ p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌,
      p.1.1 = ((halfInterval n).1.1.1, fun _ =>
        (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
          (halfInterval n).1.1.1 (-ContinuousLinearMap.proj 0) (-(1 / 2)) PUnit.unit
          (crossingFrame n)).graphInf ∩ GraphInf.halfSpace _ _ (n + 1) 0) := by
  rintro ⟨p, hp⟩
  let t : Fin (n + 1) → ℝ := fun _ => 1 / 2
  let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.proj 0
  let y : Total 1 (n + 1) 0 := (fun _ => L t - -(1 / 2), t, ExtSimplex.vertex 0)
  let w : Fin (n + 1) → ℝ := Pi.single 0 1
  have hbox : y.2 ∈ boxFamily (halfInterval n).1.1.1 := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    | succ j => exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have hy0 : extendZero 1 y.1 0 = 0 := by
    rw [extendZero_one_zero]
    show L t - -(1 / 2) = 0
    simp [L, t]
  have hz : ((y.toInf, (extendZero 1 (fun _ => L w), w)),
      (⟨PUnit.unit, crossingFrame n w⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))))) ∈ p.1.1.2 0 := by
    rw [hp]
    exact ⟨⟨⟨(y, (fun _ => L w, w)), ⟨hbox, rfl⟩,
      (mem_verticalSpace_graphBox _ _ _ ⟨hbox, rfl⟩ _).2 rfl⟩, rfl⟩, hy0.ge⟩
  have hl : (0 : ℝ) < crossingFrame n w (Fin.last n) := by
    rw [crossingFrame_last]
    show (0 : ℝ) < (Pi.single 0 1 : Fin (n + 1) → ℝ) 0
    rw [Pi.single_eq_same]
    exact one_pos
  have hs : (0 : ℝ) < extendZero 1 (fun _ : Fin 1 => L w) 0 :=
    (lastCoord_pos_iff p 0 hz hy0).1 hl
  rw [extendZero_one_zero] at hs
  simp [L, w] at hs
  have h1 : w 0 = 1 := Pi.single_eq_same _ _
  linarith

/-! ### Evaluation -/

/-- Evaluation lies over evaluation at the half-interval. -/
theorem evalHalfInterval_fst (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    evalHalfInterval n C ≫ hoPullback.fst _ _ =
      symmMonoidalFun.evalAt C (op (arrowIndex n)) (halfInterval n) :=
  unitSourceEval_fst C _ _ _

/-- A functor given by a natural transformation has as value the image of the half-interval. -/
theorem evalHalfInterval_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : freeBoundaryBord n ⟶ C) :
    (hoPullback.fst _ _).app (op ⦋0⦌)
        ((evalHalfInterval n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) (halfInterval n) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))
    (evalHalfInterval_fst C)).trans (MonoidalFunSanity.evalAt_ofNatTrans F _ _)

/-- The unit that a functor given by a natural transformation supplies for the identification is
its image of the empty tuple. -/
theorem evalHalfInterval_unit_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : freeBoundaryBord n ⟶ C) :
    (hoPullback.fst (unitMap C) (𝟙 _)).app (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌)
        ((evalHalfInterval n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))) =
      NUpleSimplicialSpace.objMap (F.app (0 : ℕ)) (halfIntervalEmptyEnd n) :=
  UnitSourceArrowsSanity.unitSourceEval_unit_ofNatTrans C F _ _ _

/-- For the identity functor this unit is the empty tuple over the intervals of the source. -/
theorem evalHalfInterval_unit_id :
    (hoPullback.fst (unitMap (freeBoundaryBord n)) (𝟙 _)).app (op ⦋0⦌)
        ((hoPullback.snd _ _).app (op ⦋0⦌) ((evalHalfInterval n (freeBoundaryBord n)).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 (freeBoundaryBord n))))) = halfIntervalEmptyEnd n :=
  evalHalfInterval_unit_ofNatTrans (𝟙 _)

/-- The identity functor has the half-interval as its value. -/
theorem evalHalfInterval_id :
    (hoPullback.fst _ _).app (op ⦋0⦌)
        ((evalHalfInterval n (freeBoundaryBord n)).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 (freeBoundaryBord n)))) = halfInterval n :=
  evalHalfInterval_ofNatTrans (𝟙 _)

/-- Evaluation at the half-interval tells the identity functor from every trivial theory that
factors through the point on the nose: such a theory sends the half-interval to an empty
bordism. -/
theorem evalHalfInterval_trivial_ne (F : pointGamma (n + 1) ⟶ freeBoundaryBord n) :
    (evalHalfInterval n (freeBoundaryBord n)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (toPointGamma (freeBoundaryBord n) ≫ F)) ≠
      (evalHalfInterval n (freeBoundaryBord n)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (freeBoundaryBord n))) := by
  intro h
  have h1 := (evalHalfInterval_ofNatTrans (toPointGamma (freeBoundaryBord n) ≫ F)).symm.trans
    ((congrArg (fun v => (hoPullback.fst _ _).app (op ⦋0⦌) v) h).trans evalHalfInterval_id)
  obtain ⟨z, ⟨hz, -⟩, -⟩ := freeEnd_inward (n := n)
  rw [← h1] at hz
  let c : ((pointGamma (n + 1)).obj (0 : ℕ)).obj (op (arrowIndex n)) _⦋0⦌ :=
    SSet.yonedaEquiv (𝟙 Δ[0])
  have h2 := congrArg (fun φ => (φ.app (op (arrowIndex n))).app (op ⦋0⦌) c)
    (F.naturality (SegalGamma.unitHom (1 : ℕ)))
  have hc : ((toPointGamma (freeBoundaryBord n)).app (1 : ℕ)).app (op (arrowIndex n)) =
      SSet.const (SSet.yonedaEquiv (𝟙 Δ[0])) := rfl
  have h3 : (((toPointGamma (freeBoundaryBord n) ≫ F).app (1 : ℕ)).app
      (op (arrowIndex n))).app (op ⦋0⦌) (halfInterval n) =
      ((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌) c :=
    congrArg (((F.app (1 : ℕ)).app (op (arrowIndex n))).app (op ⦋0⦌))
      (((congrArg (fun g => g.app (op ⦋0⦌) (halfInterval n)) hc)).trans
        (SSet.yonedaEquiv_const (X := Δ[0]) (SSet.yonedaEquiv (𝟙 Δ[0]))))
  have h4 := h3.trans h2
  rw [h4] at hz
  exact Fin.elim0 (Set.mem_iUnion.1 hz).choose

end CobordismProgram.FreeBoundarySanity
