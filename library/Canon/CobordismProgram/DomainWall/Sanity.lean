import Canon.Bordism.Higher.FramedBoundary.Sanity
import Canon.CobordismProgram.DomainWall
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.Higher.TiltedLine
import Canon.Lemmas.CobordismProgram.DomainWall.Sides

/-!
# Tests for framed bordisms with a domain wall

* On the wall the first `n` vectors of the frame are tangent to the wall and the last one points
  into the positive part; at every point of the wall some tangent vector crosses it.
* A framed bordism whose graphs have these properties is one with a domain wall; the decomposition
  is no extra datum.
* Examples: the framed bordisms on either side of the wall, and the interval that crosses it; the
  positive parts of the bordisms with a domain wall are all framed bordisms with free boundary.
* Non-examples: the interval framed towards the negative part, an interval whose frame starts
  with the direction of the interval, an interval that lies in the hyperplane, and an interval
  that crosses the wall inside a cut.
* The crossing interval goes from a point in the negative part to a point in the positive part and
  meets the wall in between; in dimension one it is the framed line `v = t - 1/2`.
* Evaluation at the crossing takes a natural transformation to its value there, and the identity
  functor to the crossing itself, an arrow with two different ends.
-/

namespace CobordismProgram.DomainWallSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat HigherBord

/-! ### The wall -/

section Simplices

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- A tangent vector at the wall is tangent to it exactly when its image under the framing has
last coordinate `0`. -/
theorem lastCoord_eq_zero_iff (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ ((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.2 β)
    (h0 : z.1.1.1 0 = 0) :
    GraphInf.lastCoord z = 0 ↔ z.1.2.1 0 = 0 := by
  rw [← sign_eq_zero_iff, (p.2 β).2 z hz h0, sign_eq_zero_iff]

/-- A tangent vector at the wall points into the positive part exactly when its image under the
framing has a positive last coordinate. -/
theorem lastCoord_pos_iff (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ ((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.2 β)
    (h0 : z.1.1.1 0 = 0) :
    0 < GraphInf.lastCoord z ↔ 0 < z.1.2.1 0 := by
  rw [← sign_eq_one_iff, (p.2 β).2 z hz h0, sign_eq_one_iff]

/-- The first `n` vectors of the frame are tangent to the wall. -/
theorem eq_zero_of_frame_castSucc (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) (j : Fin n)
    (hv : (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) =
      EuclideanSpace.single j.castSucc (1 : ℝ)) : z.1.2.1 0 = 0 := by
  refine (lastCoord_eq_zero_iff p β hz h0).1 ?_
  show (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n) = 0
  rw [hv]
  simp [(Fin.castSucc_lt_last j).ne']

/-- The last vector of the frame points from the negative into the positive part. -/
theorem pos_of_frame_last (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0)
    (hv : (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) =
      EuclideanSpace.single (Fin.last n) (1 : ℝ)) : 0 < z.1.2.1 0 := by
  refine (lastCoord_pos_iff p β hz h0).1 ?_
  show 0 < (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n)
  rw [hv]
  simp

/-- At every point of the wall some tangent vector of the bordism leaves the wall. -/
theorem exists_crossing_vector (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) :
    ∃ z' ∈ p.1.1.2 β, z'.1.1 = z.1.1 ∧ GraphInf.lastCoord z' ≠ 0 := by
  obtain ⟨z', hz', hpt, hne⟩ := (p.2 β).1.1 z hz h0
  refine ⟨z', hz', hpt, fun h => hne ?_⟩
  exact (lastCoord_eq_zero_iff p β hz' (by rw [hpt]; exact h0)).1 h

/-- Where the wall runs through a cut, the cut is crossed by the wall transversally: some vector
tangent to the cut has an image with non-zero last coordinate. -/
theorem exists_crossing_vector_cut (p : (((PBordFrWallGamma n d).obj m).obj K).obj L) (β : Fin m)
    (i : Fin d) (j : Fin ((K.unop i).len + 1))
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ ((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.2 β)
    (h0 : z.1.1.1 0 = 0)
    (h1 : (((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.1 i).a j z.1.1.2.2 ≤
      z.1.1.2.1 i)
    (h2 : z.1.1.2.1 i ≤ (((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.1 i).b j
      z.1.1.2.2) :
    ∃ z' ∈ ((((PBordFrWallGamma.forget n d).app m).app K).app L p).1.2 β,
      z'.1.1 = z.1.1 ∧ GraphInf.lastCoord z' ≠ 0 ∧
      ∀ i' : Fin d, i ≤ i' → z'.1.2.2 i' = 0 := by
  obtain ⟨z', hz', hpt, hne, hfix⟩ := (p.2 β).1.2 i j z hz h0 h1 h2
  refine ⟨z', hz', hpt, fun h => hne ?_, hfix⟩
  exact (lastCoord_eq_zero_iff p β hz' (by rw [hpt]; exact h0)).1 h

/-- The properties suffice: a tuple of framed bordisms that has at every point of the wall a
tangent vector leaving it, inside every cut one tangent to the cut, and whose frames obey the rule
of signs along the wall, is a bordism with a domain wall, whatever lies off the wall. -/
theorem exists_forget_eq (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L)
    (hwall : ∀ β, ∀ z ∈ q.1.2 β, z.1.1.1 0 = 0 →
      ∃ z' ∈ q.1.2 β, z'.1.1 = z.1.1 ∧ GraphInf.lastCoord z' ≠ 0)
    (hcut : ∀ β (i : Fin d) (j : Fin ((K.unop i).len + 1)), ∀ z ∈ q.1.2 β, z.1.1.1 0 = 0 →
      (q.1.1 i).a j z.1.1.2.2 ≤ z.1.1.2.1 i → z.1.1.2.1 i ≤ (q.1.1 i).b j z.1.1.2.2 →
        ∃ z' ∈ q.1.2 β, z'.1.1 = z.1.1 ∧ GraphInf.lastCoord z' ≠ 0 ∧
          ∀ i' : Fin d, i ≤ i' → z'.1.2.2 i' = 0)
    (hsign : ∀ β, ∀ z ∈ q.1.2 β, z.1.1.1 0 = 0 →
      SignType.sign (GraphInf.lastCoord z) = SignType.sign (z.1.2.1 0)) :
    ∃ p, (((PBordFrWallGamma.forget n d).app m).app K).app L p = q := by
  have hne : ∀ β, ∀ z ∈ q.1.2 β, z.1.1.1 0 = 0 → GraphInf.lastCoord z ≠ 0 →
      z.1.2.1 0 ≠ 0 := fun β z hz h0 h => by
    rwa [← sign_ne_zero, ← hsign β z hz h0, sign_ne_zero]
  refine ⟨⟨q, fun β => ⟨⟨fun z hz h0 => ?_, fun i j z hz h0 h1 h2 => ?_⟩, hsign β⟩⟩, rfl⟩
  · obtain ⟨z', hz', hpt, h⟩ := hwall β z hz h0
    exact ⟨z', hz', hpt, hne β z' hz' (by rw [hpt]; exact h0) h⟩
  · obtain ⟨z', hz', hpt, h, hfix⟩ := hcut β i j z hz h0 h1 h2
    exact ⟨z', hz', hpt, hne β z' hz' (by rw [hpt]; exact h0) h, hfix⟩

/-- A bordism with a domain wall is a framed bordism with two properties: forgetting is
injective. -/
theorem forget_injective :
    Function.Injective fun p : (((PBordFrWallGamma n d).obj m).obj K).obj L =>
      (((PBordFrWallGamma.forget n d).app m).app K).app L p :=
  fun _ _ h => Subtype.ext h

/-- The framed bordisms without a point on the hyperplane are bordisms with a domain wall, the
wall being empty. -/
theorem exists_forget_eq_of_disjoint (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L)
    (h : ∀ β, Disjoint (q.1.2 β) (GraphInf.wall (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len)) :
    ∃ p, (((PBordFrWallGamma.forget n d).app m).app K).app L p = q :=
  ⟨⟨q, fun β => ⟨GraphInf.isTransverse_of_disjoint_wall _ (h β),
    fun _ hz h0 => absurd h0 (Set.disjoint_left.1 (h β) hz)⟩⟩, rfl⟩

/-- A framed bordism included on the side `0 < a` lies in the positive part and off the wall. -/
theorem sideInclusion_pos (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L) (β : Fin m)
    {a : ℝ} (ha : 0 < a)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ ((((PBordFrWallGamma.sideInclusion n d a ha.ne').app m).app K).app L q).1.1.2 β) :
    0 < z.1.1.1 0 := by
  obtain ⟨w, -, rfl⟩ := hz
  exact ha

/-- A framed bordism included on the side `a < 0` lies in the negative part and off the wall. -/
theorem sideInclusion_neg (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L) (β : Fin m)
    {a : ℝ} (ha : a < 0)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ ((((PBordFrWallGamma.sideInclusion n d a ha.ne).app m).app K).app L q).1.1.2 β) :
    z.1.1.1 0 < 0 := by
  obtain ⟨w, -, rfl⟩ := hz
  exact ha

/-- The positive part of a framed bordism on the positive side is that bordism with empty free
boundary. -/
theorem plusPart_sideInclusion_one (n d : ℕ) :
    PBordFrWallGamma.sideInclusion n d 1 one_ne_zero ≫ PBordFrWallGamma.plusPart n d =
      PBordFrBdryGamma.inclusion n d := by
  ext m K L p : 8
  refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
  funext β
  exact Set.inter_eq_left.2 (GraphInf.shift_subset_halfSpace (p.1.2 β))

/-- The positive part of a framed bordism on the negative side is empty. -/
theorem plusPart_sideInclusion_neg (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L)
    (β : Fin m) {a : ℝ} (ha : a < 0) :
    ((((PBordFrWallGamma.plusPart n d).app m).app K).app L
      ((((PBordFrWallGamma.sideInclusion n d a ha.ne).app m).app K).app L q)).1.1.2 β = ∅ :=
  GraphInf.shift_inter_halfSpace_of_neg ha (q.1.2 β)

/-- Every framed bordism with free boundary is the positive part of a bordism with a domain
wall. -/
theorem exists_plusPart_eq (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) :
    ∃ q, (((PBordFrWallGamma.plusPart n d).app m).app K).app L q = p :=
  PBordFrWallGamma.plusPart_surjective n d m K L p

end Simplices

/-! ### The crossing interval -/

section Crossing

variable {n : ℕ}

/-- The intervals of the crossing in the direction of the interval. -/
theorem intervals_zero : (PBordFrWallGamma.crossing n).1.1.1 0 = cupIntervals := rfl

/-- In the other directions the crossing has the one interval `[0, 1]`. -/
theorem intervals_succ (i : Fin n) :
    (PBordFrWallGamma.crossing n).1.1.1 i.succ = IntSimplex.unitFamily 0 0 := rfl

/-- The frame sends the direction of the interval to the last basis vector. -/
theorem crossingFrame_zero (n : ℕ) :
    crossingFrame n (Pi.single 0 1) = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext i
  show (Pi.single 0 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) i) = _
  simp only [PiLp.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [← (finRotate (n + 1)).injective.eq_iff (b := Fin.last n), finRotate_last]

/-- The frame sends the other coordinate vectors, in their order, to the first `n` basis
vectors. -/
theorem crossingFrame_succ (j : Fin n) :
    crossingFrame n (Pi.single j.succ 1) = EuclideanSpace.single j.castSucc (1 : ℝ) := by
  ext i
  show (Pi.single j.succ 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) i) = _
  simp only [PiLp.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [← (finRotate (n + 1)).injective.eq_iff (b := j.castSucc)]
  refine Eq.congr_right (Fin.ext ?_)
  rw [finRotate_apply, Fin.val_succ, Fin.val_add_one_of_lt (Fin.castSucc_lt_last j),
    Fin.val_castSucc]

/-- The triples of the crossing: a point of the cube at the height `v = t_0 - 1/2`, a vector `u`
lifted with `v`-component `u_0`, and its image under the frame. -/
theorem mem_iff
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    z ∈ (PBordFrWallGamma.crossing n).1.1.2 0 ↔
      ∃ (y : Total 1 (n + 1) 0) (u : Fin (n + 1) → ℝ),
        (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧ y.1 0 = y.2.1 0 - 1 / 2 ∧
        z = ((y.toInf, (extendZero 1 (fun _ => u 0), u)), ⟨PUnit.unit, crossingFrame n u⟩) := by
  have hbox : ∀ y : Total 1 (n + 1) 0,
      y.2 ∈ boxFamily (PBordFrWallGamma.crossing n).1.1.1 ↔
        ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := by
    intro y
    refine forall_congr' fun i => ?_
    cases i using Fin.cases with
    | zero => exact Iff.rfl
    | succ j => exact Iff.rfl
  constructor
  · rintro ⟨q, rfl⟩
    have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    refine ⟨q.1.1, q.1.2.2, (hbox _).1 q.2.1.1, q.2.1.2, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    show extendZero 1 q.1.2.1 = extendZero 1 (fun _ => q.1.2.2 0)
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact hu
  · rintro ⟨y, u, hy, hv, rfl⟩
    exact ⟨⟨(y, (fun _ => u 0, u)), ⟨(hbox y).2 hy, hv⟩,
      (mem_verticalSpace_graphBox _ _ _ ⟨(hbox y).2 hy, hv⟩ _).2 rfl⟩, rfl⟩

/-- A point of the crossing at the height `t_0 = c`, with the direction of the interval as
tangent vector, is a triple of the crossing. -/
theorem exists_mem_height (n : ℕ) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ z ∈ (PBordFrWallGamma.crossing n).1.1.2 0, z.1.1.1 0 = c - 1 / 2 ∧ z.1.1.2.1 0 = c ∧
      z.1.2.1 0 = 1 ∧ GraphInf.lastCoord z = 1 := by
  let t : Fin (n + 1) → ℝ := Function.update (fun _ => 1 / 2) 0 c
  have ht : t 0 = c := Function.update_self _ _ _
  let y : Total 1 (n + 1) 0 := (fun _ => c - 1 / 2, t, ExtSimplex.vertex 0)
  have hy : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := by
    intro i
    show 0 < t i ∧ t i < 1
    by_cases hi : i = 0
    · subst hi
      rw [ht]
      exact ⟨h0, h1⟩
    · rw [show t i = 1 / 2 from Function.update_of_ne hi _ _]
      norm_num
  refine ⟨_, (mem_iff _).2 ⟨y, Pi.single 0 1, hy, by show c - 1 / 2 = t 0 - 1 / 2; rw [ht], rfl⟩,
    extendZero_one_zero y.1, ht, ?_, ?_⟩
  · exact (extendZero_one_zero _).trans (Pi.single_eq_same _ _)
  · exact (crossingFrame_last n _).trans (Pi.single_eq_same _ _)

/-- The crossing meets the wall between its two cuts, and there the last vector of the frame
points into the positive part. -/
theorem exists_mem_wall (n : ℕ) :
    ∃ z ∈ (PBordFrWallGamma.crossing n).1.1.2 0, z.1.1.1 0 = 0 ∧ z.1.1.2.1 0 = 1 / 2 ∧
      z.1.2.1 0 = 1 ∧ GraphInf.lastCoord z = 1 := by
  obtain ⟨z, hz, h1, h2, h3, h4⟩ := exists_mem_height n (c := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨z, hz, by rw [h1, sub_self], h2, h3, h4⟩

/-- The wall of the crossing is exactly the slice `t_0 = 1/2`. -/
theorem mem_wall_iff
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hz : z ∈ (PBordFrWallGamma.crossing n).1.1.2 0) :
    z.1.1.1 0 = 0 ↔ z.1.1.2.1 0 = 1 / 2 := by
  obtain ⟨y, u, -, hv, rfl⟩ := (mem_iff z).1 hz
  show extendZero 1 y.1 0 = 0 ↔ y.2.1 0 = 1 / 2
  rw [extendZero_one_zero, hv, sub_eq_zero]

/-- A map of multi-indices to `(1, 0, …, 0)`, which selects
the interval `i` of the direction `0`. -/
def endIndex (i : Fin 2) :
    (consFunctor n).obj (⦋0⦌, zeroIndex n) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex n)) :
    ((⦋0⦌, zeroIndex n) : SimplexCategory × _) ⟶ (⦋1⦌, zeroIndex n))

/-- The end of the crossing over the interval `i`. -/
noncomputable def crossingEnd (n : ℕ) (i : Fin 2) :
    (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).obj
      (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))) _⦋0⦌ :=
  (((PBordFrWallGamma n (n + 1)).obj (1 : ℕ)).map (endIndex i).op).app (op ⦋0⦌)
    (PBordFrWallGamma.crossing n)

/-- The source of the crossing lies in the negative part. -/
theorem source_neg
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hz : z ∈ (crossingEnd n 0).1.1.2 0) : z.1.1.1 0 < 0 := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨y, u, -, hv, rfl⟩ := (mem_iff z).1 hz1
  have h : y.2.1 0 < 1 / 4 := (hz2 0).2
  show extendZero 1 y.1 0 < 0
  rw [extendZero_one_zero]
  linarith

/-- The target of the crossing lies in the positive part. -/
theorem target_pos
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hz : z ∈ (crossingEnd n 1).1.1.2 0) : 0 < z.1.1.1 0 := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨y, u, -, hv, rfl⟩ := (mem_iff z).1 hz1
  have h : 3 / 4 < y.2.1 0 := (hz2 0).1
  show 0 < extendZero 1 y.1 0
  rw [extendZero_one_zero]
  linarith

/-- Below the height `1/4` the crossing is in the negative part. -/
theorem neg_of_height_lt
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0}
    (hz : z ∈ (PBordFrWallGamma.crossing n).1.1.2 0) (ht : z.1.1.2.1 0 < 1 / 4) :
    z.1.1.1 0 < 0 := by
  obtain ⟨y, u, -, hv, rfl⟩ := (mem_iff z).1 hz
  have h : y.2.1 0 < 1 / 4 := ht
  show extendZero 1 y.1 0 < 0
  rw [extendZero_one_zero]
  linarith

/-- The source and the target of the crossing are not empty. -/
theorem ends_nonempty (n : ℕ) (i : Fin 2) : ((crossingEnd n i).1.1.2 0).Nonempty := by
  have hsucc : ∀ {y : Fin (n + 1) → ℝ}, (∀ j, 0 < y j ∧ y j < 1) → ∀ j : Fin n,
      0 < y j.succ ∧ y j.succ < 1 := fun h j => h j.succ
  fin_cases i
  · obtain ⟨z, hz, -, h2, -⟩ := exists_mem_height n (c := 1 / 8) (by norm_num) (by norm_num)
    obtain ⟨y, u, hy, -, rfl⟩ := (mem_iff z).1 hz
    refine ⟨_, hz, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact ⟨(hy 0).1, lt_of_eq_of_lt h2 (by show (1 / 8 : ℝ) < 1 / 4; norm_num)⟩
    | succ j => exact hsucc hy j
  · obtain ⟨z, hz, -, h2, -⟩ := exists_mem_height n (c := 7 / 8) (by norm_num) (by norm_num)
    obtain ⟨y, u, hy, -, rfl⟩ := (mem_iff z).1 hz
    refine ⟨_, hz, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact ⟨lt_of_lt_of_eq (show (3 / 4 : ℝ) < 7 / 8 by norm_num) h2.symm, (hy 0).2⟩
    | succ j => exact hsucc hy j

/-- In dimension one the crossing is the framed line `v = t - 1/2`. -/
theorem crossing_zero_eq_tilted :
    (PBordFrWallGamma.crossing 0).1.1.2 0 = (PBordStrGamma.tilted (1 / 2)).1.2 0 := by
  ext z
  rw [mem_iff]
  constructor
  · rintro ⟨y, u, h1, h2, rfl⟩
    refine (StrSimplex.mem_graphInf_tilted _ _).2
      ⟨y, (fun _ => u 0, u), ⟨h2, h1 0⟩, rfl, Prod.ext rfl (congrArg (TotalSpace.mk _) ?_)⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact crossingFrame_last 0 u
  · intro hz
    obtain ⟨y, u, ⟨h2, h1⟩, hu, rfl⟩ := (StrSimplex.mem_graphInf_tilted _ _).1 hz
    refine ⟨y, u.2, fun i => ?_, h2, ?_⟩
    · rw [Fin.fin_one_eq_zero i]
      exact h1
    · refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (congrArg (TotalSpace.mk _) ?_)
      · show extendZero 1 u.1 = extendZero 1 (fun _ => u.2 0)
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]
        exact hu
      · ext i
        rw [Fin.fin_one_eq_zero i]
        exact (crossingFrame_last 0 u.2).symm

/-- The positive part of the crossing in dimension one is the half of the framed line, the
interval with one free end. -/
theorem plusPart_crossing_zero :
    ((((PBordFrWallGamma.plusPart 0 1).app (1 : ℕ)).app _).app (op ⦋0⦌)
        (PBordFrWallGamma.crossing 0)).1.1.2 0 =
      (PBordStrGamma.tilted (1 / 2)).1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} := by
  rw [← crossing_zero_eq_tilted]
  rfl

end Crossing

/-! ### Non-examples -/

section NonExamples

/-- The graph of `t ↦ L t - c` over the intervals of the crossing with a frame `g`, as a framed
bordism. -/
noncomputable def framedGraph (n : ℕ) (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ)
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj
      (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌ :=
  let I := (PBordFrWallGamma.crossing n).1.1.1
  ⟨(I, fun _ => (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) I L c PUnit.unit g).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The triples of the graph over a point of the cube, in all tangent directions. -/
theorem mem_framedGraph {n : ℕ} (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ)
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (t : Fin (n + 1) → ℝ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (u : Fin (n + 1) → ℝ) :
    ((Total.toInf ((fun _ => L t - c, t, ExtSimplex.vertex 0) : Total 1 (n + 1) 0),
      (extendZero 1 (fun _ => L u), u)), ⟨PUnit.unit, g u⟩) ∈
        (framedGraph n L c g).1.2 0 := by
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (PBordFrWallGamma.crossing n).1.1.1 := by
    intro i
    cases i using Fin.cases with
    | zero => exact ht 0
    | succ j => exact ht j.succ
  exact ⟨⟨(((fun _ => L t - c, t, ExtSimplex.vertex 0) : Total 1 (n + 1) 0), (fun _ => L u, u)),
    ⟨hbox, rfl⟩, (mem_verticalSpace_graphBox L _ c ⟨hbox, rfl⟩ _).2 rfl⟩, rfl⟩

/-- **Non-example.** The interval `v = 1/2 - t_0` with the frame of the crossing is framed
towards the negative part: it is no bordism with a domain wall. -/
theorem reversed_not_mem (n : ℕ) :
    ¬ ∃ p, (((PBordFrWallGamma.forget n (n + 1)).app (1 : ℕ)).app _).app (op ⦋0⦌) p =
      framedGraph n (-ContinuousLinearMap.proj 0) (-(1 / 2)) (crossingFrame n) := by
  rintro ⟨p, hp⟩
  have h := (mem_framedGraph (-ContinuousLinearMap.proj 0) (-(1 / 2)) (crossingFrame n)
    (fun _ => 1 / 2) (fun _ => by norm_num) (Pi.single 0 1))
  rw [← hp] at h
  have h0 : extendZero 1 (fun _ : Fin 1 =>
      (-ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (fun _ => 1 / 2) - -(1 / 2)) 0
        = (0 : ℝ) := by
    rw [extendZero_one_zero]
    simp
  have hl : (0 : ℝ) < crossingFrame n (Pi.single 0 1) (Fin.last n) := by
    rw [crossingFrame_last, Pi.single_eq_same]
    exact one_pos
  have hs : (0 : ℝ) < extendZero 1 (fun _ : Fin 1 =>
      (-ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (Pi.single 0 1)) 0 :=
    (lastCoord_pos_iff p 0 h h0).1 hl
  rw [extendZero_one_zero] at hs
  simp at hs
  linarith

/-- **Non-example.** In dimension at least two the interval `v = t_0 - 1/2` with the standard
frame of the coordinates starts its frame with the direction of the interval: its first vector
is not tangent to the wall. -/
theorem standardFrame_not_mem (n : ℕ) :
    ¬ ∃ p, (((PBordFrWallGamma.forget (n + 1) (n + 2)).app (1 : ℕ)).app _).app (op ⦋0⦌) p =
      framedGraph (n + 1) (ContinuousLinearMap.proj 0) (1 / 2)
        (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm := by
  rintro ⟨p, hp⟩
  have h := (mem_framedGraph (ContinuousLinearMap.proj 0) (1 / 2)
    (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm
    (fun _ => 1 / 2) (fun _ => by norm_num) (Pi.single 0 1))
  rw [← hp] at h
  have h0 : extendZero 1 (fun _ : Fin 1 =>
      (ContinuousLinearMap.proj 0 : (Fin (n + 2) → ℝ) →L[ℝ] ℝ) (fun _ => 1 / 2) - 1 / 2) 0
        = (0 : ℝ) := by
    rw [extendZero_one_zero]
    simp
  have hl : (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm (Pi.single 0 1) (Fin.last (n + 1))
      = (0 : ℝ) := Pi.single_eq_of_ne (Fin.last_pos).ne' 1
  have hs : extendZero 1 (fun _ : Fin 1 =>
      (ContinuousLinearMap.proj 0 : (Fin (n + 2) → ℝ) →L[ℝ] ℝ) (Pi.single 0 1)) 0 = (0 : ℝ) :=
    (lastCoord_eq_zero_iff p 0 h h0).1 hl
  rw [extendZero_one_zero] at hs
  simp at hs

/-- **Non-example.** An interval inside the hyperplane has no wall: no tangent vector leaves
the hyperplane. -/
theorem flat_not_mem (n : ℕ) :
    ¬ ∃ p, (((PBordFrWallGamma.forget n (n + 1)).app (1 : ℕ)).app _).app (op ⦋0⦌) p =
      framedGraph n 0 0 (crossingFrame n) := by
  rintro ⟨p, hp⟩
  have h := (mem_framedGraph 0 0 (crossingFrame n) (fun _ => 1 / 2) (fun _ => by norm_num)
    (Pi.single 0 1))
  rw [← hp] at h
  have h0 : extendZero 1 (fun _ : Fin 1 =>
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (fun _ => 1 / 2) - 0) 0 = (0 : ℝ) := by
    rw [extendZero_one_zero]
    simp
  have hl : (0 : ℝ) < crossingFrame n (Pi.single 0 1) (Fin.last n) := by
    rw [crossingFrame_last, Pi.single_eq_same]
    exact one_pos
  have hs : (0 : ℝ) < extendZero 1 (fun _ : Fin 1 =>
      (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (Pi.single 0 1)) 0 :=
    (lastCoord_pos_iff p 0 h h0).1 hl
  rw [extendZero_one_zero] at hs
  simp at hs

/-- **Non-example.** The interval `v = t_0 - 1/8`, with the frame of the crossing, meets the
hyperplane inside the first cut, where no tangent vector of the cut leaves it: the wall would
not be transverse to the cut. -/
theorem crossingInsideCut_not_mem (n : ℕ) :
    ¬ ∃ p, (((PBordFrWallGamma.forget n (n + 1)).app (1 : ℕ)).app _).app (op ⦋0⦌) p =
      framedGraph n (ContinuousLinearMap.proj 0) (1 / 8) (crossingFrame n) := by
  rintro ⟨p, hp⟩
  have h := (mem_framedGraph (ContinuousLinearMap.proj 0) (1 / 8) (crossingFrame n)
    (fun _ => 1 / 8) (fun _ => by norm_num) 0)
  have hI : p.1.1.1 = (PBordFrWallGamma.crossing n).1.1.1 := by
    have hv := congrArg Subtype.val hp
    have hv1 := congrArg Prod.fst hv
    exact hv1
  rw [← hp] at h
  have h0 : extendZero 1 (fun _ : Fin 1 =>
      (ContinuousLinearMap.proj 0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (fun _ => 1 / 8) - 1 / 8) 0
        = (0 : ℝ) := by
    rw [extendZero_one_zero]
    simp
  obtain ⟨z, hz, -, hne, hfix⟩ := (p.2 0).1.2 0 0 _ h h0
    (by rw [hI]; show (0 : ℝ) ≤ 1 / 8; norm_num)
    (by rw [hI]; show (1 / 8 : ℝ) ≤ 1 / 4; norm_num)
  have hz' : z ∈ (framedGraph n (ContinuousLinearMap.proj 0) (1 / 8) (crossingFrame n)).1.2 0 := by
    rw [← hp]
    exact hz
  obtain ⟨q, rfl⟩ := hz'
  have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
  exact hne ((extendZero_one_zero q.1.2.1).trans (hu.trans (hfix 0 le_rfl)))

end NonExamples

/-! ### Evaluation -/

section Evaluation

variable {n : ℕ}

/-- At a natural transformation evaluation gives its value on the crossing. -/
theorem evalCrossing_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : PBordFrWallGamma n (n + 1) ⟶ C) :
    (PBordFrWallGamma.evalCrossing n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) (PBordFrWallGamma.crossing n) :=
  MonoidalFunSanity.evalAt_ofNatTrans F _ _

/-- The value of the identity functor is the crossing itself. -/
theorem evalCrossing_id_eq (n : ℕ) :
    (PBordFrWallGamma.evalCrossing n (PBordFrWallGamma n (n + 1))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrWallGamma n (n + 1)))) =
      PBordFrWallGamma.crossing n :=
  MonoidalFunSanity.evalAt_ofNatTrans_id _ _ _

/-- The crossing is an arrow with two different ends, the point of the negative part and the point
of the positive part. -/
theorem crossingEnd_ne (n : ℕ) : crossingEnd n 0 ≠ crossingEnd n 1 := fun h => by
  obtain ⟨z, hz⟩ := ends_nonempty n 0
  have h1 := source_neg hz
  rw [h] at hz
  exact lt_asymm h1 (target_pos hz)

/-- The framed theory that forgets the wall takes the crossing to the underlying framed
interval. -/
theorem evalCrossing_forget (n : ℕ) :
    (PBordFrWallGamma.evalCrossing n (PBordFrGamma (n + 1) (n + 1))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (PBordFrWallGamma.forget n (n + 1))) =
      (PBordFrWallGamma.crossing n).1 :=
  MonoidalFunSanity.evalAt_ofNatTrans _ _ _

end Evaluation

end CobordismProgram.DomainWallSanity
