import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismProgram.Retract.Proofs.Minus.Path

/-!
# The target of the half-interval

The target end of the standard framed half-interval, which lies at positive height and so has
empty free boundary, is joined among the framed bordisms with free boundary to the included
cube whose frame is that of the half-interval.

## Main definitions

* `HigherFusion.HalfInterval.targetVertex n`: the target end.
* `HigherFusion.HalfInterval.slideEdge n`: the path.

## Main results

* `HigherFusion.HalfInterval.slideEdge_start`, `HigherFusion.HalfInterval.slideEdge_finish`:
  its ends.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismProgram
open CobordismProgram.Retract CobordismProgram.Fold
open scoped ContDiff

noncomputable section

namespace HigherFusion.HalfInterval

variable {n : ℕ}

/-- The morphism of multi-indices that picks the target of a 1-morphism. -/
def targetHom (n : ℕ) : zeroIndex (n + 1) ⟶ arrowIndex n :=
  fun _ => SimplexCategory.const ⦋0⦌ _ (Fin.last _)

/-- The target end of the half-interval. -/
def targetVertex (n : ℕ) : ((freeBoundaryBord n).obj (1 : ℕ)).Obj :=
  (((freeBoundaryBord n).obj (1 : ℕ)).map (targetHom n).op).app (op ⦋0⦌) (halfInterval n)

/-- The intervals of the path in the direction of the half-interval: from `[3/4, 1]` to
`[0, 1]`. -/
def slidePair : IntSimplex 0 1 :=
  IntSimplex.conv edgeTime
    ((outerPair 1).reindex (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _)).toOrderHom)
    (IntSimplex.unitFamily 0 1)

/-- The boxes of the path. -/
def slideBox (n : ℕ) :
    ∀ i : Fin (n + 1), IntSimplex (zeroIndex (n + 1) i).len 1 :=
  Fin.cases slidePair fun _ => IntSimplex.unitFamily 0 1

/-- Minus the height of the path: from `t_0 - 1/2` to `1`. -/
def slideSlant (n : ℕ) (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (weightTime edgeTime q.2 - 1) * (q.1 0 - 1 / 2) - weightTime edgeTime q.2

/-- The height is smooth. -/
theorem contDiff_slideSlant : ContDiff ℝ ∞ (slideSlant n) :=
  ((((contDiff_weightTime edgeTime).comp contDiff_snd).sub contDiff_const).mul
    (((contDiff_apply ℝ ℝ (0 : Fin (n + 1))).comp contDiff_fst).sub contDiff_const)).sub
      ((contDiff_weightTime edgeTime).comp contDiff_snd)

/-- The derivative of the height in the times. -/
theorem fderiv_slideSlant (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (slideSlant n) q (v, 0) = (weightTime edgeTime q.2 - 1) * v 0 := by
  have hw := (((contDiff_weightTime edgeTime).differentiable (by simp)) q.2).hasFDerivAt.comp q
    hasFDerivAt_snd
  have ht := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin 2 → ℝ))).hasFDerivAt (x := q)).sub_const
      (1 / 2 : ℝ)
  refine (congrArg (fun L => L (v, (0 : Fin 2 → ℝ))) (((hw.sub_const 1).mul ht).sub hw).fderiv
    ).trans ?_
  simp

/-- Over the boxes of the path the height is positive and at most `1`. -/
theorem slideSlant_bound (q : (Fin (n + 1) → ℝ) × ExtSimplex 1)
    (hq : q ∈ boxFamily (slideBox n)) :
    slideSlant n (q.1, q.2.1) < 0 ∧ -1 ≤ slideSlant n (q.1, q.2.1) := by
  obtain ⟨h₁, h₂⟩ := hq 0
  have h0 := weightTime_mem_Icc edgeTime q.2.1
  have hT : Real.smoothTransition (ExtSimplex.affine edgeTime q.2) =
      weightTime edgeTime q.2.1 := rfl
  have h₁' : (1 - weightTime edgeTime q.2.1) * (3 / 4) + weightTime edgeTime q.2.1 * 0 <
      q.1 0 := hT ▸ h₁
  have h₂' : q.1 0 < (1 - weightTime edgeTime q.2.1) * 1 + weightTime edgeTime q.2.1 * 1 :=
    hT ▸ h₂
  show (_ - 1) * (_ - 1 / 2) - _ < 0 ∧ _
  unfold slideSlant
  generalize weightTime edgeTime q.2.1 = T at h0 h₁' h₂'
  obtain ⟨hT0, hT1⟩ := h0
  refine ⟨?_, by nlinarith⟩
  rcases hT1.eq_or_lt with rfl | hlt
  · simp
  · nlinarith [mul_lt_mul_of_pos_left h₁' (sub_pos.2 hlt), sq_nonneg (T - 2 / 3)]

/-- The cube with the frame of the half-interval at the origin, over the moving boxes. -/
def slideOrigin (n : ℕ) : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 0 (n + 1) (n + 1)
    (fun i => (zeroIndex (n + 1) i).len) 1 :=
  StrSimplex.box (slideBox n) PUnit.unit (crossingFrame n)

/-- The graph of the path. -/
def slideGraph (n : ℕ) : Set (FrGraph n (n + 1) 1) :=
  moveTriple (slideSlant n) ⁻¹' (slideOrigin n).graphInf

/-- Membership in the graph of the path. -/
theorem mem_slideGraph (z : FrGraph n (n + 1) 1) :
    z ∈ slideGraph n ↔
      z.1.1.1 = Pi.single 0 ((1 - ExtSimplex.stepTime edgeTime z.1.1.2.2) *
          (z.1.1.2.1 0 - 1 / 2) + ExtSimplex.stepTime edgeTime z.1.1.2.2) ∧
        z.1.1.2 ∈ boxFamily (slideBox n) ∧
        z.1.2.1 = Pi.single 0 ((1 - ExtSimplex.stepTime edgeTime z.1.1.2.2) * z.1.2.2 0) ∧
        z.2 = ⟨PUnit.unit, crossingFrame n z.1.2.2⟩ := by
  have hu : ∀ (v : ℕ → ℝ) (a : ℝ),
      Function.update v 0 (v 0 + a) = 0 ↔ v = Pi.single 0 (-a) := fun v a => by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      rcases eq_or_ne i 0 with rfl | h0
      · simp at hi ⊢
        linarith
      · simpa [h0] using hi
    · rintro rfl
      funext i
      rcases eq_or_ne i 0 with rfl | h0 <;> simp [*]
  rw [slideGraph, Set.mem_preimage, slideOrigin, StrSimplex.mem_graphInf_box]
  simp only [moveTriple]
  rw [show fderiv ℝ (slideSlant n) (z.1.1.2.1, z.1.1.2.2.1) (z.1.2.2, 0) = _ from
    fderiv_slideSlant _ _]
  simp only [hu, slideSlant, weightTime_eq_stepTime, neg_mul_eq_neg_mul, neg_sub]
  ring_nf

/-- The path is at positive height. -/
theorem slideGraph_pos {z : FrGraph n (n + 1) 1} (hz : z ∈ slideGraph n) : 0 < z.1.1.1 0 := by
  obtain ⟨h₁, h₂, -, -⟩ := (mem_slideGraph z).1 hz
  have h := (slideSlant_bound _ h₂).1
  rw [h₁, Pi.single_eq_same]
  unfold slideSlant at h
  rw [weightTime_eq_stepTime] at h
  linarith

/-- The path is a tuple of framed bordisms with empty free boundary. -/
theorem exists_slideStr (n : ℕ) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1)
      (fun i => (zeroIndex (n + 1) i).len) 1,
      τ.I = slideBox n ∧ τ.graphInf = slideGraph n := by
  obtain ⟨σ, hI, hG⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ 0) (slideOrigin n)
  obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_move σ (B := 1) contDiff_slideSlant fun q hq => by
    rw [hI] at hq
    obtain ⟨h₁, h₂⟩ := slideSlant_bound q hq
    exact abs_le.2 ⟨h₂, by linarith⟩
  exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG]; rfl)⟩

/-- The path from the target of the half-interval to the included cube with its frame. -/
def slideEdge (n : ℕ) :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋1⦌ :=
  ⟨⟨(slideBox n, fun _ => slideGraph n),
      ⟨(slideBox n, fun _ => slideGraph n), ⟨1, fun _ => exists_slideStr n⟩,
        Subsingleton.pairwise⟩, rfl,
      fun _ => GraphInf.isTransverse_of_disjoint_wall _
        (Set.disjoint_left.2 fun _ hz h0 => (slideGraph_pos hz).ne' h0),
      fun _ => (Set.inter_eq_left.2 fun _ hz => (slideGraph_pos hz).le).symm⟩,
    fun _ _ hz h0 => absurd h0 (slideGraph_pos hz).ne'⟩

/-- The time at the two ends of the edge. -/
theorem stepTime_edge (j : Fin 2) (s : ExtSimplex 0) :
    ExtSimplex.stepTime edgeTime (ExtSimplex.map (SimplexCategory.δ j).toOrderHom s) =
      if j = 0 then 1 else 0 := by
  rw [ExtSimplex.stepTime_map]
  fin_cases j
  · exact (congrArg (ExtSimplex.stepTime · s) edgeTime_vertex.2).trans
      (ExtSimplex.stepTime_one s)
  · exact (congrArg (ExtSimplex.stepTime · s) edgeTime_vertex.1).trans
      (ExtSimplex.stepTime_zero s)

/-- The path starts at the target of the half-interval. -/
theorem slideEdge_start :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map
        (SimplexCategory.δ (1 : Fin 2)).op (slideEdge n) = targetVertex n := by
  let I' : ∀ i, IntSimplex (zeroIndex (n + 1) i).len 0 := fun i =>
    ((halfInterval n).1.1.1 i).reindex (targetHom n i).toOrderHom
  have hI : (fun i => (slideBox n i).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom) = I' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (IntSimplex.conv_spatial _ edgeTime _ _).trans
        ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.1).trans
          ((IntSimplex.conv_eq_left (fun _ => rfl) _ _).trans rfl))
    · rfl
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_)))
  refine (mem_slideGraph (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z)).trans ?_
  have ht : ExtSimplex.stepTime edgeTime
      (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1.2.2 = 0 :=
    stepTime_edge 1 _
  rw [ht]
  have hbox : (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1.2 ∈
      boxFamily (slideBox n) ↔ z.1.1.2 ∈ boxFamily I' := hI ▸ Iff.rfl
  have hg : ∀ u : Fin (n + 1) → ℝ,
      ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
        (halfIntervalFrame n).repr.symm.toLinearEquiv) u = crossingFrame n u := fun u => by
    show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 u) = _
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i
    simp [halfIntervalFrame, crossingFrame, OrthonormalBasis.reindex]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : z.1.1.2 ∈ boxFamily I' := hbox.1 h2
    have hb0 : (3 / 4 : ℝ) < z.1.1.2.1 0 := (hb 0).1
    refine ⟨⟨⟨⟨((fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2), (fun _ => z.1.2.2 0, z.1.2.2)), ?_, ?_⟩,
      ?_⟩, ?_⟩, hb⟩
    · exact ⟨HigherBord.boxFamily_reindex_subset _ _ hb, rfl⟩
    · exact (mem_verticalSpace_graphBox _ _ _ ⟨HigherBord.boxFamily_reindex_subset _ _ hb,
        rfl⟩ _).2 rfl
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · refine Eq.trans ?_ h1.symm
        funext i
        rcases eq_or_ne i 0 with rfl | hi <;> simp [extendZero, GraphInf.map, TotalInf.map,
          Total.toInf, *]
      · refine Eq.trans ?_ h3.symm
        funext i
        rcases eq_or_ne i 0 with rfl | hi <;> simp [extendZero, GraphInf.map, TotalInf.map, *]
      · exact (congrArg (TotalSpace.mk PUnit.unit) (hg _)).trans h4.symm
    · show 0 ≤ z.1.1.1 0
      have := congrFun h1 0
      simp [GraphInf.map, TotalInf.map] at this
      linarith
  · rintro ⟨⟨⟨q, rfl⟩, -⟩, hb⟩
    have hy : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have hv : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    refine ⟨?_, hbox.2 hb, ?_, ?_⟩
    · funext i
      rcases eq_or_ne i 0 with rfl | hi <;>
        simp [extendZero, GraphInf.map, TotalInf.map, Total.toInf, *]
    · funext i
      rcases eq_or_ne i 0 with rfl | hi <;>
        simp [extendZero, GraphInf.map, TotalInf.map, *]
    · exact congrArg (TotalSpace.mk PUnit.unit) (hg _)

/-- The cube at the origin with the frame of the half-interval. -/
def turnedPoint (n : ℕ) : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)) :=
  StableStrTuple.postcomp (turnTotal (crossingTurn n)) (isFibrewiseIso_turnTotal _)
    (PBordFrGamma.point (n + 1))

/-- The path ends at the included cube with the frame of the half-interval. -/
theorem slideEdge_finish :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))).map
        (SimplexCategory.δ (0 : Fin 2)).op (slideEdge n) =
      (((PBordFrBdryGamma.inclusion n (n + 1)).app (1 : ℕ)).app
        (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (turnedPoint n) := by
  have hI : (fun i => (slideBox n i).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) =
      fun _ => IntSimplex.unitFamily 0 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (IntSimplex.conv_spatial _ edgeTime _ _).trans
        ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.2).trans
          ((IntSimplex.conv_eq_right (fun _ => rfl) _ _).trans rfl))
    · rfl
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_)))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (mem_slideGraph (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z)).trans ?_
  have ht : ExtSimplex.stepTime edgeTime
      (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z).1.1.2.2 = 1 :=
    stepTime_edge 0 _
  simp only [ht, sub_self, zero_mul, zero_add, Pi.single_zero]
  have hbox : (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z).1.1.2 ∈
      boxFamily (slideBox n) ↔ ∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1 :=
    (show _ ↔ z.1.1.2 ∈ boxFamily fun _ : Fin (n + 1) => IntSimplex.unitFamily 0 0 from
      hI ▸ Iff.rfl).trans Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
      (mem_turn_point_graph (n + 1) (crossingTurn n) _).2 ⟨rfl, hbox.1 h2, rfl, h4⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · refine Eq.trans ?_ h1.symm
      funext i
      rcases i with _ | i <;> simp [GraphInf.shift, shiftInf]
    · refine Eq.trans ?_ h3.symm
      funext i
      rcases i with _ | i <;> simp [GraphInf.shift, shiftInf]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, c, e⟩ := (mem_turn_point_graph (n + 1) (crossingTurn n) w).1 hw
    refine ⟨?_, hbox.2 b, ?_, e⟩
    · funext i
      rcases i with _ | i <;> simp [GraphInf.map, TotalInf.map, GraphInf.shift, shiftInf, a]
    · funext i
      rcases i with _ | i <;> simp [GraphInf.map, TotalInf.map, GraphInf.shift, shiftInf, c]

end HigherFusion.HalfInterval
