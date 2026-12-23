import Canon.CobordismProgram.Retract.Proofs.Minus.Defs
import Canon.CobordismProgram.Retract.Proofs.Minus.Turn

/-!
# From the source of the crossing to the turned point

The source of the crossing, among the framed bordisms, is joined to the cube at the origin with
the same frame: the first interval is stretched to the unit one while the slope is taken away.

## Main definitions

* `CobordismProgram.Retract.crossingTurn n`: the automorphism whose frame the crossing has.
* `CobordismProgram.Retract.pointPath n`: the path.

## Main results

* `CobordismProgram.Retract.pointPath_start`, `CobordismProgram.Retract.pointPath_finish`: its
  ends.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Retract

open Fold

variable {n : ℕ}

/-- The automorphism of `ℝ^(n+1)` whose frame is that of the crossing. -/
def crossingTurn (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).trans (crossingFrame n)

/-- The intervals of the path: from `[0, 1/4]` to `[0, 1]`. -/
def pointPair : IntSimplex 0 1 :=
  IntSimplex.conv edgeTime ((outerPair 1).reindex (sourceEnd).toOrderHom)
    (IntSimplex.unitFamily 0 1)

/-- The slope which is taken away. -/
def pointSlant (n : ℕ) (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (weightTime edgeTime q.2 - 1) * (q.1 0 - 1 / 2)

/-- It is smooth. -/
theorem contDiff_pointSlant : ContDiff ℝ ∞ (pointSlant n) :=
  (((contDiff_weightTime edgeTime).comp contDiff_snd).sub contDiff_const).mul
    (((contDiff_apply ℝ ℝ (0 : Fin (n + 1))).comp contDiff_fst).sub contDiff_const)

/-- Its derivative in the times. -/
theorem fderiv_pointSlant (q : (Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (pointSlant n) q (v, 0) = (weightTime edgeTime q.2 - 1) * v 0 := by
  have hw := ((((contDiff_weightTime edgeTime).differentiable (by simp)) q.2).hasFDerivAt.comp q
    hasFDerivAt_snd).sub_const 1
  have ht := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin 2 → ℝ))).hasFDerivAt (x := q)).sub_const
      (1 / 2 : ℝ)
  refine (congrArg (fun L => L (v, (0 : Fin 2 → ℝ))) (hw.mul ht).fderiv).trans ?_
  simp

/-- The graph of the cube with the frame of the crossing at the origin, over moving intervals. -/
def originBox (n : ℕ) : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 0 (n + 1) (n + 1)
    (fun i => (((consFunctor n).obj (⦋0⦌, zeroIndex n)) i).len) 1 :=
  StrSimplex.box (rowBox n (a := ⦋0⦌) pointPair) PUnit.unit (crossingFrame n)

/-- The path is a tuple of framed bordisms. -/
theorem isStrTuple_pointPath (n : ℕ) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1)
      (fun i => (((consFunctor n).obj (⦋0⦌, zeroIndex n)) i).len) 1,
      τ.I = rowBox n (a := ⦋0⦌) pointPair ∧
        τ.graphInf = moveTriple (pointSlant n) ⁻¹' (originBox n).graphInf := by
  obtain ⟨σ, hI, hG⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ 0) (originBox n)
  obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_move σ (B := 1) contDiff_pointSlant fun q hq => by
    rw [hI] at hq
    obtain ⟨h₁, h₂⟩ := hq 0
    have h₀ := weightTime_mem_Icc edgeTime q.2.1
    have hT : Real.smoothTransition (ExtSimplex.affine edgeTime q.2) =
        weightTime edgeTime q.2.1 := rfl
    have h₁' : (1 - weightTime edgeTime q.2.1) * 0 + weightTime edgeTime q.2.1 * 0 < q.1 0 :=
      hT ▸ h₁
    have h₂' : q.1 0 < (1 - weightTime edgeTime q.2.1) * (1 / 4) +
        weightTime edgeTime q.2.1 * 1 := hT ▸ h₂
    rw [pointSlant, abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_ <;> rw [abs_le] <;>
      constructor <;> nlinarith [h₀.1, h₀.2]
  exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG])⟩

/-- The path from the source of the crossing to the cube at the origin. -/
def pointPath (n : ℕ) : ((frDiagram n).obj (rowIndex n 1 ⦋0⦌)) _⦋1⦌ :=
  ⟨(rowBox n (a := ⦋0⦌) pointPair, fun _ => moveTriple (pointSlant n) ⁻¹' (originBox n).graphInf),
    ⟨1, fun _ => isStrTuple_pointPath n⟩, Subsingleton.pairwise⟩

/-- The graph of the path. -/
theorem mem_pointPath_graph (z : FrGraph n (n + 1) 1) :
    z ∈ moveTriple (pointSlant n) ⁻¹' (originBox n).graphInf ↔
      z.1.1.1 = Pi.single 0 ((1 - ExtSimplex.stepTime edgeTime z.1.1.2.2) *
          (z.1.1.2.1 0 - 1 / 2)) ∧
        z.1.1.2 ∈ boxFamily (rowBox n (a := ⦋0⦌) pointPair) ∧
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
  rw [Set.mem_preimage, originBox, StrSimplex.mem_graphInf_box]
  simp only [moveTriple]
  rw [show fderiv ℝ (pointSlant n) (z.1.1.2.1, z.1.1.2.2.1) (z.1.2.2, 0) = _ from
    fderiv_pointSlant _ _]
  simp only [hu, pointSlant, weightTime_eq_stepTime, neg_mul_eq_neg_mul, neg_sub]

/-- The path starts at the source of the crossing. -/
theorem pointPath_start :
    ((frDiagram n).obj (rowIndex n 1 ⦋0⦌)).map (SimplexCategory.δ (1 : Fin 2)).op (pointPath n) =
      ((minusForget n).app (rowIndex n 1 ⦋0⦌)).app (op ⦋0⦌) (minusPoint n) := by
  have hR : ((minusForget n).app (rowIndex n 1 ⦋0⦌)).app (op ⦋0⦌) (minusPoint n) =
      (StableWallTuple.reindex (fun i => (((consFunctor n).map
        ((Prod.sectL SimplexCategory (zeroIndex n)).map sourceEnd)) i).toOrderHom)
          (PBordFrWallGamma.crossing n)).1 := congrArg Subtype.val (wallDiagram_map_rowEdge _ _)
  rw [hR]
  let I' : ∀ i, IntSimplex (((consFunctor n).obj (⦋0⦌, zeroIndex n)) i).len 0 := fun i =>
    ((PBordFrWallGamma.crossing n).1.1.1 i).reindex
      (((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map sourceEnd)) i
        ).toOrderHom
  have hI : (fun i => (rowBox n (a := ⦋0⦌) pointPair i).spatial
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom) = I' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (IntSimplex.conv_spatial _ edgeTime _ _).trans
        ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.1).trans
          ((IntSimplex.conv_eq_left (fun _ => rfl) _ _).trans rfl))
    · rfl
  refine Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_))
  refine (mem_pointPath_graph
    (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z)).trans ?_
  have ht : ExtSimplex.stepTime edgeTime
      (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1.2.2 = 0 := by
    show ExtSimplex.stepTime edgeTime (ExtSimplex.map _ _) = 0
    rw [ExtSimplex.stepTime_map, edgeTime_vertex.1, ExtSimplex.stepTime_zero]
  rw [ht]
  have hbox : (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1.2 ∈
      boxFamily (rowBox n (a := ⦋0⦌) pointPair) ↔ z.1.1.2 ∈ boxFamily I' := hI ▸ Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : z.1.1.2 ∈ boxFamily I' := hbox.1 h2
    refine ⟨⟨⟨((fun _ => z.1.1.2.1 0 - 1 / 2, z.1.1.2), (fun _ => z.1.2.2 0, z.1.2.2)), ?_, ?_⟩,
      ?_⟩, hb⟩
    · exact ⟨boxFamily_reindex_subset _ _ hb, rfl⟩
    · exact (mem_verticalSpace_graphBox _ _ _ ⟨boxFamily_reindex_subset _ _ hb, rfl⟩ _).2 rfl
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) h4.symm
      · refine Eq.trans ?_ h1.symm
        funext i
        rcases eq_or_ne i 0 with rfl | hi <;> simp [extendZero, GraphInf.map, TotalInf.map,
          Total.toInf, *]
      · refine Eq.trans ?_ h3.symm
        funext i
        rcases eq_or_ne i 0 with rfl | hi <;> simp [extendZero, GraphInf.map, TotalInf.map, *]
  · rintro ⟨⟨q, rfl⟩, hb⟩
    have hy : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have hv : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    refine ⟨?_, hbox.2 hb, ?_, rfl⟩
    · funext i
      rcases eq_or_ne i 0 with rfl | hi <;>
        simp [extendZero, GraphInf.map, TotalInf.map, Total.toInf, *]
    · funext i
      rcases eq_or_ne i 0 with rfl | hi <;>
        simp [extendZero, GraphInf.map, TotalInf.map, *]

/-- The point, at the index of an object in a row. -/
def rowPointHom (n : ℕ) : (consFunctor n).obj (⦋0⦌, zeroIndex n) ⟶ zeroIndex (n + 1) :=
  fun _ => SimplexCategory.const _ ⦋0⦌ 0

/-- The path ends at the turned point. -/
theorem pointPath_finish :
    ((frDiagram n).obj (rowIndex n 1 ⦋0⦌)).map (SimplexCategory.δ (0 : Fin 2)).op (pointPath n) =
      ((frDiagram n).map (vertexIndex 1 (rowPointHom n))).app (op ⦋0⦌)
        (((turnMap (crossingTurn n)).app (Index.mk 1 (zeroIndex (n + 1)))).app (op ⦋0⦌)
          (PBordFrGamma.point (n + 1))) := by
  have hgamma : ∀ p, StableStrTuple.gamma (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n := n + 1) (d := n + 1)
      (m := 1) (m' := 1) (k := fun _ => 0) (l := 0) id p = p := StableStrTuple.gamma_id
  have hR : ((frDiagram n).map (vertexIndex 1 (rowPointHom n))).app (op ⦋0⦌)
        (((turnMap (crossingTurn n)).app (Index.mk 1 (zeroIndex (n + 1)))).app (op ⦋0⦌)
          (PBordFrGamma.point (n + 1))) =
      StableStrTuple.reindex (fun i => (rowPointHom n i).toOrderHom)
        (StableStrTuple.postcomp (turnTotal (crossingTurn n)) (isFibrewiseIso_turnTotal _)
          (PBordFrGamma.point (n + 1))) := by
    conv_rhs => rw [← hgamma (StableStrTuple.postcomp (turnTotal (crossingTurn n))
      (isFibrewiseIso_turnTotal _) (PBordFrGamma.point (n + 1)))]
    rfl
  rw [hR]
  have hI : (fun i => (rowBox n (a := ⦋0⦌) pointPair i).spatial
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom) =
      fun i => (IntSimplex.unitFamily 0 0).reindex (rowPointHom n i).toOrderHom := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (IntSimplex.conv_spatial _ edgeTime _ _).trans
        ((congrArg (fun c => IntSimplex.conv c _ _) edgeTime_vertex.2).trans
          ((IntSimplex.conv_eq_right (fun _ => rfl) _ _).trans rfl))
    · rfl
  refine Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (mem_pointPath_graph
    (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z)).trans ?_
  refine Iff.trans ?_ (and_congr (mem_turn_point_graph (n + 1) (crossingTurn n) z).symm Iff.rfl)
  have ht : ExtSimplex.stepTime edgeTime
      (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z).1.1.2.2 = 1 := by
    show ExtSimplex.stepTime edgeTime (ExtSimplex.map _ _) = 1
    rw [ExtSimplex.stepTime_map, edgeTime_vertex.2, ExtSimplex.stepTime_one]
  rw [ht, sub_self, zero_mul, zero_mul, Pi.single_zero]
  have hbox : (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z).1.1.2 ∈
      boxFamily (rowBox n (a := ⦋0⦌) pointPair) ↔ ∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1 :=
    (show _ ↔ z.1.1.2 ∈ boxFamily fun i =>
      (IntSimplex.unitFamily 0 0).reindex (rowPointHom n i).toOrderHom from hI ▸ Iff.rfl).trans
        Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, hbox.1 h2, h3, h4⟩, fun i => hbox.1 h2 i⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
    exact ⟨h1, hbox.2 h2, h3, h4⟩

end CobordismProgram.Retract
