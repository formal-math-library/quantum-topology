/-
The standard point seen from the falling steps is the point of sign minus.
-/
import Canon.Bordism.Higher.SignedPoint
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PeakCounit
import Canon.Lemmas.Bordism.Higher.LinearAction

/-!
# The point of sign minus

The planar map of framed points depends only on the frames with the first coordinate multiplied
by the slope, so the falling steps of the standard point are those of the point with the first
coordinate of its frame reversed, which is joined to the point of sign minus.

## Main definitions

* `HigherFusion.Arm.minusEnd`: the origin with the first coordinate of the frame reversed.

## Main results

* `Canon.Bordism.FramedPoints.planarMap_congr`: planar maps depend on the scaled frames.
* `HigherFusion.Arm.planarMap_minusEnd`: the planar maps of the standard and of the minus point.
* `HigherFusion.Arm.π₀_mk_shearObject_minusEnd`: the object of the minus point.
-/

open CategoryTheory Bundle Simplicial Opposite Set
open scoped ContDiff

noncomputable section

namespace Canon.Bordism.FramedPoints

/-- Planar maps depend only on the points and on the frames scaled by the slopes. -/
theorem planarMap_congr {r : ℕ} {X Y : FramedPoints r} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : X.points = Y.points) (hf : ∀ x i, scaleFirst c (X.frame x i) = scaleFirst d
        (Y.frame x i)) :
    X.planarMap hc = Y.planarMap hd := by
  obtain ⟨S, hS, v, hv⟩ := X
  obtain ⟨S', hS', v', hv'⟩ := Y
  obtain rfl : S = S' := hp
  refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦ ?_)
  refine StructuredFamily.eq_of_vec_eq rfl fun p hp hp' ↦ funext fun i ↦ ?_
  exact congrArg (graphTangent _ _) (hf _ i)

end Canon.Bordism.FramedPoints

namespace HigherFusion.Arm

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart
open HigherCat.Bridge (π₀_mk_app_eq)

/-- The bases of the point with the first coordinate reversed. -/
def minusBasis : Fin 3 → Fin 3 → ℝ := ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- They are independent. -/
theorem linearIndependent_minusBasis : LinearIndependent ℝ minusBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg i
  fin_cases i <;> simpa [minusBasis, Fin.sum_univ_three] using this

/-- The origin with the first coordinate of the frame reversed. -/
def minusEnd : FramedPoints 2 where
  points := {0}
  eventually_zero := (endPoint 1).eventually_zero
  frame _ := minusBasis
  linearIndependent _ _ := linearIndependent_minusBasis

/-- The planar map of the standard point is that of the minus point with the opposite slope. -/
theorem planarMap_minusEnd :
    minusEnd.planarMap (neg_ne_zero.2 one_ne_zero) = (endPoint 1).planarMap one_ne_zero :=
  FramedPoints.planarMap_congr _ _ rfl fun x i => by
    rw [frame_endPoint_one]
    refine funext fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [minusEnd, minusBasis, scaleFirst]

/-- The chart of the point with the first coordinate reversed. -/
def minusChart : BdryChart 2 0 where
  pos := turnPos
  coord q := q.2.2
  basis _ := minusBasis
  contDiff_pos := contDiff_const.prodMk contDiff_snd
  contDiff_coord := by fun_prop
  coord_pos _ := rfl
  continuous_basis := continuous_const
  linearIndependent_basis _ := linearIndependent_minusBasis

/-- The derivative of the chart. -/
theorem deriv_minusChart (q : ℝ × (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    minusChart.deriv q v = (0, v) :=
  deriv_turnChart q v

/-- The chart is a bordism over the unit intervals. -/
theorem isBordism_minusChart : minusChart.IsBordism
    (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) where
  isBounded := ⟨0, fun _ _ _ _ => le_of_eq norm_zero⟩
  cut _ _ _ _ _ _ _ _ t := ⟨t, fun _ _ => by rw [deriv_minusChart]⟩

/-- The bordism of the chart is the point of sign minus. -/
theorem bordism_minusChart :
    (BdryChart.bordism isBordism_minusChart fun _ : Fin 1 => (0 : ℝ)) =
      PBordFrGamma.signedPoint 3 (-1) := by
  refine Subtype.ext (Prod.ext (moving_zero _ _) (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Set.ext fun z => Iff.trans ?_ (PBordFrGamma.mem_reframe_point_graph 3
    (firstSignMatrix 3 (-1)) z).symm
  have hsum : ∀ p : Fin 3 → ℝ, ∑ i, frameCoord z i • minusChart.frame (0, p) i =
      ((0 : Fin 1 → ℝ),
        ((firstSignMatrix 3 (-1) : Matrix (Fin 3) (Fin 3) ℝ).mulVec (frameCoord z))) := fun p => by
    simp only [BdryChart.frame, deriv_minusChart]
    refine (Fin.sum_univ_three _).trans (Prod.ext (funext fun _ => ?_) (funext fun m => ?_))
    · simp
    · fin_cases m <;>
        simp [minusChart, minusBasis, firstSignMatrix, Matrix.mulVec_diagonal]
  simp only [BdryChart.bordism, BdryChart.graph, ExtSimplex.stepTime_zero, Set.mem_ofPred_eq,
    hsum]
  have hbox : z.1.1.2.1 ∈ box (fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
      (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) 0 ↔
        ∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1 := by
    simp [box, intA_self, intB_self, IntSimplex.unitFamily]
  have hinv : ∀ v : Fin 3 → ℝ, (firstSignMatrix 3 (-1) : Matrix (Fin 3) (Fin 3) ℝ).mulVec
      ((firstSignMatrix 3 (-1) : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec]
    exact (congrArg (Matrix.mulVec · v) (diagonal_sign_mul_self 3 (-1))).trans (Matrix.one_mulVec v)
  have h0 : extendZero 1 (0 : Fin 1 → ℝ) = 0 := by
    funext m
    simp [extendZero]
  constructor
  · rintro ⟨hb, p, hp, hv⟩
    refine ⟨((congrArg Prod.fst hp :)).trans h0, hbox.1 hb, ((congrArg Prod.fst hv :)).trans h0,
      congrArg (TotalSpace.mk PUnit.unit) (WithLp.ofLp_injective 2 ?_)⟩
    exact (hinv _).symm.trans (congrArg (Matrix.mulVec _) (congrArg Prod.snd hv :).symm)
  · rintro ⟨hx, hb, hw, he⟩
    refine ⟨hbox.2 hb, z.1.1.2.1, Prod.ext (hx.trans h0.symm) rfl, Prod.ext (hw.trans h0.symm) ?_⟩
    rw [show frameCoord z = (firstSignMatrix 3 (-1) : Matrix (Fin 3) (Fin 3) ℝ).mulVec z.1.2.2 from
      congrArg (fun e => WithLp.ofLp e.2) he]
    exact (hinv _).symm

/-- **The object of the minus point is joined to the point of sign minus.** -/
theorem π₀_mk_shearObject_minusEnd :
    SSet.π₀.mk (X := (Canon.PBordFr 3).obj (⟨1⟩, op (zeroIndex 3)))
        (minusEnd.shearObject 0 0) =
      SSet.π₀.mk ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌)
        (PBordFrGamma.signedPoint 3 (-1))) := by
  refine congrArg SSet.π₀.mk ((shearObject_eq_restrict isBordism_minusChart rfl (fun _ => rfl)
    fun q i => ?_).trans (congrArg (fun p => FramedTuple.toOfDim (a := ⦋0⦌) p) bordism_minusChart))
  rw [BdryChart.frame, deriv_minusChart]
  rfl

end HigherFusion.Arm

end
