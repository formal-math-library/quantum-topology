import Canon.HigherFusion.Ribbon.Proofs.PlaceClasses
import Canon.HigherFusion.Ribbon.Proofs.TurnedConfig

/-!
# The class of a family pulled back along the full turn

A configuration in the cell of one point, pulled back along the full turn, is over the interval
of parameters the configuration turned once counterclockwise.  So its class from the vertex `0`
to the vertex `1` is the twist of the word of any straightening.

## Main definitions

* `HigherFusion.Ribbon.turnedFamily`: the pullback along the full turn.

## Main results

* `HigherFusion.Ribbon.pull_fullTurn_eq`: it is the value of the pullback of a family of tangles.
* `HigherFusion.Ribbon.HasConfig.turnedFamily_vertex`,
  `HigherFusion.Ribbon.HasConfig.joinsPlaces_turnedFamily`: its configurations at the vertices and
  the class between them.
-/

open Set Filter Topology Function
open scoped ContDiff Real Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

/-- The pullback along the full turn of a constant family over the interval of parameters. -/
def turnedFamily (σ : OrientedTangSimplex (squareCell 0).len 0)
    (hI : σ.I = fun i => ((squareCell 0).I i).spatial id) :
    OrientedTangSimplex (squareCell 1).len 1 :=
  OrientedTangSimplex.pullback fullTurn OrderHom.id (σ.spatial (OrderHom.const (Fin 2) (0 : Fin 1)))
    (congrArg (fun I i => IntSimplex.spatial (OrderHom.const (Fin 2) (0 : Fin 1)) (I i)) hI)

/-- The value over the interval of a family of tangles pulled back along the full turn. -/
theorem pull_fullTurn_eq (x : TangleFamily (squareCell 0) 0) (η : Fin 2 →o Fin 1) :
    (TangleFamily.pull fullTurn x).1 1 OrderHom.id η =
      turnedFamily (x.1 0 OrderHom.id OrderHom.id) (x.2.1 0 OrderHom.id OrderHom.id) := by
  have h := x.2.2 0 1 (OrderHom.const (Fin 2) (0 : Fin 1)) OrderHom.id OrderHom.id
  have key : ∀ θ θ' η' : Fin 2 →o Fin 1, θ = θ' → η = η' → x.1 1 θ η = x.1 1 θ' η' := by
    rintro θ _ η' rfl rfl; rfl
  simp only [turnedFamily, h, TangleFamily.pull]
  congr 1
  exact key _ _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- A path of the box that waits in the middle of the heights over the standard rectangle, at the
share `κ` of the interval. -/
structure IsSquarePath (D : PathChart 1) (κ : ℝ → ℝ) : Prop where
  level : ∀ q, D.level q = -2
  speed : ∀ q, D.speed q = 0
  left : ∀ j q, D.left j q = -1
  width : ∀ j q, D.width j q = 2
  point : ∀ q, (D.point q).1 1 = κ q.2
  smooth : ContDiff ℝ ∞ κ

/-- The frames and middle of the cell of one point. -/
theorem squareFrame {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (p : ExtSimplex m) :
    middle (((squareCell l).I 2).spatial f) 0 p = -2 ∧ ∀ j : Fin 2,
      frameLeft (((squareCell l).I j.castSucc).spatial f) p = -1 ∧
        frameWidth (((squareCell l).I j.castSucc).spatial f) p = 2 := by
  refine ⟨?_, fun j => ?_⟩
  · change (4 * ((0 : ℕ) : ℝ) - 3 + (4 * ((0 : ℕ) : ℝ) - 1)) / 2 = -2
    norm_num
  · set q := ExtSimplex.map f p
    obtain ⟨ea, eb, eA, eB⟩ : ((squareCell l).I j.castSucc).a 0 q = -3 ∧
        ((squareCell l).I j.castSucc).b 0 q = -1 ∧
        ((squareCell l).I j.castSucc).a (Fin.last _) q = 1 ∧
        ((squareCell l).I j.castSucc).b (Fin.last _) q = 3 := by
      fin_cases j <;>
        exact ⟨show 4 * ((0 : ℕ) : ℝ) - 3 = _ by norm_num,
          show 4 * ((0 : ℕ) : ℝ) - 1 = _ by norm_num, show 4 * ((1 : ℕ) : ℝ) - 3 = _ by norm_num,
          show 4 * ((1 : ℕ) : ℝ) - 1 = _ by norm_num⟩
    simp only [frameLeft, frameWidth, frameShift, IntSimplex.spatial]
    rw [ea, eb, eA, eB]
    norm_num [Real.smoothTransition.one_of_one_le]

variable {m : ℕ} {P : PointConfig m} {σ : OrientedTangSimplex (squareCell 0).len 0}
  {hI : σ.I = fun i => ((squareCell 0).I i).spatial id}

/-- A covector read along a path, at a vector. -/
theorem chartRow_dotProduct {l : ℕ} (D : PathChart l)
    (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ) (y : EuclideanThree × ℝ) (j : Fin 2) (w : Fin 3 → ℝ) :
    chartRow D r y j ⬝ᵥ w = r (boxTotal D y) j ⬝ᵥ fun i => pathFactor D y i * w i :=
  Finset.sum_congr rfl fun i _ => by simp only [chartRow]; ring

/-- **The turned configuration.**  Along such a path the turned family is the configuration turned
by the angles `2π κ`, with their fields up to positive factors of the tangents. -/
theorem HasConfig.turned_fields {p : ExtSimplex 0} (hP : HasConfig σ p 0 P) {D : PathChart 1}
    {κ : ℝ → ℝ} (hκ : IsSquarePath D κ) (hD : IsPathChart (turnedFamily σ hI).I D) :
    let Γ := P.turned (fun h => 2 * π * κ h) (contDiff_const.mul hκ.smooth)
    chartFamily D (turnedFamily σ hI).M = Γ.graphSet (Ioo (-1) 2) ∧
      ∀ y ∈ chartFamily D (turnedFamily σ hI).M,
        (∃ c : ℝ, 0 < c ∧ Γ.field Γ.velocity y = c • readTangent (turnedFamily σ hI) D y ∧
          (Real.cos (2 * π * κ (height y.1)) = 1 → Real.sin (2 * π * κ (height y.1)) = 0 →
            c = 1)) ∧
          Γ.field Γ.normalVector y = readFraming (turnedFamily σ hI) D y := by
  intro Γ
  set τ := turnedFamily σ hI
  set D₀ := restAt σ.I p 0
  have hP' : P.IsAlong (Ioo (-1) 2) (chartFamily D₀ σ.M) (readTangent σ D₀) (readFraming σ D₀) :=
    hP
  have e0 : ∀ y, D₀.level y = -2 ∧ ∀ j, D₀.left j y = -1 ∧ D₀.width j y = 2 := fun y => by
    simp only [D₀, restAt, hI]
    exact squareFrame id p
  have hbox₀ : ∀ y, boxTotal D₀ y = (0, squareCoord (y.1 0, y.1 1) (-2), p) := fun y => by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> simp [boxTotal, boxCoord, squareCoord, e0] <;> ring
  have hbox : ∀ y, boxTotal D y =
      (0, squareCoord (y.1 0, y.1 1) (-2), D.point (paramHeight y)) := fun y => by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> simp [boxTotal, boxCoord, squareCoord, hκ.level, hκ.left, hκ.width] <;> ring
  have hf : ∀ y, pathFactor D y = ![2, 1, 0] ∧ pathFactor D₀ y = ![2, 1, 0] := fun y => by
    constructor <;> funext i <;> fin_cases i <;> simp [pathFactor, hκ.speed, hκ.width, e0]
    all_goals rfl
  have hangle : ∀ y : EuclideanThree × ℝ,
      turnAngle (D.point (paramHeight y)) = -(2 * π * κ (height y.1)) := fun y => by
    rw [turnAngle, hκ.point]
    rfl
  -- the points of the turned family
  set pt : EuclideanThree × ℝ → SpacePoint 1 := fun y =>
    (squareCoord (y.1 0, y.1 1) (-2), D.point (paramHeight y))
  have hover : ∀ y, TubeMap.over (J := squareCell 1) OrderHom.id (boxTotal D y) = pt y := fun y =>
    Prod.ext (congrArg (fun z : Total 0 3 1 => z.2.1) (hbox y)) (ExtSimplex.map_id _)
  have himage : ∀ y, pt y ∈ (squareCell 1).tubeSpace →
      Total.map (OrderHom.const (Fin 2) (0 : Fin 1))
          (TubeMap.imagePoint fullTurn OrderHom.id (boxTotal D y)) =
        (0, squareCoord (turnBox (-(2 * π * κ (height y.1))) (y.1 0, y.1 1)) (-2), p) :=
    fun y hy => by
    refine Prod.ext rfl (Prod.ext ?_ (extSimplex_zero_subsingleton _ _))
    refine ((congrArg fullTurnMap (hover y)).trans (fullTurnMap_of_mem hy)).trans ?_
    show turnSquare (squareCoord _ (-2)) (turnAngle (D.point (paramHeight y))) = _
    rw [hangle, turnSquare_squareCoord]
  have hmemτ : ∀ y, boxTotal D y ∈ τ.M ↔ pt y ∈ (squareCell 1).tubeSpace ∧
      ((0, squareCoord (turnBox (-(2 * π * κ (height y.1))) (y.1 0, y.1 1)) (-2), p) :
        Total 0 3 0) ∈ σ.M := fun y =>
    ⟨fun h => ⟨hover y ▸ h.1,
      himage y (hover y ▸ h.1) ▸ h.2⟩,
    fun h => ⟨(hover y).symm ▸ h.1, (himage y h.1).symm.subst (motive := (· ∈ σ.M)) h.2⟩⟩
  have hcore : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioo (-1 : ℝ) 2 → ∀ q : ℝ × ℝ,
      ((0, squareCoord q (-2), p) : Total 0 3 0) ∈ σ.M ↔ ∃ i, q = P.point i := fun y hy q => by
    have h := hP'.1 (toBox.symm (q.1, q.2, height y.1), y.2) (by simpa [← toBox_snd_snd] using hy)
    have hm : (toBox.symm (q.1, q.2, height y.1), y.2) ∈ chartFamily D₀ σ.M ↔
        ((0, squareCoord q (-2), p) : Total 0 3 0) ∈ σ.M := by
      refine Iff.trans (and_iff_left (by simpa [← toBox_snd_snd] using hy)) ?_
      rw [hbox₀]
      exact Iff.rfl
    refine hm.symm.trans (h.trans (exists_congr fun i => ?_))
    simp [PointConfig.above, ← toBox_snd_snd, Prod.ext_iff]
  have hMΓ : chartFamily D τ.M = Γ.graphSet (Ioo (-1) 2) := by
    ext y
    refine ⟨fun ⟨hm, hy⟩ => ⟨hy, ?_⟩, fun ⟨hy, i, hi⟩ => ⟨(hmemτ y).2 ?_, hy⟩⟩
    · obtain ⟨hU, hm'⟩ := (hmemτ y).1 hm
      obtain ⟨i, hi⟩ := (hcore y hy _).1 hm'
      obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hU
      simp only [pt, squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      refine ⟨i, Prod.ext (toBox.injective ?_) rfl⟩
      have hq : (y.1 0, y.1 1) = turnBox (2 * π * κ (height y.1)) (P.point i) := by
        rw [← hi, turnBox_turnBox, add_neg_cancel,
          turnBox_eq_self ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1⟩ Real.cos_zero
            Real.sin_zero]
      simp [EndMoves.lift, Γ, PointConfig.turned, EndMoves.turn, ← hq]
      rfl
    · have hq : (y.1 0, y.1 1) = turnBox (2 * π * κ (height y.1)) (P.point i) := by
        have := congrArg (fun z => toBox z.1) hi
        simp only [EndMoves.lift, toBox.apply_symm_apply] at this
        exact Prod.ext (congrArg Prod.fst this :) (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) this :)
      refine ⟨mem_tubeSpace_squareCell.2 ?_, ?_⟩
      · simp only [pt, hq]
        exact ⟨(squareCoord_mem (turnBox_mem _ _) _).1, (squareCoord_mem (turnBox_mem _ _) _).2,
          by simp [squareCoord]; norm_num⟩
      · rw [hq, turnBox_neg_turnBox (P.point_mem i)]
        exact (hcore y hy _).2 ⟨i, rfl⟩
  refine ⟨hMΓ, fun y hy => ?_⟩
  obtain ⟨hy', i, hi⟩ := (hMΓ ▸ hy : y ∈ Γ.graphSet (Ioo (-1) 2))
  set h := height y.1 with hh
  set φ := 2 * π * κ h with hφ
  set y₀ : EuclideanThree × ℝ := (P.above i h, y.2) with hy₀
  have hy₀h : height y₀.1 = h := by simp [y₀, PointConfig.above, ← toBox_snd_snd]
  have hy₀M : y₀ ∈ chartFamily D₀ σ.M := (hP'.1 y₀ (hy₀h ▸ hy')).2 ⟨i, by rw [hy₀h]⟩
  obtain ⟨hv₀, hν₀⟩ := hP'.2 y₀ hy₀M (hy₀h ▸ hy') i (by rw [hy₀h])
  have hq : (y.1 0, y.1 1) = turnBox φ (P.point i) := by
    have := congrArg (fun z => toBox z.1) hi
    simp only [EndMoves.lift, toBox.apply_symm_apply] at this
    exact Prod.ext (congrArg Prod.fst this :) (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) this :)
  have hU : pt y ∈ (squareCell 1).tubeSpace := ((hmemτ y).1 hy.1).1
  set J := turnMatrix (squareCoord (turnBox φ (P.point i)) (-2)) (-φ) with hJ
  have hJy : spaceJacobian fullTurn.ψ (TubeMap.over OrderHom.id (boxTotal D y)) = J := by
    refine ((congrArg (spaceJacobian fullTurnMap) (hover y)).trans
      (spaceJacobian_fullTurnMap hU)).trans ?_
    show turnMatrix (squareCoord _ (-2)) (turnAngle (D.point (paramHeight y))) = _
    rw [hangle, hq]
  -- the rows along the path are those at the configuration after the derivative of the turn
  set R := tangleRows σ (boxTotal D₀ y₀) with hR
  have hrows : ∀ j, tangleRows τ (boxTotal D y) j = R j ᵥ* J := fun j => funext fun c => by
    have hm : TubeMap.imagePoint fullTurn OrderHom.id (boxTotal D y) ∈
        (σ.spatial (OrderHom.const (Fin 2) (0 : Fin 1))).M := hy.1.2
    have hn : τ.normal (boxTotal D y) = _ := OrientedTangSimplex.pullback_normal fullTurn
      OrderHom.id (σ.spatial (OrderHom.const (Fin 2) (0 : Fin 1)))
      (congrArg (fun I i => IntSimplex.spatial (OrderHom.const (Fin 2) (0 : Fin 1)) (I i)) hI)
      hy.1
    have himg : Total.map (OrderHom.const (Fin 2) (0 : Fin 1))
        (TubeMap.imagePoint fullTurn OrderHom.id (boxTotal D y)) = boxTotal D₀ y₀ := by
      rw [himage y hU, hbox₀, hq, turnBox_neg_turnBox (P.point_mem i)]
      congr 3
    show τ.normal _ (Pi.single c 1) j = _
    refine (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L (Pi.single c 1) j) hn).trans ?_
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply]
    rw [← tangleRows_dotProduct]
    refine (congrArg₂ (· ⬝ᵥ ·) (congrFun ((tangleRows_spatial _ σ hm).trans
      (congrArg (tangleRows σ) himg)) j) (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ =>
        A *ᵥ (Pi.single c 1 : Fin 3 → ℝ)) hJy)).trans ?_
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
  have hrow : ∀ (j : Fin 2) (w : Fin 3 → ℝ),
      chartRow D (tangleRows τ) y j ⬝ᵥ w = R j ⬝ᵥ (J *ᵥ ![2 * w 0, w 1, 0]) := fun j w => by
    rw [chartRow_dotProduct, hrows, ← Matrix.dotProduct_mulVec]
    congr 2
    funext c
    fin_cases c <;> simp [(hf y).1]
  have hrow₀ : ∀ (j : Fin 2) (w : Fin 3 → ℝ),
      chartRow D₀ (tangleRows σ) y₀ j ⬝ᵥ w = R j ⬝ᵥ ![2 * w 0, w 1, 0] := fun j w => by
    rw [chartRow_dotProduct]
    congr 1
    funext c
    fin_cases c <;> simp [(hf y₀).2]
  have hflat : ∀ j : Fin 2, chartRow D (tangleRows τ) y j 2 = 0 ∧
      chartRow D₀ (tangleRows σ) y₀ j 2 = 0 := fun j => by
    simp [chartRow, (hf y).1, (hf y₀).2]
  have hr := isNormalRows_tangleRows τ
  have hr₀ := isNormalRows_tangleRows σ
  have hD₀ : IsPathChart σ.I D₀ := (isReading_restAt σ.I p 0).toIsPathChart
  set a := chartRow D (tangleRows τ) y 0 with ha
  set b := chartRow D (tangleRows τ) y 1 with hb
  set a₀ := chartRow D₀ (tangleRows σ) y₀ 0 with ha₀
  set b₀ := chartRow D₀ (tangleRows σ) y₀ 1 with hb₀
  have hflat' : a 2 = 0 ∧ b 2 = 0 := ⟨(hflat 0).1, (hflat 1).1⟩
  have hfv : Γ.field Γ.velocity y = Γ.velocity i (h, y.2) := by
    conv_lhs => rw [hi]
    exact Γ.field_lift _ _ _
  have hfn : Γ.field Γ.normalVector y = Γ.normalVector i (h, y.2) := by
    conv_lhs => rw [hi]
    exact Γ.field_lift _ _ _
  refine ⟨?_, ?_⟩
  · -- the orientations agree
    have hdet : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
      obtain ⟨h0, h1⟩ := squareCoord_mem (turnBox_mem φ (P.point i)) (-2)
      refine lt_of_lt_of_eq (det_turnMatrix_pos h0 h1 (-φ)) ?_
      rw [Matrix.det_fin_three]
      simp [hJ, turnMatrix]
    have hcross : (a ⨯₃ b) 2 = (J 0 0 * J 1 1 - J 0 1 * J 1 0) * (a₀ ⨯₃ b₀) 2 := by
      have hJ2 : J 2 0 = 0 ∧ J 2 1 = 0 := by simp [hJ, turnMatrix]
      simp [ha, hb, ha₀, hb₀, chartRow, hrows, (hf y).1, (hf y₀).2, cross_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three, hJ2, hR]
      ring
    have h₀ := ((hD₀.isCurveFamily rfl).unitTangent_spec (hr₀.orientsFibres hD₀ rfl) hy₀M).2
    rw [show unitTangent (chartFamily D₀ σ.M) (rowCovector D₀ (tangleRows σ)) y₀ =
      P.speed i • toBox.symm (0, 0, 1) from hv₀, map_smul] at h₀
    have hs : P.speed i * (a₀ ⨯₃ b₀) 2 = 1 := by
      simpa [rowCovector, ← ha₀, ← hb₀, toBox, PiLp.inner_apply, Fin.sum_univ_three] using h₀
    set c := J 0 0 * J 1 1 - J 0 1 * J 1 0
    have hcov : rowCovector D (tangleRows τ) y (Γ.velocity i (h, y.2)) = c := by
      have h01 : (a ⨯₃ b) 0 = 0 ∧ (a ⨯₃ b) 1 = 0 := by simp [cross_apply, hflat']
      simp [rowCovector, ← ha, ← hb, EndMoves.velocity, toBox, PiLp.inner_apply,
        Fin.sum_univ_three, h01, hcross, Γ, PointConfig.turned, EndMoves.turn]
      linear_combination c * hs
    refine ⟨c, hdet, ?_, fun hc hs' => ?_⟩
    swap
    · obtain ⟨h0, h1⟩ := squareCoord_mem (P.point_mem i) (-2)
      simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [c, hJ, turnBox_eq_self (P.point_mem i) hc hs']
      simp [turnMatrix, turnedPlane, squareCoord, hc, hs', planeToSquareDeriv_mul h0,
        planeToSquareDeriv_mul h1]
    have ht : IsTangent (chartFamily D τ.M) y (Γ.velocity i (h, y.2), 0) := by
      rw [hMΓ, ← hfv]
      exact Γ.isTangent_velocity isOpen_Ioo (hMΓ ▸ hy)
    have hu := (hD.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hD rfl) hy
      (u := c⁻¹ • Γ.velocity i (h, y.2)) (fun c' G hG => by
        rw [show ((c⁻¹ • Γ.velocity i (h, y.2), 0) : EuclideanThree × ℝ) =
          c⁻¹ • (Γ.velocity i (h, y.2), 0) by simp, map_smul, ht c' G hG, smul_zero])
      (by rw [map_smul, hcov, smul_eq_mul, inv_mul_cancel₀ hdet.ne'])
    rw [hfv, show readTangent τ D y = _ from hu.symm, smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]
  · -- the framings agree
    set w := (Γ.normalVector i (h, y.2)).ofLp with hw
    set ν := (readFraming τ D y).ofLp with hν
    obtain ⟨d0, d1, d2⟩ := hr.dot_rowFraming hD rfl hy
    obtain ⟨g0, g1, -⟩ := hr₀.dot_rowFraming hD₀ rfl hy₀M
    have hwv : w = ![(turnBoxFrame φ (P.point i) (P.frame i)).1,
        (turnBoxFrame φ (P.point i) (P.frame i)).2, 0] := by
      funext c
      fin_cases c <;> simp [hw, EndMoves.normalVector, Γ, PointConfig.turned, EndMoves.turn, toBox,
        hφ]
    have hν₀' : (rowFraming D₀ (tangleRows σ) y₀).ofLp = ![(P.frame i).1, (P.frame i).2, 0] := by
      rw [show rowFraming D₀ (tangleRows σ) y₀ = _ from hν₀]
      funext c
      fin_cases c <;> simp [toBox]
    rw [hν₀'] at g0 g1
    rw [hrow₀] at g0 g1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at g0 g1
    have e : ∀ j, chartRow D (tangleRows τ) y j ⬝ᵥ (w - ν) = 0 := fun j => by
      rw [dotProduct_sub, hrow, hwv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [turnMatrix_neg_mulVec (P.point_mem i)]
      fin_cases j
      · exact sub_eq_zero.2 (g0.trans d0.symm)
      · exact sub_eq_zero.2 (g1.trans d1.symm)
    have hne := hr.cross_ne_zero hD rfl hy
    obtain ⟨t, ht⟩ := exists_smul_cross_eq hne (e 0) (e 1)
    have h3 : (a ⨯₃ b) ⬝ᵥ (w - ν) = 0 := by
      rw [dotProduct_sub, ha, hb, d2, sub_zero]
      simp [hwv, dotProduct, Fin.sum_univ_three, cross_apply, ← ha, ← hb, hflat']
    rw [← ht, dotProduct_smul, smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at h3
    have ht0 : t = 0 := h3.resolve_right hne
    rw [ht0, zero_smul, eq_comm, sub_eq_zero] at ht
    rw [hfn]
    exact PiLp.ext (congrFun ht)

variable {p : ExtSimplex 0}

/-- The turned family has the configuration at both vertices. -/
theorem HasConfig.turnedFamily_vertex (hP : HasConfig σ p 0 P) (v : Fin 2) :
    HasConfig (turnedFamily σ hI) (ExtSimplex.vertex v) 0 P := by
  set τ := turnedFamily σ hI
  set D := restAt τ.I (ExtSimplex.vertex v) 0
  set κ : ℝ → ℝ := fun _ => (ExtSimplex.vertex v).1 1
  have hκ : IsSquarePath D κ :=
    ⟨fun _ => (squareFrame _ _).1, fun _ => rfl, fun j _ => ((squareFrame _ _).2 j).1,
      fun j _ => ((squareFrame _ _).2 j).2, fun _ => rfl, contDiff_const⟩
  have hD : IsPathChart τ.I D := (isReading_restAt τ.I _ 0).toIsPathChart
  obtain ⟨hM, hF⟩ := hP.turned_fields hκ hD
  set Γ := P.turned (fun h => 2 * π * κ h) (contDiff_const.mul hκ.smooth)
  obtain ⟨hc, hs⟩ : Real.cos (2 * π * (ExtSimplex.vertex v).1 1) = 1 ∧
      Real.sin (2 * π * (ExtSimplex.vertex v).1 1) = 0 := by
    have := turnAngle_vertex v
    simp only [turnAngle, Real.cos_neg, Real.sin_neg, neg_eq_zero] at this
    exact this
  have hΓ : ∀ i q, Γ.point i q = P.point i ∧ Γ.frame i q = P.frame i := fun i q =>
    ⟨turnBox_eq_self (P.point_mem i) hc hs, turnBoxFrame_eq_self (P.point_mem i) hc hs _⟩
  have hl : ∀ i q, Γ.lift i q = (P.above i q.1, q.2) := fun i q => by
    simp [EndMoves.lift, PointConfig.above, hΓ i q]
  refine ⟨fun y hy => ?_, fun y hy hh i hi => ?_⟩
  · show y ∈ chartFamily (D.rest (0, 0)) τ.M ↔ _
    rw [show D.rest (0, 0) = D from rfl, hM]
    refine (and_iff_right hy).trans (exists_congr fun i => ?_)
    rw [hl]
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
  · obtain ⟨⟨c, -, hv, hc1⟩, hn⟩ := hF y hy
    have hyl : y = Γ.lift i (height y.1, y.2) :=
      (Prod.ext hi rfl : y = (P.above i (height y.1), y.2)).trans (hl i (height y.1, y.2)).symm
    have hv' : Γ.field Γ.velocity y = P.speed i • toBox.symm (0, 0, 1) := by
      conv_lhs => rw [hyl, EndMoves.field_lift]
      exact EndMoves.velocity_of_const (fun z => (hΓ i (z, y.2)).1) _
    have hn' : Γ.field Γ.normalVector y = toBox.symm ((P.frame i).1, (P.frame i).2, 0) := by
      conv_lhs => rw [hyl, EndMoves.field_lift]
      simp [EndMoves.normalVector, hΓ i]
    refine ⟨?_, hn.symm.trans hn'⟩
    show readTangent τ D y = _
    rw [hv', hc1 hc hs, one_smul] at hv
    exact hv.symm

/-- **The class of the full turn is the twist.** -/
theorem HasConfig.joinsPlaces_turnedFamily (hP : HasConfig σ p 0 P) (S : Straightening P) :
    JoinsPlaces (turnedFamily σ hI) (ExtSimplex.vertex 0) (ExtSimplex.vertex 1) 0 0 S S
      (FT.twist.hom.app (S.word : FT)) := by
  set τ := turnedFamily σ hI
  obtain ⟨f, hf⟩ := (hP.turnedFamily_vertex 0).exists_joinsPlaces le_rfl
    (hP.turnedFamily_vertex 1) S S
  set st : ℝ → ℝ := fun t => step (fun _ => 8) (fun _ => 5 / 2) (0, t)
  set D := placeSweep τ.I (ExtSimplex.vertex 0) (ExtSimplex.vertex 1) 0 0
  have hst : ∀ q : ℝ × ℝ, step (fun _ => 8) (fun _ => 5 / 2) q = st q.2 := fun q => rfl
  have hκ : IsSquarePath D st := by
    refine ⟨fun q => ?_, fun q => ?_, fun j q => ?_, fun j q => ?_, fun q => ?_,
      isWindow_move.smooth_step.1.comp (contDiff_const.prodMk contDiff_id)⟩
    · simp only [D, placeSweep, sweep, Matrix.cons_val, sub_self, zero_mul, add_zero]
      exact (squareFrame _ _).1
    · simp [D, placeSweep, sweep]
    · exact ((squareFrame _ _).2 j).1
    · exact ((squareFrame _ _).2 j).2
    · simp [D, placeSweep, sweep, wayPoint, ExtSimplex.vertex, hst]
  obtain ⟨hM, hF⟩ := hP.turned_fields hκ hf.1.toIsPathChart
  have key := hf.2.eq_twist (φ := fun h => 2 * π * st h) (contDiff_const.mul hκ.smooth)
    (fun h hh => by simp [st, (isWindow_move.step_before hh.le).2])
    (fun h hh => by simp [st, (isWindow_move.step_after hh.le).2])
    (fun x _ => by rw [hM])
    (fun x hx _ => by
      obtain ⟨⟨c, hc, hv, -⟩, hn⟩ := hF _ hx
      exact ⟨⟨c, hc, hv⟩, 0, by rw [zero_smul, add_zero]; exact hn⟩)
  exact key ▸ hf

end HigherFusion.Ribbon
