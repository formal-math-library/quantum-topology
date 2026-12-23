import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.CobordismProgram.Retract.Cells
import Canon.Lemmas.CobordismProgram.Retract.Double

/-!
# The crossing and the double of the half-interval as wall cells

Two heights of wall cells: `moving`, which at the time `0` is `y² + 1/2` and at the time `1` has
its minimum `-1` at `y = -1`, and `straight`, which goes from that to the line `y + 1/2`.  The
double of the graph of the half-interval is a cell of the first, the graph of the crossing is a
cell of the second.

## Main definitions

* `CobordismProgram.Retract.moving`, `CobordismProgram.Retract.straight`: the two heights.

## Main results

* `CobordismProgram.Retract.graphInf_graphBox_eq_cellGraph`: the crossing is a cell.
* `CobordismProgram.Retract.doubleGraph_cellGraph`: the double of the crossing is a cell.
-/

open Bundle HigherBord

namespace CobordismProgram.Retract

open Fold
open scoped ContDiff

noncomputable section

variable {n : ℕ} {k : Fin (n + 1) → ℕ}

/-- The height `(1 + τ/2) y² + 3 τ y + 1/2`. -/
def moving : Profile where
  toFun τ y := (1 + τ / 2) * y ^ 2 + 3 * τ * y + 1 / 2
  slope τ y := (2 + τ) * y + 3 * τ
  contDiff := by fun_prop
  continuous_slope := by fun_prop
  hasDerivAt τ y :=
    ((((hasDerivAt_id y).pow 2).const_mul (1 + τ / 2)).add
      ((hasDerivAt_id y).const_mul (3 * τ))).add_const (1 / 2 : ℝ) |>.congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)

/-- The height `(1 - τ) (3/2 y² + 3 y + 1/2) + τ (y + 1/2)`. -/
def straight : Profile where
  toFun τ y := (1 - τ) * (3 / 2 * y ^ 2 + 3 * y + 1 / 2) + τ * (y + 1 / 2)
  slope τ y := (1 - τ) * (3 * y + 3) + τ
  contDiff := by fun_prop
  continuous_slope := by fun_prop
  hasDerivAt τ y :=
    (((((hasDerivAt_id y).pow 2).const_mul (3 / 2 : ℝ)).add
      ((hasDerivAt_id y).const_mul 3)).add_const (1 / 2 : ℝ) |>.const_mul (1 - τ)).add
        (((hasDerivAt_id y).add_const (1 / 2 : ℝ)).const_mul τ) |>.congr_deriv
          (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)

/-- The values of the first height. -/
@[simp]
theorem moving_toFun (τ y : ℝ) : moving.toFun τ y = (1 + τ / 2) * y ^ 2 + 3 * τ * y + 1 / 2 :=
  rfl

/-- The slopes of the first height. -/
@[simp]
theorem moving_slope (τ y : ℝ) : moving.slope τ y = (2 + τ) * y + 3 * τ :=
  rfl

/-- The values of the second height. -/
@[simp]
theorem straight_toFun (τ y : ℝ) :
    straight.toFun τ y = (1 - τ) * (3 / 2 * y ^ 2 + 3 * y + 1 / 2) + τ * (y + 1 / 2) :=
  rfl

/-- The slopes of the second height. -/
@[simp]
theorem straight_slope (τ y : ℝ) : straight.slope τ y = (1 - τ) * (3 * y + 3) + τ :=
  rfl

/-- The lift of the frame of slope one along a fold of multiplier `c` is the frame of slope
`c`. -/
theorem liftVec_cellFrame (c : ℝ) (i : Fin (n + 1)) :
    liftVec (vecCoord 0 (n + 1)) (vecUnit 0 (n + 1)) c (cellFrame n 1) i = cellFrame n c i := by
  have h0 : ∀ j : Fin n, vecCoord 0 (n + 1) (cellFrame n 1 j.castSucc) = 0 := fun j => by
    simp [vecCoord]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h1 : vecCoord 0 (n + 1) (cellFrame n 1 (Fin.last n)) = 1 := by
      norm_num [vecCoord]
    have hS : sqSum (vecCoord 0 (n + 1)) (cellFrame n 1) = 1 := by
      rw [sqSum, Fin.sum_univ_castSucc]
      simp only [h0, h1, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
    have hg : grad (vecCoord 0 (n + 1)) (cellFrame n 1) = cellFrame n 1 (Fin.last n) := by
      rw [grad, Fin.sum_univ_castSucc]
      simp only [h0, h1, zero_smul, Finset.sum_const_zero, zero_add, one_smul]
    have hp : ∀ a : ℝ, 0 ≤ a → pushVec (vecCoord 0 (n + 1)) (vecUnit 0 (n + 1)) a (cellFrame n 1)
        (Fin.last n) = (2 / (1 + a)) • ((fun _ : Fin 1 => (1 : ℝ)), Pi.single 0 a) := fun a ha => by
      have ha' : 1 + a ≠ 0 := by positivity
      rw [pushVec, coef, h1, hS, hg]
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · norm_num [vecUnit, Fin.fin_one_eq_zero q]
        field_simp
        ring
      · rcases eq_or_ne q 0 with rfl | hq
        · norm_num [vecUnit]
          field_simp
          ring
        · norm_num [vecUnit, hq]
    rw [cellFrame_last, liftVec]
    split
    next hc => rw [hp c hc, abs_of_nonneg hc]
    next hc =>
      rw [hp (-c) (by linarith), abs_of_neg (not_le.1 hc), placeSign, if_pos rfl, flipVec]
      have hc' : 1 + -c ≠ 0 := by linarith
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · simp [vecCoord, vecUnit, Fin.fin_one_eq_zero q]
        ring
      · rcases eq_or_ne q 0 with rfl | hq
        · simp [vecUnit]
        · simp [vecUnit, hq]
  · rw [liftVec_of_apply_eq_zero (Fin.castSucc_lt_last j).ne (h0 j), cellFrame_castSucc,
      cellFrame_castSucc]

variable (I : ∀ i, IntSimplex (k i) 0)

/-- The graph of `x₀ = t₀ - 1/2` with the frame `∂_1, …, ∂_n, ∂_0` is a cell. -/
theorem graphInf_graphBox_eq_cellGraph
    (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hg : ∀ i, g (Pi.single (finRotate (n + 1) i) 1) = EuclideanSpace.single i 1) :
    (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) I (ContinuousLinearMap.proj 0)
      (1 / 2) PUnit.unit g).graphInf = cellGraph I (fun _ => 1) straight Set.univ := by
  set σ := StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) I (ContinuousLinearMap.proj 0)
    (1 / 2) PUnit.unit g
  have hsymm : ∀ i, g.symm (EuclideanSpace.single i 1) = Pi.single (finRotate (n + 1) i) 1 :=
    fun i => by rw [← hg i, g.symm_apply_apply]
  have hF : ∀ x i, frame σ x i = cellFrame n 1 i := fun x i => by
    show ((fun _ => g.symm (EuclideanSpace.single i 1) 0), g.symm (EuclideanSpace.single i 1)) = _
    rw [hsymm]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last, cellFrame_last]
      refine Prod.ext ?_ ?_ <;> norm_num
    · rw [finRotate_apply, Fin.coeSucc_eq_succ, cellFrame_castSucc,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
      rfl
  ext z
  simp only [mem_graphInf_iff, hF, cellGraph, Set.mem_ofPred_eq, ExtSimplex.stepTime_one,
    straight_slope, straight_toFun, sub_self, zero_mul, zero_add, one_mul, Set.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hbox, hx⟩, h₁, h₂⟩
    have h0 : z.1.1.1 0 = x.1 0 := by rw [h₁]; simp [Total.toInf, extendZero]
    have hs : z.1.1.2 = x.2 := by rw [h₁]; rfl
    refine ⟨?_, hs ▸ hbox, ?_, h₂⟩
    · rw [h0, h₁]
      exact congrArg (extendZero 1) (funext fun q => by rw [Fin.fin_one_eq_zero q])
    · rw [h0, hs]
      have hx' : x.1 0 = x.2.1 0 - 1 / 2 := hx
      linarith
  · rintro ⟨h₁, h₂, h₄, h₅⟩
    refine ⟨⟨(fun _ => z.1.1.1 0, z.1.1.2), h₂, ?_⟩, Prod.ext h₁ rfl, h₅⟩
    show z.1.1.1 0 = z.1.1.2.1 0 - 1 / 2
    linarith

/-- The double of the line is the parabola. -/
theorem doubleGraph_cellGraph :
    doubleGraph (cellGraph I (fun _ => 1) straight Set.univ) =
      cellGraph I (fun _ => 0) moving Set.univ := by
  ext z
  have hsum : ∀ (a : Fin (n + 1) → ℝ), (∑ i, a i • liftVec (coordInf (n + 1)) (unitInf (n + 1))
      (z.1.1.1 0 + z.1.1.1 0) (fun j => extendZeroProd 1 (n + 1) (cellFrame n 1 j)) i) =
      extendZeroProd 1 (n + 1) (∑ i, a i • cellFrame n (z.1.1.1 0 + z.1.1.1 0) i) := fun a => by
    rw [← extendZeroProd_sum_liftVec (r := 0)]
    simp only [liftVec_cellFrame]
  have hexp : extendZero 1 (fun _ => z.1.1.1 0 * z.1.1.1 0) =
      Function.update (extendZero 1 fun _ => z.1.1.1 0) 0 (z.1.1.1 0 * z.1.1.1 0) := by
    rw [← extendZero_update (r := 0)]
    exact congrArg (extendZero 1) (funext fun q => by rw [Fin.fin_one_eq_zero q]; simp)
  have hc : z.1.1.1 0 + z.1.1.1 0 = moving.slope 0 (z.1.1.1 0) := by simp; ring
  simp only [doubleGraph, foldGraph, cellGraph, Set.mem_ofPred_eq, ExtSimplex.stepTime_one,
    ExtSimplex.stepTime_zero, Set.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, hz⟩
    have he' : e = fun j => extendZeroProd 1 (n + 1) (cellFrame n 1 j) := funext fun j => by
      have h := (he j).2.2.2
      simpa [frameTriple, frameCoord, pushPt, PiLp.single_apply, ite_smul] using h
    obtain ⟨h₁, h₂, h₄, -⟩ := he 0
    simp only [frameTriple, pushPt, Function.update_self] at h₁ h₂ h₄
    refine ⟨?_, h₂, ?_, ?_⟩
    · rw [hexp] at h₁
      calc z.1.1.1 = Function.update (Function.update z.1.1.1 0 (z.1.1.1 0 * z.1.1.1 0)) 0
            (z.1.1.1 0) := by rw [Function.update_idem, Function.update_eq_self]
        _ = Function.update (Function.update (extendZero 1 fun _ => z.1.1.1 0) 0
            (z.1.1.1 0 * z.1.1.1 0)) 0 (z.1.1.1 0) := by rw [h₁]
        _ = Function.update (extendZero 1 fun _ => z.1.1.1 0) 0 (z.1.1.1 0) :=
            Function.update_idem ..
        _ = _ := Function.update_eq_self_iff.2
            (extendZero_one_zero fun _ => z.1.1.1 0).symm
    · simp at h₄ ⊢
      linarith
    · rw [← hc, hz, he']
      exact hsum _
  · rintro ⟨h₁, h₂, h₄, h₅⟩
    refine ⟨fun j => extendZeroProd 1 (n + 1) (cellFrame n 1 j), fun j => ⟨?_, h₂, ?_, ?_⟩, ?_⟩
    · simp only [frameTriple, pushPt, Function.update_self]
      rw [hexp, ← h₁]
    · simp only [frameTriple, pushPt, Function.update_self]
      simp at h₄ ⊢
      linarith
    · simp [frameTriple, frameCoord, PiLp.single_apply, ite_smul]
    · rw [← hc] at h₅
      exact h₅.trans (hsum _).symm

end

end CobordismProgram.Retract
