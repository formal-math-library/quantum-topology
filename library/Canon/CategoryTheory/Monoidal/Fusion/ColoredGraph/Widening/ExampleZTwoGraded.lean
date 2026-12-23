import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph.Sanity

namespace ZTwoGradedExample

open CategoryTheory MonoidalCategory SphericalGraph SkeletalVecG SphericalGraph.VecGRT
open scoped SkeletalVecG

/-- The odd line `1 ∈ ℤ/2` of `ℤ/2`-graded vector spaces. -/
def oddLine : SkVec (ZMod 2) ℚ := (1 : ZMod 2)

/-- The odd line is self-dual, `ᘁ1 = -1 = 1` in `ℤ/2`, and it is not the unit `0`. -/
theorem oddLine_dual_eq :
    toG (ᘁoddLine : SkVec (ZMod 2) ℚ) = toG oddLine ∧ toG oddLine ≠ (0 : ZMod 2) := by
  decide

/-- A Reshetikhin–Turaev evaluation on `ℤ/2`-graded lines over `ℚ` (trivial associator, pivotal
structure `1`): `Z_RT(Γ)` is the product of the scalars of the vertex coupons. It is the evaluation on `Vec_G` at `G = ℤ/2`; every law of `RTEvaluation` is proved there.
Catalogue: qt-con-reshetikhin-turaev-evaluation-of-a-colored-graph. -/
noncomputable def rtEvaluationVecZ2 : RTEvaluation (SkVec (ZMod 2) ℚ) ℚ pivot :=
  vecRTEvaluation (ZMod 2) ℚ

/-- The colours of the theta graph: the edges `{0, 3}`, `{1, 5}`, `{2, 4}` carry odd, odd, even,
read at their outgoing darts `0`, `1`, `2` (and written at both darts of each edge). -/
def thetaColorZ2 : Fin 6 → SkVec (ZMod 2) ℚ :=
  ![(1 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2)]

/-- At every dart of the theta graph coloured odd, odd, even, the legs sum to `0` in `ℤ/2`. -/
theorem thetaZ2_legs_sum (h : Fin 6) :
    toG (tensorList (thetaGraph.signedColors thetaColorZ2 h)) = (0 : ZMod 2) := by
  unfold signedColors
  rw [thetaGraph_minimalPeriod]
  revert h
  decide

/-- The theta graph with the odd edge `{1, 5}` reversed, coloured the same: the legs still sum to
`0` at every dart, since the odd line is its own dual. -/
theorem thetaRevZ2_legs_sum (h : Fin 6) :
    toG (tensorList (thetaGraphRev.signedColors thetaColorZ2 h)) = (0 : ZMod 2) := by
  unfold signedColors
  rw [show thetaGraphRev.rotation = thetaGraph.rotation from rfl, thetaGraph_minimalPeriod]
  revert h
  decide

/-- The theta graph coloured odd, odd, even, with start darts `0` at `A` and `3` at `B`. -/
def thetaColoringZ2 : thetaGraph.Coloring (SkVec (ZMod 2) ℚ) :=
  Coloring.ofLabel thetaGraph thetaVertex 6 (by decide) (by decide) thetaColorZ2
    (fun h => decide (h = 0 ∨ h = 3)) (by decide) (by decide)

/-- The theta graph with the odd edge `{1, 5}` reversed, coloured odd, odd, even, with start darts
`0` and `3`. -/
def thetaRevColoringZ2 : thetaGraphRev.Coloring (SkVec (ZMod 2) ℚ) :=
  Coloring.ofLabel thetaGraphRev thetaVertex 6 (by decide) (by decide) thetaColorZ2
    (fun h => decide (h = 0 ∨ h = 3)) (by decide) (by decide)

/-- The coupons of the theta graph coloured odd, odd, even: the scalar `a` at `A` and `b` at `B`,
in `⟨legs⟩ = Hom(0, 0) = ℚ`. -/
noncomputable def thetaCouponZ2 (a b : ℚ) : thetaGraph.Coupons thetaColoringZ2 :=
  fun h _ => mk' (if h.val < 3 then a else b) fun hne => absurd (thetaZ2_legs_sum h).symm hne

/-- The coupons of the reversed theta graph: the scalar `a` at `A` and `b` at `B`. -/
noncomputable def thetaRevCouponZ2 (a b : ℚ) : thetaGraphRev.Coupons thetaRevColoringZ2 :=
  fun h _ => mk' (if h.val < 3 then a else b) fun hne => absurd (thetaRevZ2_legs_sum h).symm hne

/-- The theta graph coloured odd, odd, even with coupons `a` at `A` and `b` at `B` evaluates to
`a * b`. -/
theorem rtEvaluationVecZ2_theta (a b : ℚ) :
    val (rtEvaluationVecZ2.eval thetaGraph thetaColoringZ2 (thetaCouponZ2 a b)) = a * b := by
  show ∏ᶠ h, couponValue ℚ thetaGraph thetaColoringZ2 (thetaCouponZ2 a b) h = a * b
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  show a * 1 * 1 * b * 1 * 1 = a * b
  rw [mul_one, mul_one, mul_one, mul_one]

/-- Reversing the odd edge `{1, 5}` leaves the value `a * b`: the odd line is self-dual. -/
theorem rtEvaluationVecZ2_thetaRev (a b : ℚ) :
    val (rtEvaluationVecZ2.eval thetaGraphRev thetaRevColoringZ2 (thetaRevCouponZ2 a b)) =
      a * b := by
  show ∏ᶠ h, couponValue ℚ thetaGraphRev thetaRevColoringZ2 (thetaRevCouponZ2 a b) h = a * b
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  show a * 1 * 1 * b * 1 * 1 = a * b
  rw [mul_one, mul_one, mul_one, mul_one]

/-- Not the value `1`: the theta graph coloured odd, odd, even with coupons `2` and `3` evaluates to
`6`, and with coupons `1` and `0` to `0`. -/
theorem rtEvaluationVecZ2_theta_values :
    val (rtEvaluationVecZ2.eval thetaGraph thetaColoringZ2 (thetaCouponZ2 2 3)) = 6 ∧
      val (rtEvaluationVecZ2.eval thetaGraph thetaColoringZ2 (thetaCouponZ2 1 0)) = 0 := by
  rw [rtEvaluationVecZ2_theta, rtEvaluationVecZ2_theta]
  norm_num

/-- The one-loop flower coloured by the odd line with coupon `x ∈ ⟨1, ᘁ1⟩ = ℚ` evaluates to `x`. -/
theorem rtEvaluationVecZ2_flower (x : ℚ) :
    val (rtEvaluationVecZ2.eval flowerGraph (flowerColoring oddLine) (flowerCoupon oddLine x)) =
      x := by
  show ∏ᶠ h, couponValue ℚ flowerGraph (flowerColoring oddLine) (flowerCoupon oddLine x) h = x
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
  show x * 1 = x
  exact mul_one x

end ZTwoGradedExample
