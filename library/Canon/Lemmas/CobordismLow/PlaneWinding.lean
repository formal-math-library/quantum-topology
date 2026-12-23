import Canon.Lemmas.CobordismLow.Turning
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Windings along an isotopy of the plane

Let `f` be the end of a compactly supported isotopy `G` of the plane. While the isotopy runs, the
differential at a point turns, and so does the vector between two moving points. At points near
which `f` is the identity these turns are integers; the second is symmetric in the two points.
They determine how much the winding of a framing of a plane with holes changes along an arc
between two such points when the framing is pulled back by `f`.

## Main definitions

* `CobordismLow.PlaneIsotopy`: a compactly supported isotopy of the plane.
* `CobordismLow.PlaneIsotopy.pointTurn`: the turning of the differential at a point.
* `CobordismLow.PlaneIsotopy.pairTurn`: the turning of the vector between two points.

## Main results

* `CobordismLow.PlaneIsotopy.pairTurn_comm`: symmetry.
* `CobordismLow.PlaneIsotopy.pairTurn_eq_pointTurn`: the turn of two nearby fixed points.
* `CobordismLow.PlaneIsotopy.winding_coframe_sub`: the same for coframings.
-/

open Set Topology Filter Complex MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

/-- An isotopy of the plane, smooth in the time and the point together, which starts at the
identity, consists of injective maps with injective differentials and fixes every point outside a
disc. -/
structure PlaneIsotopy where
  /-- The maps of the isotopy. -/
  toFun : ℝ → ℂ → ℂ
  /-- The radius of a disc outside which nothing moves. -/
  radius : ℝ
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ toFun p.1 p.2
  zero_apply : ∀ z, toFun 0 z = z
  injective : ∀ t, Function.Injective (toFun t)
  injective_fderiv : ∀ t z, Function.Injective (fderiv ℝ (toFun t) z)
  eq_of_radius_lt : ∀ t z, radius < ‖z‖ → toFun t z = z

namespace PlaneIsotopy

variable (G : PlaneIsotopy) {x y z : ℂ}

/-- The number of turns of the differential at `x`, applied to a horizontal vector, while the
isotopy runs. -/
def pointTurn (x : ℂ) : ℝ :=
  winding (fun t ↦ fderiv ℝ (G.toFun t) x 1) 0 1

/-- The number of turns of the vector from the image of `y` to that of `x` while the isotopy
runs. -/
def pairTurn (x y : ℂ) : ℝ :=
  winding (fun t ↦ G.toFun t x - G.toFun t y) 0 1

/-- The isotopy is continuous in the time and the point together. -/
theorem continuous_toFun : Continuous fun p : ℝ × ℂ ↦ G.toFun p.1 p.2 :=
  G.contDiff.continuous

/-- Each map of the isotopy is smooth. -/
theorem contDiff_toFun (t : ℝ) : ContDiff ℝ ∞ (G.toFun t) :=
  G.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The differential applied to a vector is continuous in all three arguments. -/
theorem continuous_fderiv_apply :
    Continuous fun p : (ℝ × ℂ) × ℂ ↦ fderiv ℝ (G.toFun p.1.1) p.1.2 p.2 := by
  have e : ∀ t z v, fderiv ℝ (G.toFun t) z v =
      fderiv ℝ (fun p : ℝ × ℂ ↦ G.toFun p.1 p.2) (t, z) (0, v) := fun t z v ↦ by
    have h := ((G.contDiff.differentiable (by simp)) (t, z)).hasFDerivAt.comp z
      ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    change fderiv ℝ ((fun p : ℝ × ℂ ↦ G.toFun p.1 p.2) ∘ Prod.mk t) z v = _
    rw [h.fderiv]
    simp
  simp only [e]
  exact ((G.contDiff.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    (continuous_const.prodMk continuous_snd)

/-- The differential of the isotopy kills no nonzero vector. -/
theorem fderiv_apply_ne_zero (t : ℝ) (x : ℂ) {v : ℂ} (hv : v ≠ 0) :
    fderiv ℝ (G.toFun t) x v ≠ 0 := fun h ↦
  hv (G.injective_fderiv t x (h.trans (map_zero _).symm))

/-- At time zero the differential is the identity. -/
theorem fderiv_zero_apply (x v : ℂ) : fderiv ℝ (G.toFun 0) x v = v := by
  rw [show G.toFun 0 = id from funext G.zero_apply, fderiv_id]
  rfl

/-- Different points stay apart. -/
theorem sub_ne_zero_of_ne (h : x ≠ y) (t : ℝ) : G.toFun t x - G.toFun t y ≠ 0 :=
  sub_ne_zero.2 fun e ↦ h (G.injective t e)

/-- The vector between two moving points is continuous. -/
theorem continuous_pair (x y : ℂ) : Continuous fun t ↦ G.toFun t x - G.toFun t y :=
  (G.continuous_toFun.comp (continuous_id.prodMk continuous_const)).sub
    (G.continuous_toFun.comp (continuous_id.prodMk continuous_const))

/-- The turn of a pair does not depend on the order of the two points. -/
theorem pairTurn_comm (h : x ≠ y) : G.pairTurn x y = G.pairTurn y x := by
  have := winding_const_mul (a := 0) (b := 1) (z := -1) (by norm_num) (G.continuous_pair y x)
    (G.sub_ne_zero_of_ne h.symm)
  simpa [pairTurn, neg_sub] using this

/-- Where the end of the isotopy is the identity nearby, its differential is the identity. -/
theorem fderiv_one_apply (h : G.toFun 1 =ᶠ[𝓝 x] id) (v : ℂ) :
    fderiv ℝ (G.toFun 1) x v = v := by
  rw [h.fderiv_eq, fderiv_id]
  rfl

/-- The turn at a point where the end of the isotopy is the identity is an integer. -/
theorem pointTurn_eq_intCast (h : G.toFun 1 =ᶠ[𝓝 x] id) : ∃ n : ℤ, G.pointTurn x = n :=
  winding_eq_intCast
    (G.continuous_fderiv_apply.comp ((continuous_id.prodMk continuous_const).prodMk
        continuous_const))
    (fun t ↦ G.fderiv_apply_ne_zero t x one_ne_zero)
    (by rw [G.fderiv_zero_apply, G.fderiv_one_apply h])

/-- The turn of two fixed points is an integer. -/
theorem pairTurn_eq_intCast (hx : G.toFun 1 x = x) (hy : G.toFun 1 y = y) (h : x ≠ y) :
    ∃ n : ℤ, G.pairTurn x y = n :=
  winding_eq_intCast (G.continuous_pair x y) (G.sub_ne_zero_of_ne h)
    (by simp [G.zero_apply, hx, hy])

/-- A point far away does not turn. -/
theorem pointTurn_eq_zero (hx : G.radius < ‖x‖) : G.pointTurn x = 0 := by
  have h : ∀ t, G.toFun t =ᶠ[𝓝 x] id := fun t ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with w hw
    exact G.eq_of_radius_lt t w hw
  rw [pointTurn, show (fun t ↦ fderiv ℝ (G.toFun t) x 1) = fun _ ↦ (1 : ℂ) from
    funext fun t ↦ by rw [(h t).fderiv_eq, fderiv_id]; rfl]
  exact winding_const one_ne_zero

/-- The disc outside which nothing moves is carried into itself. -/
theorem norm_toFun_le (hx : ‖x‖ ≤ G.radius) (t : ℝ) : ‖G.toFun t x‖ ≤ G.radius := by
  by_contra h
  rw [not_le] at h
  exact h.not_ge (by rwa [G.injective t (G.eq_of_radius_lt t _ h)])

/-- A point far away and a point fixed by the end of the isotopy do not turn about each other. -/
theorem pairTurn_eq_zero (hx : max G.radius ‖y‖ < ‖x‖) (h1 : G.toFun 1 y = y) :
    G.pairTurn x y = 0 := by
  have hne : x ≠ 0 := fun e ↦ by
    have h := (le_max_right G.radius ‖y‖).trans_lt hx
    rw [e, norm_zero] at h
    linarith [norm_nonneg y]
  have hy : ∀ t, ‖G.toFun t y‖ < ‖x‖ := fun t ↦ by
    rcases le_or_gt ‖y‖ G.radius with h | h
    · exact (G.norm_toFun_le h t).trans_lt ((le_max_left _ _).trans_lt hx)
    · rw [G.eq_of_radius_lt t y h]
      exact (le_max_right _ _).trans_lt hx
  have hxy : x ≠ y := fun e ↦ ((le_max_right G.radius ‖y‖).trans_lt hx).ne (by rw [e])
  have hfix : ∀ t, G.toFun t x = x := fun t ↦
    G.eq_of_radius_lt t x ((le_max_left _ _).trans_lt hx)
  set γ : ℝ → ℂ := fun t ↦ starRingEnd ℂ x * (G.toFun t x - G.toFun t y)
  have hγ : winding γ 0 1 = G.pairTurn x y :=
    winding_const_mul (by simpa using hne) (G.continuous_pair x y) (G.sub_ne_zero_of_ne hxy)
  have hre : ∀ t, 0 < (γ t).re := fun t ↦ by
    have h1 : (starRingEnd ℂ x * G.toFun t y).re ≤ ‖x‖ * ‖G.toFun t y‖ := by
      refine (re_le_norm _).trans ?_
      simp
    have h2 : (starRingEnd ℂ x * x).re = ‖x‖ ^ 2 := by
      rw [mul_comm, mul_conj, ofReal_re, normSq_eq_norm_sq]
    have h3 : ‖x‖ * ‖G.toFun t y‖ < ‖x‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_left (hy t) (norm_pos_iff.2 hne)
    have h4 : γ t = starRingEnd ℂ x * x - starRingEnd ℂ x * G.toFun t y := by
      simp only [γ, hfix]
      ring
    rw [h4, sub_re]
    linarith
  have hγc : Continuous γ := continuous_const.mul (G.continuous_pair x y)
  rw [← hγ, winding_eq_arg_sub hγc
    (fun t ↦ mul_ne_zero (by simpa using hne) (G.sub_ne_zero_of_ne hxy t))
    fun t _ ↦ Or.inl (hre t)]
  simp [γ, h1, G.zero_apply, hfix]

/-! ### Nearby points -/

/-- The mean of the differential at time `t` along the segment from `y` to `y + ε v`, applied to
`v`. It is the difference quotient of the isotopy, continued to `ε = 0`. -/
private def meanDiff (y v : ℂ) (ε t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ (G.toFun t) (y + (u * ε) • v) v

private theorem continuous_meanDiff (y v : ℂ) :
    Continuous fun p : ℝ × ℝ ↦ G.meanDiff y v p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : ℝ × ℝ) (u : ℝ) ↦ fderiv ℝ (G.toFun q.2) (y + (u * q.1) • v) v)
    (G.continuous_fderiv_apply.comp
      (show Continuous fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.2, y + (q.2 * q.1.1) • v), v) by fun_prop) :) 0 1

private theorem smul_meanDiff (y v : ℂ) (ε t : ℝ) :
    ε • G.meanDiff y v ε t = G.toFun t (y + ε • v) - G.toFun t y := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ G.toFun t (y + (u * ε) • v))
      (ε • fderiv ℝ (G.toFun t) (y + (u * ε) • v) v) u := fun u ↦ by
    have h := (((hasDerivAt_id u).mul_const ε).smul_const v).const_add y
    have h' := (((G.contDiff_toFun t).differentiable (by simp)) (y + (u * ε) • v)).hasFDerivAt
    have := h'.comp_hasDerivAt u h
    simp only [Function.comp_def, one_mul, map_smul, id_eq] at this
    exact this
  have hc : Continuous fun u : ℝ ↦ ε • fderiv ℝ (G.toFun t) (y + (u * ε) • v) v :=
    (G.continuous_fderiv_apply.comp
      (show Continuous fun u : ℝ ↦ ((t, y + (u * ε) • v), v) by fun_prop)).const_smul ε
  rw [meanDiff, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) (hc.intervalIntegrable _ _)]
  simp

private theorem meanDiff_ne_zero (y : ℂ) {v : ℂ} (hv : v ≠ 0) (ε t : ℝ) :
    G.meanDiff y v ε t ≠ 0 := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simpa [meanDiff] using G.fderiv_apply_ne_zero t y hv
  · intro h
    have := G.smul_meanDiff y v ε t
    rw [h, smul_zero, eq_comm, sub_eq_zero] at this
    have := G.injective t this
    simp [hε, hv] at this

/-- Applying the differential to another vector does not change the turn at a point where the
end of the isotopy is the identity. -/
theorem winding_fderiv_apply_eq_pointTurn (h : G.toFun 1 =ᶠ[𝓝 x] id) {v : ℂ} (hv : v ≠ 0) :
    winding (fun t ↦ fderiv ℝ (G.toFun t) x v) 0 1 = G.pointTurn x := by
  have := winding_square (a := (0 : ℝ)) (b := 1)
    (H := fun τ t ↦ fderiv ℝ (G.toFun t) x (exp (τ * log v)))
    (G.continuous_fderiv_apply.comp
      (show Continuous fun q : ℝ × ℝ ↦ ((q.2, x), exp (q.1 * log v)) by fun_prop))
    (fun τ t ↦ G.fderiv_apply_ne_zero t x (exp_ne_zero _)) 0 1
  simp only [G.fderiv_zero_apply, G.fderiv_one_apply h, ofReal_zero, ofReal_one, zero_mul,
    one_mul, exp_zero, exp_log hv] at this
  rw [pointTurn]
  linarith

variable {B : Set ℂ}

/-- In a convex open set on which the end of the isotopy is the identity, two points turn about
each other as the differential turns at one of them. -/
theorem pairTurn_eq_pointTurn (hB : Convex ℝ B) (hBo : IsOpen B) (hf : EqOn (G.toFun 1) id B)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : G.pairTurn x y = G.pointTurn y := by
  have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hev : ∀ w ∈ B, G.toFun 1 =ᶠ[𝓝 w] id := fun w hw ↦
    eventually_of_mem (hBo.mem_nhds hw) hf
  have := winding_square (a := (0 : ℝ)) (b := 1) (H := G.meanDiff y (x - y))
    (G.continuous_meanDiff y _) (G.meanDiff_ne_zero y hv) 0 1
  have e0 : (fun ε : ℝ ↦ G.meanDiff y (x - y) ε 0) = fun _ ↦ x - y :=
    funext fun ε ↦ by simp [meanDiff, G.fderiv_zero_apply]
  have e1 : winding (fun ε : ℝ ↦ G.meanDiff y (x - y) ε 1) 0 1 = 0 := by
    refine (winding_congr ((G.continuous_meanDiff y (x - y)).comp
      (show Continuous fun ε : ℝ ↦ (ε, (1 : ℝ)) by fun_prop))
      (fun ε ↦ G.meanDiff_ne_zero y hv ε 1) continuous_const (fun _ ↦ hv) fun ε hε ↦ ?_).trans
      (winding_const hv)
    rw [uIcc_of_le zero_le_one] at hε
    change G.meanDiff y (x - y) ε 1 = x - y
    rw [meanDiff, intervalIntegral.integral_congr (g := fun _ ↦ x - y) fun u hu ↦ ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hu
      exact G.fderiv_one_apply (hev _ (hB.add_smul_sub_mem hy hx
        ⟨mul_nonneg hu.1 hε.1, mul_le_one₀ hu.2 hε.1 hε.2⟩)) _
  have e2 : G.meanDiff y (x - y) 1 = fun t ↦ G.toFun t x - G.toFun t y :=
    funext fun t ↦ by simpa using G.smul_meanDiff y (x - y) 1 t
  have e3 : G.meanDiff y (x - y) 0 = fun t ↦ fderiv ℝ (G.toFun t) y (x - y) :=
    funext fun t ↦ by simp [meanDiff]
  rw [e0, e1, e2, e3, winding_const hv,
    G.winding_fderiv_apply_eq_pointTurn (hev y hy) hv] at this
  rw [pairTurn]
  linarith

/-- The turn of the differential is the same at all points of a convex open set on which the end
of the isotopy is the identity. -/
theorem pointTurn_eq (hB : Convex ℝ B) (hBo : IsOpen B) (hf : EqOn (G.toFun 1) id B)
    (hx : x ∈ B) (hy : y ∈ B) : G.pointTurn x = G.pointTurn y := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [← G.pairTurn_eq_pointTurn hB hBo hf hy hx h.symm, G.pairTurn_comm h.symm,
      G.pairTurn_eq_pointTurn hB hBo hf hx hy h]

/-- The turn of a pair is the same when one point moves along a segment of fixed points which
avoids the other one. -/
theorem pairTurn_eq (hB : Convex ℝ B) (hf : EqOn (G.toFun 1) id B) (hx : x ∈ B) (hz : z ∈ B)
    (hy : y ∉ B) (hy1 : G.toFun 1 y = y) : G.pairTurn x y = G.pairTurn z y := by
  set w : ℝ → ℂ := fun τ ↦ x + (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) • (z - x)
  have hwB : ∀ τ, w τ ∈ B := fun τ ↦ hB.add_smul_sub_mem hx hz (projIcc 0 1 zero_le_one τ).2
  have hne : ∀ τ, w τ ≠ y := fun τ e ↦ hy (e ▸ hwB τ)
  have := winding_square (a := (0 : ℝ)) (b := 1) (H := fun τ t ↦ G.toFun t (w τ) - G.toFun t y)
    ((G.continuous_toFun.comp (show Continuous fun q : ℝ × ℝ ↦ (q.2, w q.1) by fun_prop)).sub
      (G.continuous_toFun.comp (show Continuous fun q : ℝ × ℝ ↦ (q.2, y) by fun_prop)))
    (fun τ t ↦ G.sub_ne_zero_of_ne (hne τ) t) 0 1
  simp only [G.zero_apply, fun τ ↦ hf (hwB τ), id_eq, hy1] at this
  have w0 : w 0 = x := by simp [w]
  have w1 : w 1 = z := by simp [w]
  rw [w0, w1] at this
  rw [pairTurn, pairTurn]
  linarith

/-! ### Framings -/

/-- Along a curve, a framing multiplied by a continuous family of linear maps which is the
identity at both ends turns by its own turn and that of the family. -/
theorem winding_clm_apply {A : ℝ → ℂ →L[ℝ] ℂ} {v : ℝ → ℂ} (hA : Continuous A)
    (hA0 : ∀ s w, w ≠ 0 → A s w ≠ 0) {a b : ℝ} (ha : ∀ w, A a w = w) (hb : ∀ w, A b w = w)
    (hv : Continuous v) (hv0 : ∀ s, v s ≠ 0) :
    winding (fun s ↦ A s (v s)) a b = winding (fun s ↦ A s 1) a b + winding v a b := by
  have h1 := winding_square (a := a) (b := b) (H := fun τ s ↦ A s (v ((1 - τ) * s + τ * a)))
    ((hA.comp continuous_snd).clm_apply (hv.comp (by fun_prop)))
    (fun τ s ↦ hA0 _ _ (hv0 _)) 0 1
  have h2 := winding_square (a := a) (b := b) (H := fun τ s ↦ A s (exp (τ * log (v a))))
    ((hA.comp continuous_snd).clm_apply (by fun_prop))
    (fun τ s ↦ hA0 _ _ (exp_ne_zero _)) 0 1
  have e : winding (fun τ : ℝ ↦ v ((1 - τ) * b + τ * a)) 0 1 = winding v b a := by
    simpa using winding_comp hv hv0 (φ := fun τ : ℝ ↦ (1 - τ) * b + τ * a) (a := 0)
      (b := 1) (by fun_prop)
  simp only [ha, hb, ofReal_zero, ofReal_one, zero_mul, one_mul, exp_zero, exp_log (hv0 a)] at h2
  simp only [ha, hb, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at h1
  rw [show (fun τ : ℝ ↦ v ((1 - τ) * a + τ * a)) = fun _ ↦ v a from
    funext fun τ ↦ by ring_nf, winding_const (hv0 a), e,
    winding_swap (γ := v) (a := a) (b := b)] at h1
  linarith

/-- A framing written as an exponential times powers of the distances to the holes turns along a
curve by the sum of their turns. -/
theorem winding_exp_mul_prod {ι : Type*} [Fintype ι] {p : ι → ℂ} {u : ι → ℤ} {h c : ℝ → ℂ}
    {a b : ℝ} (hh : Continuous h) (hc : Continuous c) (hne : ∀ s j, c s ≠ p j) :
    winding (fun s ↦ exp (h s) * ∏ j, (c s - p j) ^ u j) a b =
      (h b - h a).im / (2 * π) + ∑ j, u j * winding (fun s ↦ c s - p j) a b := by
  choose L hL hLe using fun j ↦ exists_continuous_lift (γ := fun s ↦ c s - p j)
    (hc.sub continuous_const) fun s ↦ sub_ne_zero.2 (hne s j)
  rw [winding_eq_of_lift (L := fun s ↦ h s + ∑ j, (u j : ℂ) * L j s)
    (hh.add (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hL j))) fun s ↦ ?_]
  · simp only [winding_eq_of_lift (hL _) (hLe _)]
    simp only [sub_im, add_im, Complex.im_sum, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ ↦ by ring)
  · rw [exp_add, exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [exp_int_mul, hLe]

/-- Along a curve between two points near which the end of the isotopy is the identity, the
vector to a fixed point turns by the difference of the turns of the pairs at the two ends. -/
theorem winding_sub_comp {γ : ℝ → ℂ} {a b : ℝ} (hγ : Continuous γ) (hne : ∀ s, γ s ≠ y)
    (hy : G.toFun 1 y = y) :
    winding (fun s ↦ G.toFun 1 (γ s) - y) a b - winding (fun s ↦ γ s - y) a b =
      G.pairTurn (γ b) y - G.pairTurn (γ a) y := by
  have := winding_square (a := (0 : ℝ)) (b := 1) (H := fun s t ↦ G.toFun t (γ s) - G.toFun t y)
    ((G.continuous_toFun.comp (show Continuous fun q : ℝ × ℝ ↦ (q.2, γ q.1) by fun_prop)).sub
      (G.continuous_toFun.comp (show Continuous fun q : ℝ × ℝ ↦ (q.2, y) by fun_prop)))
    (fun s t ↦ G.sub_ne_zero_of_ne (hne s) t) a b
  simp only [G.zero_apply, hy] at this
  rw [pairTurn, pairTurn]
  linarith

/-- Along a curve between two points near which the end of the isotopy is the identity, its
differential turns by the difference of the turns at the two ends. -/
theorem winding_fderiv_comp {γ : ℝ → ℂ} {a b : ℝ} (hγ : Continuous γ) :
    winding (fun s ↦ fderiv ℝ (G.toFun 1) (γ s) 1) a b = G.pointTurn (γ b) - G.pointTurn (γ a) := by
  have := winding_square (a := (0 : ℝ)) (b := 1) (H := fun s t ↦ fderiv ℝ (G.toFun t) (γ s) 1)
    (G.continuous_fderiv_apply.comp
      (show Continuous fun q : ℝ × ℝ ↦ ((q.2, γ q.1), (1 : ℂ)) by fun_prop))
    (fun s t ↦ G.fderiv_apply_ne_zero t _ one_ne_zero) a b
  simp only [G.fderiv_zero_apply, winding_const one_ne_zero] at this
  rw [pointTurn, pointTurn]
  linarith

end PlaneIsotopy

/-! ### Coframings -/

/-- A real linear map which preserves the orientation of the plane turns two curves with the same
ends by amounts with the same difference. -/
theorem winding_comp_clm_sub (T : ℂ →L[ℝ] ℂ)
    (hT : 0 < (starRingEnd ℂ (T 1) * T I).im) {v w : ℝ → ℂ} {a b : ℝ}
    (hv : Continuous v) (hv0 : ∀ s, v s ≠ 0) (hw : Continuous w) (hw0 : ∀ s, w s ≠ 0)
    (ha : v a = w a) (hb : v b = w b) :
    winding (fun s ↦ T (w s)) a b - winding (fun s ↦ T (v s)) a b =
      winding w a b - winding v a b := by
  set α : ℂ := (T 1 - I * T I) / 2 with hα
  set β : ℂ := (T 1 + I * T I) / 2 with hβ
  have hTz : ∀ z, T z = α * z + β * starRingEnd ℂ z := fun z ↦ by
    have h : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.real_smul]
    conv_lhs => rw [h, map_add, map_smul, map_smul]
    simp only [hα, hβ, Complex.real_smul, Complex.ext_iff, mul_re, mul_im, add_re, add_im, sub_re,
      sub_im, div_ofNat_re, div_ofNat_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im]
    constructor <;> ring
  have hαβ : ‖β‖ < ‖α‖ := by
    have h : ‖α‖ ^ 2 - ‖β‖ ^ 2 = (starRingEnd ℂ (T 1) * T I).im := by
      simp only [← normSq_eq_norm_sq, hα, hβ, normSq_apply, mul_re, mul_im, add_re, add_im,
        sub_re, sub_im, div_ofNat_re, div_ofNat_im, conj_re, conj_im, I_re, I_im]
      ring
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hα0 : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg β).trans_lt hαβ)
  have key : ∀ u : ℝ → ℂ, Continuous u → (∀ s, u s ≠ 0) →
      winding (fun s ↦ T (u s)) a b = winding u a b +
        ((1 + β / α * (starRingEnd ℂ (u b) / u b)).arg -
          (1 + β / α * (starRingEnd ℂ (u a) / u a)).arg) / (2 * π) := fun u hu hu0 ↦ by
    have hq : ∀ s, 0 < (1 + β / α * (starRingEnd ℂ (u s) / u s)).re := fun s ↦ by
      have h : ‖β / α * (starRingEnd ℂ (u s) / u s)‖ < 1 := by
        rw [norm_mul, norm_div β α, norm_div _ (u s), norm_conj,
            div_self (norm_ne_zero_iff.2 (hu0 s)),
          mul_one, div_lt_one (norm_pos_iff.2 hα0)]
        exact hαβ
      have h' := (abs_le.1 ((abs_re_le_norm (β / α * (starRingEnd ℂ (u s) / u s))).trans h.le)).1
      have h'' := (abs_re_le_norm (β / α * (starRingEnd ℂ (u s) / u s))).trans_lt h
      rw [add_re, one_re]
      linarith [(abs_lt.1 h'').1]
    have hc : Continuous fun s ↦ 1 + β / α * (starRingEnd ℂ (u s) / u s) :=
      continuous_const.add (continuous_const.mul
        ((continuous_conj.comp hu).div hu hu0))
    have hq0 : ∀ s, 1 + β / α * (starRingEnd ℂ (u s) / u s) ≠ 0 :=
      fun s ↦ slitPlane_ne_zero (Or.inl (hq s))
    rw [← winding_eq_arg_sub hc hq0 fun s _ ↦ Or.inl (hq s),
      ← winding_mul hu hu0 hc hq0,
      ← winding_const_mul (z := α) hα0 (γ := fun s ↦ u s * _) (hu.mul hc)
        fun s ↦ mul_ne_zero (hu0 s) (hq0 s)]
    congr 1
    funext s
    rw [hTz]
    field_simp [hu0 s, hα0]
  rw [key w hw hw0, key v hv hv0, ha, hb]
  ring

/-- Two families of linear maps of the plane applied to two curves, with the same values at the
ends, turn with the difference of the turns of the families and of the curves. -/
theorem winding_clm_apply_sub {A B : ℝ → ℂ →L[ℝ] ℂ} {v w : ℝ → ℂ} {a b : ℝ}
    (hA : Continuous A) (hA0 : ∀ s z, z ≠ 0 → A s z ≠ 0)
    (hB : Continuous B) (hB0 : ∀ s z, z ≠ 0 → B s z ≠ 0) (haA : A a = B a) (hbA : A b = B b)
    (hT : 0 < (starRingEnd ℂ (A b 1) * A b I).im)
    (hv : Continuous v) (hv0 : ∀ s, v s ≠ 0) (hw : Continuous w) (hw0 : ∀ s, w s ≠ 0)
    (ha : v a = w a) (hb : v b = w b) :
    winding (fun s ↦ A s (w s)) a b - winding (fun s ↦ B s (v s)) a b =
      (winding (fun s ↦ A s 1) a b - winding (fun s ↦ B s 1) a b) +
        (winding w a b - winding v a b) := by
  have diag : ∀ {C : ℝ → ℂ →L[ℝ] ℂ} {u : ℝ → ℂ}, Continuous C → (∀ s z, z ≠ 0 → C s z ≠ 0) →
      Continuous u → (∀ s, u s ≠ 0) →
      winding (fun s ↦ C s (u s)) a b =
        winding (fun s ↦ C s (u a)) a b + winding (fun s ↦ C b (u s)) a b :=
    fun {C u} hC hC0 hu hu0 ↦ by
    have h1 := winding_square (a := a) (b := b) (H := fun τ s ↦ C s (u ((1 - τ) * s + τ * a)))
      ((hC.comp continuous_snd).clm_apply (hu.comp (by fun_prop)))
      (fun τ s ↦ hC0 _ _ (hu0 _)) 0 1
    have e : winding (fun τ : ℝ ↦ C b (u ((1 - τ) * b + τ * a))) 0 1 =
        winding (fun s ↦ C b (u s)) b a := by
      simpa using winding_comp (γ := fun s ↦ C b (u s)) (φ := fun τ : ℝ ↦ (1 - τ) * b + τ * a)
        (a := 0) (b := 1) ((C b).continuous.comp hu) (fun s ↦ hC0 _ _ (hu0 _)) (by fun_prop)
    simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at h1
    rw [show (fun τ : ℝ ↦ C a (u ((1 - τ) * a + τ * a))) = fun _ ↦ C a (u a) from
      funext fun τ ↦ by ring_nf, winding_const (hC0 _ _ (hu0 a)), e,
      winding_swap (γ := fun s ↦ C b (u s)) (a := a) (b := b)] at h1
    linarith
  have const : ∀ {C : ℝ → ℂ →L[ℝ] ℂ}, Continuous C → (∀ s z, z ≠ 0 → C s z ≠ 0) →
      winding (fun s ↦ C s (v a)) a b - winding (fun s ↦ C s 1) a b =
        winding (fun τ : ℝ ↦ C b (exp (τ * log (v a)))) 0 1 -
          winding (fun τ : ℝ ↦ C a (exp (τ * log (v a)))) 0 1 := fun {C} hC hC0 ↦ by
    have h2 := winding_square (a := a) (b := b) (H := fun τ s ↦ C s (exp (τ * log (v a))))
      ((hC.comp continuous_snd).clm_apply (by fun_prop))
      (fun τ s ↦ hC0 _ _ (exp_ne_zero _)) 0 1
    simp only [ofReal_zero, ofReal_one, zero_mul, one_mul, exp_zero, exp_log (hv0 a)] at h2
    linarith
  rw [diag hA hA0 hw hw0, diag hB hB0 hv hv0, ← ha, ← hbA]
  have h3 := winding_comp_clm_sub (A b) hT hv hv0 hw hw0 ha hb
  have h4 := const hA hA0
  have h5 := const hB hB0
  rw [← haA, ← hbA] at h5
  linarith

/-- **The planar formula for coframings.** Let `L` be a coframing of an open piece of the plane
with holes which preserves the orientation, of degree `u j` around the hole `p j`. Read on a
curve of tangent vectors between two points near which the end `f` of the isotopy is the
identity, the pull-back of `L` by `f` turns by the change of the turns of pairs, weighted by the
degrees, plus the change of the turn of the differential, more than `L`. -/
theorem PlaneIsotopy.winding_coframe_sub (G : PlaneIsotopy) {ι : Type*} [Fintype ι] {p : ι → ℂ}
    {u : ι → ℤ} {U : Set ℂ} {h : ℂ → ℂ} {L : ℂ → ℂ →L[ℝ] ℂ} {γ v : ℝ → ℂ} {a b : ℝ}
    (hp : ∀ j, G.toFun 1 (p j) = p j) (hpU : ∀ j, p j ∉ U) (hU : MapsTo (G.toFun 1) U U)
    (hLc : ContinuousOn L U) (hL : ∀ z ∈ U, 0 < (starRingEnd ℂ (L z 1) * L z I).im)
    (hh : ContinuousOn h U) (hD : ∀ z ∈ U, L z 1 = exp (h z) * ∏ j, (z - p j) ^ u j)
    (hγ : Continuous γ) (hγU : ∀ s, γ s ∈ U) (hv : Continuous v) (hv0 : ∀ s, v s ≠ 0)
    (ha : G.toFun 1 =ᶠ[𝓝 (γ a)] id) (hb : G.toFun 1 =ᶠ[𝓝 (γ b)] id) :
    winding (fun s ↦ L (G.toFun 1 (γ s)) (fderiv ℝ (G.toFun 1) (γ s) (v s))) a b -
        winding (fun s ↦ L (γ s) (v s)) a b =
      ∑ j, u j * (G.pairTurn (γ b) (p j) - G.pairTurn (γ a) (p j)) +
        (G.pointTurn (γ b) - G.pointTurn (γ a)) := by
  have hL0 : ∀ z ∈ U, ∀ w, w ≠ 0 → L z w ≠ 0 := fun z hz w hw e ↦ by
    have h0 : w.re • L z 1 + w.im • L z I = 0 := by
      rw [← map_smul, ← map_smul, ← map_add]
      simpa [Complex.real_smul] using e
    have him := hL z hz
    simp only [mul_im, conj_re, conj_im, Complex.ext_iff, add_re, add_im, smul_re, smul_im,
      smul_eq_mul, zero_re, zero_im] at him h0
    refine hw (Complex.ext ?_ ?_) <;> refine mul_right_cancel₀ him.ne' ?_
    · simp only [zero_re, zero_mul]
      linear_combination (L z I).im * h0.1 - (L z I).re * h0.2
    · simp only [zero_im, zero_mul]
      linear_combination (L z 1).re * h0.2 - (L z 1).im * h0.1
  have hfγ : Continuous fun s ↦ G.toFun 1 (γ s) :=
    (G.contDiff_toFun 1).continuous.comp hγ
  have hA : Continuous fun s ↦ fderiv ℝ (G.toFun 1) (γ s) :=
    ((G.contDiff_toFun 1).continuous_fderiv (by simp)).comp hγ
  have ea := ha.eq_of_nhds
  have eb := hb.eq_of_nhds
  simp only [id_eq] at ea eb
  have key := winding_clm_apply_sub (a := a) (b := b)
    (A := fun s ↦ L (G.toFun 1 (γ s))) (B := fun s ↦ L (γ s))
    (w := fun s ↦ fderiv ℝ (G.toFun 1) (γ s) (v s))
    (hLc.comp_continuous hfγ fun s ↦ hU (hγU s)) (fun s ↦ hL0 _ (hU (hγU s)))
    (hLc.comp_continuous hγ hγU) (fun s ↦ hL0 _ (hγU s)) (by rw [ea]) (by rw [eb])
    (hL _ (hU (hγU b))) hv hv0 (hA.clm_apply hv)
    (fun s ↦ G.fderiv_apply_ne_zero 1 _ (hv0 s)) (G.fderiv_one_apply ha _).symm
    (G.fderiv_one_apply hb _).symm
  have e1 : ∀ c : ℝ → ℂ, Continuous c → (∀ s, c s ∈ U) → winding (fun s ↦ L (c s) 1) a b =
      (h (c b) - h (c a)).im / (2 * π) + ∑ j, u j * winding (fun s ↦ c s - p j) a b :=
    fun c hc hcU ↦ by
      simp only [fun s ↦ hD _ (hcU s)]
      exact winding_exp_mul_prod (hh.comp_continuous hc hcU) hc fun s j e ↦ hpU j (e ▸ hcU s)
  rw [e1 _ hfγ fun s ↦ hU (hγU s), e1 _ hγ hγU, ea, eb,
    PlaneIsotopy.winding_clm_apply hA (fun s z hz ↦ G.fderiv_apply_ne_zero 1 _ hz)
      (G.fderiv_one_apply ha) (G.fderiv_one_apply hb) hv hv0, G.winding_fderiv_comp hγ] at key
  have e2 : ∑ j, (u j : ℝ) * winding (fun s ↦ G.toFun 1 (γ s) - p j) a b -
      ∑ j, (u j : ℝ) * winding (fun s ↦ γ s - p j) a b =
      ∑ j, (u j : ℝ) * (G.pairTurn (γ b) (p j) - G.pairTurn (γ a) (p j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, G.winding_sub_comp hγ (fun s (e : γ s = p j) ↦ hpU j (e ▸ hγU s)) (hp j)]
  linarith

end CobordismLow
