import Canon.CobordismGeneral.Values.Proofs.CapBoundary.PatchFields

/-!
# The cap moving to a hemisphere

A bordism of dimension `n + 1` with one minimum of its last time: at the stage `0` the paraboloid,
at the stage `1` the lower hemisphere of the unit sphere of `ℝⁿ⁺²`, in the stereographic
coordinates from its upper pole and with the last coordinate as last time.  The earlier times
vanish and all intervals stay.  At every stage the frame is that of the coordinates.

## Main definitions

* `CobordismGeneral.Values.capPatches`, `capGrid`: the moving cap.
* `CobordismGeneral.Values.capMember`: its framed families.

## Main results

* `CobordismGeneral.Values.isPlaced_cap`: it is placed.
* `CobordismGeneral.Values.deriv_cap`: its derivative.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow (Patches MovingGrid)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The sum of the squares of the coordinates. -/
def squareSum (y : Fin (n + 1) → ℝ) : ℝ := y ⬝ᵥ y

/-- A sum of squares is not negative. -/
theorem squareSum_nonneg (y : Fin (n + 1) → ℝ) : 0 ≤ squareSum y := by
  unfold squareSum dotProduct
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)

/-- The factor of the positions at a stage. -/
def capScale (u x : ℝ) : ℝ := (1 - u) + u * (2 / (1 + x))

/-- The last time at a stage, in the square of the radius. -/
def capHeight (u x : ℝ) : ℝ := (1 - u) * (x - 1) + u * ((x - 1) / (1 + x))

/-- The rate of the last time in the square of the radius. -/
def capSlope (u x : ℝ) : ℝ := (1 - u) + u * (2 / (1 + x) ^ 2)

/-- The positions are scaled by positive factors. -/
theorem capScale_pos {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) : 0 < capScale u x := by
  obtain ⟨h₀, h₁⟩ := hu
  have hq : 0 < 2 / (1 + x) := by positivity
  rw [capScale]
  nlinarith [mul_nonneg h₀ hq.le, mul_nonneg (sub_nonneg.2 h₁) hq.le]

/-- The last time increases with the radius. -/
theorem capSlope_pos {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) : 0 < capSlope u x := by
  obtain ⟨h₀, h₁⟩ := hu
  have hq : 0 < 2 / (1 + x) ^ 2 := by positivity
  rw [capSlope]
  nlinarith [mul_nonneg h₀ hq.le, mul_nonneg (sub_nonneg.2 h₁) hq.le]

/-- Equal last times have equal radii. -/
theorem capHeight_injOn {u x x' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (h : capHeight u x = capHeight u x') : x = x' := by
  have h₁ : 0 < 1 + x := by linarith
  have h₁' : 0 < 1 + x' := by linarith
  have e : (x - x') * ((1 - u) + u * (2 / ((1 + x) * (1 + x')))) = 0 := by
    have : capHeight u x - capHeight u x' =
        (x - x') * ((1 - u) + u * (2 / ((1 + x) * (1 + x')))) := by
      rw [capHeight, capHeight]
      field_simp
      ring
    rw [← this, h, sub_self]
  have hq : 0 < 2 / ((1 + x) * (1 + x')) := by positivity
  have hpos : 0 < (1 - u) + u * (2 / ((1 + x) * (1 + x'))) := by
    nlinarith [hu.1, hu.2, mul_nonneg hu.1 hq.le, mul_nonneg (sub_nonneg.2 hu.2) hq.le]
  linarith [(mul_eq_zero.1 e).resolve_right hpos.ne']

/-- The last time is at least `-1`, and is `-1` at the minimum alone. -/
theorem neg_one_le_capHeight {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) :
    -1 ≤ capHeight u x := by
  have h₁ : 0 < 1 + x := by linarith
  have e : capHeight u x + 1 = (1 - u) * x + u * (2 * x / (1 + x)) := by
    rw [capHeight]
    field_simp
    ring
  have : 0 ≤ (1 - u) * x + u * (2 * x / (1 + x)) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hx) (mul_nonneg hu.1 (by positivity))
  linarith

/-- Last times below `1 / 2` have bounded radius. -/
theorem lt_three_of_capHeight_lt {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : capHeight u x < 1 / 2) : x < 3 := by
  by_contra hc
  push Not at hc
  have h₁ : 0 < 1 + x := by linarith
  have h₂ : (1 : ℝ) / 2 ≤ (x - 1) / (1 + x) := by
    rw [le_div_iff₀ h₁]
    linarith
  rw [capHeight] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ hu.1,
    mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ x - 1 by linarith) (sub_nonneg.2 hu.2)]

/-- The times of a point of the cap: only the last is not zero. -/
def capTimes (q : (Fin (n + 1) → ℝ) × I) : Fin (n + 1) → ℝ :=
  Pi.single (Fin.last n) (capHeight (q.2 : ℝ) (squareSum q.1))

/-- The positions of a point of the cap. -/
def capPosition (q : (Fin (n + 1) → ℝ) × I) : Fin (n + 1) → ℝ :=
  capScale (q.2 : ℝ) (squareSum q.1) • q.1

/-- The last time. -/
@[simp]
theorem capTimes_last (q : (Fin (n + 1) → ℝ) × I) :
    capTimes q (Fin.last n) = capHeight (q.2 : ℝ) (squareSum q.1) :=
  Pi.single_eq_same _ _

/-- The earlier times vanish. -/
theorem capTimes_castSucc (q : (Fin (n + 1) → ℝ) × I) (r : Fin n) :
    capTimes q r.castSucc = 0 :=
  Pi.single_eq_of_ne (Fin.castSucc_ne_last r) _

/-- The entries of an index with unit boxes. -/
abbrev boxLen (n : ℕ) : Fin (n + 1) → ℕ := fun _ ↦ 1

/-- The left ends of the intervals of the cap. -/
def capLo : Fin (n + 1) → ℕ → ℝ :=
  Fin.lastCases (fun j ↦ 5 / 2 * j - 3) fun _ j ↦ 3 * j - 2

/-- The intervals of the cap, constant in the stage: around zero in the earlier directions, below
and about zero in the last. -/
def capGrid (n : ℕ) : MovingGrid I (boxLen n) where
  lo r j := ContinuousMap.const _ (capLo r j)
  hi r j := ContinuousMap.const _ (capLo r j + 1)
  lo_lt_hi r j _ := lt_add_one (capLo r (j : ℕ))
  monotone_lo r _ i j h := by
    have h' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 h
    simp only [ContinuousMap.const_apply]
    induction r using Fin.lastCases <;>
      simp only [capLo, Fin.lastCases_last, Fin.lastCases_castSucc] <;> linarith
  monotone_hi r _ i j h := by
    have h' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 h
    simp only [ContinuousMap.const_apply]
    induction r using Fin.lastCases <;>
      simp only [capLo, Fin.lastCases_last, Fin.lastCases_castSucc] <;> linarith

/-- The cap as one patch. -/
abbrev capPatches (n : ℕ) : Patches I (n + 1) 1 where
  num := 1
  coords := n + 1
  label _ := 0
  dom _ := {q | capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2}
  param _ q := (capPosition q, capTimes q)
  frame _ _ j := Pi.single j 1

/-- The times of the cap lie in the span exactly below `1 / 2`. -/
theorem capTimes_mem_span_iff (q : (Fin (n + 1) → ℝ) × I) :
    capTimes q ∈ (capGrid n).span q.2 ↔ capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2 := by
  simp only [MovingGrid.span, mem_ofPred_eq, capGrid, ContinuousMap.const_apply, Set.mem_Ioo]
  refine ⟨fun h ↦ ?_, fun h ↦ Fin.lastCases ?_ fun r ↦ ?_⟩
  · have := (h (Fin.last n)).2
    simp [capLo] at this
    linarith
  · have := neg_one_le_capHeight q.2.2 (squareSum_nonneg q.1)
    simp [capLo]
    constructor <;> linarith
  · simp [capLo, capTimes_castSucc]
    norm_num

/-- The derivative of the cap. -/
theorem deriv_cap (q : (Fin (n + 1) → ℝ) × I) (v : Fin (n + 1) → ℝ) :
    (capPatches n).deriv (0 : Fin 1) q v =
      (capScale (q.2 : ℝ) (squareSum q.1) • v +
          (-(2 * (q.2 : ℝ) / (1 + squareSum q.1) ^ 2) * (2 * (q.1 ⬝ᵥ v))) • q.1,
        Pi.single (Fin.last n) (capSlope (q.2 : ℝ) (squareSum q.1) * (2 * (q.1 ⬝ᵥ v)))) := by
  obtain ⟨y, u⟩ := q
  set x := squareSum y
  have hx : (1 : ℝ) + x ≠ 0 := by have := squareSum_nonneg y; linarith
  let A : ∀ i : Fin (n + 1), (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  let S : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ∑ i, (y i • A i + y i • A i)
  have hS : HasFDerivAt (squareSum (n := n)) S y :=
    (HasFDerivAt.sum fun i _ ↦ (hasFDerivAt_apply (𝕜 := ℝ) i y).mul
      (hasFDerivAt_apply (𝕜 := ℝ) i y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [squareSum, dotProduct, Finset.sum_apply])
  have hSv : S v = 2 * (y ⬝ᵥ v) := by
    simp [S, A, dotProduct, Finset.mul_sum, two_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 / (1 + t)) (-2 / (1 + x) ^ 2) x := by
    simpa using (hasDerivAt_const x (2 : ℝ)).fun_div ((hasDerivAt_id x).const_add (1 : ℝ)) hx
  have hh : HasDerivAt (fun t : ℝ ↦ (t - 1) / (1 + t)) (2 / (1 + x) ^ 2) x :=
    (((hasDerivAt_id x).sub_const (1 : ℝ)).fun_div
      ((hasDerivAt_id x).const_add (1 : ℝ)) hx).congr_deriv (by simp; ring)
  have hscale : HasDerivAt (capScale (u : ℝ)) (-(2 * (u : ℝ) / (1 + x) ^ 2)) x :=
    ((hd.const_mul (u : ℝ)).const_add (1 - (u : ℝ))).congr_deriv (by ring)
  have hheight : HasDerivAt (capHeight (u : ℝ)) (capSlope (u : ℝ) x) x :=
    (((((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (1 - (u : ℝ))).fun_add
      (hh.const_mul (u : ℝ)))).congr_deriv (by simp [capSlope])
  have hp := (hscale.comp_hasFDerivAt y hS).fun_smul (hasFDerivAt_id (𝕜 := ℝ) y)
  have ht : HasFDerivAt (fun w ↦ Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      (capHeight (u : ℝ) (squareSum w)))
      ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        (capSlope (u : ℝ) x • S)) y :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).hasFDerivAt.comp y
      (hheight.comp_hasFDerivAt y hS :)
  change fibreDeriv ((capPatches n).param (0 : Fin 1)) (y, u) v = _
  rw [show fibreDeriv ((capPatches n).param (0 : Fin 1)) (y, u) = _ from (hp.prodMk ht).fderiv]
  refine Prod.ext ?_ ?_
  · funext i
    simp [hSv, x]
  · simp [hSv, x, ← Pi.single_smul]

/-- The derivative is injective. -/
theorem injective_deriv_cap (q : (Fin (n + 1) → ℝ) × I) :
    Injective ((capPatches n).deriv (0 : Fin 1) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [deriv_cap] at hv
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
  have hs := capSlope_pos q.2.2 (squareSum_nonneg q.1)
  have h0 : q.1 ⬝ᵥ v = 0 := by
    have := congrFun h₂ (Fin.last n)
    simp at this
    rcases this with h | h
    · linarith
    · exact h
  rw [h0] at h₁
  simpa [(capScale_pos q.2.2 (squareSum_nonneg q.1)).ne'] using h₁

/-- The moving cap is smooth. -/
theorem smooth_cap : IsSmoothAlongFibres ((capPatches n).param (0 : Fin 1))
    ((capPatches n).dom (0 : Fin 1)) := by
  let g : (Fin (n + 1) → ℝ) × ℝ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun z ↦
    (capScale z.2 (squareSum z.1) • z.1,
      Pi.single (Fin.last n) (capHeight z.2 (squareSum z.1)))
  have hS : ContDiff ℝ ∞ fun z : (Fin (n + 1) → ℝ) × ℝ ↦ squareSum z.1 := by
    unfold squareSum dotProduct
    fun_prop
  have hne : ∀ z : (Fin (n + 1) → ℝ) × ℝ, (1 : ℝ) + squareSum z.1 ≠ 0 := fun z ↦ by
    have := squareSum_nonneg z.1
    linarith
  have h₁ : ContDiff ℝ ∞ fun z : (Fin (n + 1) → ℝ) × ℝ ↦ capScale z.2 (squareSum z.1) :=
    (contDiff_const.sub contDiff_snd).add
      (contDiff_snd.mul (contDiff_const.div (contDiff_const.add hS) hne))
  have h₂ : ContDiff ℝ ∞ fun z : (Fin (n + 1) → ℝ) × ℝ ↦ capHeight z.2 (squareSum z.1) :=
    ((contDiff_const.sub contDiff_snd).mul (hS.sub contDiff_const)).add
      (contDiff_snd.mul ((hS.sub contDiff_const).div (contDiff_const.add hS) hne))
  have hg : ContDiff ℝ ∞ g := (h₁.smul contDiff_fst).prodMk
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff.comp h₂)
  exact IsSmoothAlongFibres.of_contDiff_param hg continuous_subtype_val _

/-- The last time depends continuously on the point and the stage. -/
theorem continuous_capHeight : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦
    capHeight (q.2 : ℝ) (squareSum q.1) := by
  have hS : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ squareSum q.1 := by
    unfold squareSum dotProduct
    fun_prop
  have hne : ∀ q : (Fin (n + 1) → ℝ) × I, (1 : ℝ) + squareSum q.1 ≠ 0 := fun q ↦ by
    have := squareSum_nonneg q.1
    linarith
  exact ((continuous_const.sub (by fun_prop)).mul (hS.sub continuous_const)).add
    ((continuous_subtype_val.comp continuous_snd).mul
      ((hS.sub continuous_const).div (continuous_const.add hS) hne))

/-- Points below `1 / 2` are bounded. -/
theorem norm_lt_two {q : (Fin (n + 1) → ℝ) × I}
    (h : capHeight (q.2 : ℝ) (squareSum q.1) < 1 / 2) : ‖q.1‖ < 2 := by
  refine (pi_norm_lt_iff two_pos).2 fun i ↦ ?_
  have h3 := lt_three_of_capHeight_lt q.2.2 h
  have hi : q.1 i * q.1 i ≤ squareSum q.1 :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (q.1 j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith

/-- The moving cap is placed. -/
theorem isPlaced_cap (n : ℕ) : (capPatches n).IsPlaced (capGrid n) where
  isOpen _ := isOpen_lt continuous_capHeight continuous_const
  smooth i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact smooth_cap
  continuousOn_frame _ := continuousOn_const
  inj {s i i' v v'} _ _ e := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    have hx := capHeight_injOn s.2 (squareSum_nonneg v) (squareSum_nonneg v')
      (by simpa using congrFun h₂ (Fin.last n))
    refine ⟨rfl, ?_⟩
    simp only [capPosition, hx] at h₁
    exact smul_right_injective _ (capScale_pos s.2 (squareSum_nonneg v')).ne' h₁
  injective_deriv {i q} _ := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact injective_deriv_cap q
  frame_indep _ := by
    convert (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent using 1
    ext j
    simp
  mem_span {i q} hq := (capTimes_mem_span_iff q).2 hq
  proper i K hK hKD := by
    have hc : Continuous fun q : (Fin (n + 1) → ℝ) × I ↦ (capTimes q, q.2) :=
      ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        continuous_capHeight).prodMk continuous_snd
    refine ((isCompact_closedBall (0 : Fin (n + 1) → ℝ) 2).prod isCompact_univ).of_isClosed_subset
      ?_ fun q hq ↦ ⟨?_, mem_univ _⟩
    · convert hK.isClosed.preimage hc using 1
      ext q
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(capTimes_mem_span_iff q).1 (hKD _ h), h⟩⟩
    · exact mem_closedBall_zero_iff.2 (norm_lt_two hq.1).le
  bounded i := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 4)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    refine mem_closedBall_zero_iff.2 ?_
    have h0 := capScale_pos q.2.2 (squareSum_nonneg q.1)
    have h1 : capScale (q.2 : ℝ) (squareSum q.1) ≤ 2 := by
      have hq2 : 2 / (1 + squareSum q.1) ≤ 2 :=
        div_le_self two_pos.le (by linarith [squareSum_nonneg q.1])
      rw [capScale]
      nlinarith [q.2.2.1, q.2.2.2, mul_le_mul_of_nonneg_left hq2 q.2.2.1]
    change ‖capScale (q.2 : ℝ) (squareSum q.1) • q.1‖ ≤ 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    calc _ ≤ (2 : ℝ) * 2 := mul_le_mul h1 (norm_lt_two hq).le (norm_nonneg _) two_pos.le
      _ = 4 := by norm_num
  regular {i q} hq r j hj w := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hy := squareSum_nonneg q.1
    induction r using Fin.lastCases with
    | cast r =>
      obtain ⟨h₁, h₂⟩ : capLo r.castSucc (j : ℕ) ≤ capTimes q r.castSucc ∧
          capTimes q r.castSucc ≤ capLo r.castSucc (j : ℕ) + 1 := hj
      simp [capLo, capTimes_castSucc] at h₁ h₂
      match j with
      | ⟨0, _⟩ => norm_num at h₂
      | ⟨1, _⟩ => norm_num at h₁
    | last =>
      obtain ⟨h₁, h₂⟩ : capLo (Fin.last n) (j : ℕ) ≤ capTimes q (Fin.last n) ∧
          capTimes q (Fin.last n) ≤ capLo (Fin.last n) (j : ℕ) + 1 := hj
      simp [capLo] at h₁ h₂
      have hne : squareSum q.1 ≠ 0 := fun h0 ↦ by
        have := neg_one_le_capHeight q.2.2 hy
        rw [h0] at h₁ h₂ this
        match j with
        | ⟨0, _⟩ => norm_num at h₂; linarith
        | ⟨1, _⟩ =>
          norm_num [capHeight] at h₁
          linarith
      refine ⟨(w (Fin.last n) / (capSlope (q.2 : ℝ) (squareSum q.1) * (2 * squareSum q.1))) • q.1,
        fun r' hr' ↦ ?_⟩
      obtain rfl : r' = Fin.last n := le_antisymm (Fin.le_last r') hr'
      rw [map_smul, deriv_cap]
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      rw [show q.1 ⬝ᵥ q.1 = squareSum q.1 from rfl, div_mul_cancel₀]
      exact mul_ne_zero (capSlope_pos q.2.2 hy).ne' (mul_ne_zero two_ne_zero hne)

/-- The frame of the cap at a point. -/
def capFrame (q : (Fin (n + 1) → ℝ) × I) (j : Fin (n + 1)) : Ambient (n + 1) :=
  inclLinear (n + 1) (n + 1) ((capPatches n).deriv (0 : Fin 1) q (Pi.single j 1))

/-- The frame is continuous. -/
theorem continuousOn_capFrame :
    ContinuousOn (capFrame (n := n)) ((capPatches n).dom (0 : Fin 1)) :=
  continuousOn_pi.2 fun _ ↦ (inclLinear (n + 1) (n + 1)).continuous.comp_continuousOn
    ((smooth_cap.fibreDeriv ((isPlaced_cap n).isOpen (0 : Fin 1))).continuousOn.clm_apply
      continuousOn_const)

/-- The frame is admissible. -/
theorem isAdmissible_capFrame
    {q : (Fin (n + 1) → ℝ) × I} (hq : q ∈ (capPatches n).dom (0 : Fin 1)) :
    (frameType (n + 1) (n + 1)).IsAdmissible
      ((LinearMap.range ((capPatches n).deriv (0 : Fin 1) q).toLinearMap).map
        (inclLinear (n + 1) (n + 1)).toLinearMap) (capFrame q) := by
  refine ⟨?_, fun j ↦ Submodule.mem_map_of_mem ⟨Pi.single j 1, rfl⟩⟩
  refine ((isPlaced_cap n).frame_indep (i := (0 : Fin 1)) hq).map'
    ((inclLinear (n + 1) (n + 1)).toLinearMap.comp
      ((capPatches n).deriv (0 : Fin 1) q).toLinearMap) (LinearMap.ker_eq_bot.2 ?_)
  exact (LeftInverse.injective projLinear_inclLinear).comp (injective_deriv_cap q)

/-- **The moving cap as framed families.** -/
def capMember {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) 1 (boxLen n) a :=
  patchField (isPlaced_cap n) (v := fun _ ↦ capFrame) (fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact continuousOn_capFrame)
    (fun i q hq ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact isAdmissible_capFrame hq) g

end CobordismGeneral.Values
