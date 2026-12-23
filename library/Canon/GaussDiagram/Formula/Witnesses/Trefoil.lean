import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.Lemmas.GaussDiagram.Formula.KinkCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The long trefoil

A long knot with a regular projection with three crossings: in the middle the curve is a multiple
in each coordinate of `(t ^ 3 - 3 t, t ^ 4 - 4 t ^ 2, t ^ 5 - 10 t)`, and for `|t|` above `7 / 2`
it is the fixed line.

## Main results

* `Knot.LongKnot.Trefoil.knot`: the long trefoil.
* `Knot.LongKnot.Trefoil.hasGaussDiagram_knot`: its Gauss diagram, three positive arrows each
  crossing the other two.
-/

open scoped ContDiff

namespace Knot.LongKnot.Trefoil

/-- The cut-off: `1` for `|t| ≤ 5 / 2` and `0` for `|t| ≥ 7 / 2`. -/
noncomputable def cutoff (t : ℝ) : ℝ := Real.smoothTransition ((49 / 4 - t ^ 2) / 6)

/-- The first coordinate. -/
noncomputable def coordX (t : ℝ) : ℝ := t + cutoff t * ((t ^ 3 - 3 * t) / 10 - t)

/-- The second coordinate. -/
noncomputable def coordY (t : ℝ) : ℝ := cutoff t * (t ^ 4 - 4 * t ^ 2)

/-- The height. -/
noncomputable def coordZ (t : ℝ) : ℝ := cutoff t * (t ^ 5 - 10 * t)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- In the middle the cut-off is `1`. -/
theorem cutoff_eq_one {t : ℝ} (h : |t| ≤ 5 / 2) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t, abs_nonneg t])

/-- Far out the cut-off vanishes. -/
theorem cutoff_eq_zero {t : ℝ} (h : 7 / 2 ≤ |t|) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

/-- The derivative of the cut-off: a nonnegative factor, which vanishes outside
`25 / 4 < t ^ 2 < 49 / 4`, times `- t / 3`. -/
theorem hasDerivAt_cutoff (t : ℝ) :
    ∃ d, HasDerivAt cutoff (d * (-t / 3)) t ∧ 0 ≤ d ∧ (|t| ≤ 5 / 2 → d = 0) ∧
      (49 / 4 ≤ t ^ 2 → d = 0) := by
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((49 / 4 - t ^ 2) / 6)) ((49 / 4 - t ^ 2) / 6) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hin : HasDerivAt (fun x : ℝ => (49 / 4 - x ^ 2) / 6) (-t / 3) t :=
    ((((hasDerivAt_id t).pow 2).const_sub (49 / 4)).div_const 6).congr_deriv (by simp; ring)
  refine ⟨_, hd.comp t hin, ?_, fun h => ?_, fun h => ?_⟩
  · refine ge_of_tendsto hd.tendsto_slope (eventually_nhdsWithin_of_forall fun y hy => ?_)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.1 hy) with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (Real.smoothTransition.monotone hlt.le))
        (sub_nonpos.2 hlt.le)
    · exact div_nonneg (sub_nonneg.2 (Real.smoothTransition.monotone hgt.le))
        (sub_nonneg.2 hgt.le)
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.smoothTransition.one_of_one_le (x := (49 / 4 - t ^ 2) / 6)
      (by nlinarith [sq_abs t, abs_nonneg t])]
    exact Real.smoothTransition.le_one x
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.smoothTransition.zero_of_nonpos (x := (49 / 4 - t ^ 2) / 6) (by linarith)]
    exact Real.smoothTransition.nonneg x

/-- The velocities of the first two coordinates: positive in the first outside the middle, those
of the polynomials in the middle. -/
theorem hasDerivAt_coord (t : ℝ) :
    ∃ x' y', HasDerivAt coordX x' t ∧ HasDerivAt coordY y' t ∧ (5 / 2 < |t| → 0 < x') ∧
      (|t| ≤ 5 / 2 → x' = (3 * t ^ 2 - 3) / 10 ∧ y' = 4 * t ^ 3 - 8 * t) := by
  obtain ⟨d, hd, hd0, hmid, hfar⟩ := hasDerivAt_cutoff t
  have hf : HasDerivAt (fun x : ℝ => (x ^ 3 - 3 * x) / 10 - x) ((3 * t ^ 2 - 3) / 10 - 1) t :=
    (((((hasDerivAt_id t).pow 3).sub ((hasDerivAt_id t).const_mul 3)).div_const 10).sub
      (hasDerivAt_id t)).congr_deriv (by simp)
  have hg : HasDerivAt (fun x : ℝ => x ^ 4 - 4 * x ^ 2) (4 * t ^ 3 - 8 * t) t :=
    (((hasDerivAt_id t).pow 4).sub (((hasDerivAt_id t).pow 2).const_mul 4)).congr_deriv
      (by simp; ring)
  refine ⟨_, _, (hasDerivAt_id t).add (hd.mul hf), hd.mul hg, fun h => ?_, fun h => ?_⟩
  · have ht : 25 / 4 < t ^ 2 := by nlinarith [sq_abs t]
    have h0 := Real.smoothTransition.nonneg ((49 / 4 - t ^ 2) / 6)
    have h1 := Real.smoothTransition.le_one ((49 / 4 - t ^ 2) / 6)
    change 0 ≤ cutoff t at h0
    change cutoff t ≤ 1 at h1
    have hprod : 0 ≤ d * (-t / 3) * ((t ^ 3 - 3 * t) / 10 - t) := by
      rcases le_or_gt (49 / 4) (t ^ 2) with hle | hlt
      · simp [hfar hle]
      · have : d * (-t / 3) * ((t ^ 3 - 3 * t) / 10 - t) = d * (t ^ 2 * (13 - t ^ 2)) / 30 := by
          ring
        rw [this]
        exact div_nonneg (mul_nonneg hd0 (mul_nonneg (sq_nonneg t) (by linarith))) (by norm_num)
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ (3 * t ^ 2 - 3) / 10 by nlinarith)]
    · rw [h1]
      nlinarith
  · simp [hmid h, cutoff_eq_one h]

/-- The first coordinate is smooth. -/
theorem contDiff_coordX : ContDiff ℝ ∞ coordX :=
  contDiff_id.add (contDiff_cutoff.mul
    ((((contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)).div_const _).sub contDiff_id))

/-- Beyond the middle the first coordinate increases. -/
theorem strictMonoOn_coordX :
    StrictMonoOn coordX (Set.Ici (5 / 2)) ∧ StrictMonoOn coordX (Set.Iic (-(5 / 2))) := by
  have hpos : ∀ t, 5 / 2 < |t| → 0 < deriv coordX t := fun t ht => by
    obtain ⟨x', y', hx, -, hp, -⟩ := hasDerivAt_coord t
    rw [hx.deriv]
    exact hp ht
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_coordX.continuous.continuousOn
      fun t ht => hpos t ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    exact ht.trans_le (le_abs_self t)
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_coordX.continuous.continuousOn
      fun t ht => hpos t ?_
    rw [interior_Iic, Set.mem_Iio] at ht
    linarith [neg_le_abs t]

/-- The first coordinate takes its values from the middle nowhere else, and no other value
twice. -/
theorem abs_lt_of_coordX_eq {s t : ℝ} (hst : s ≠ t) (h : coordX s = coordX t) :
    |s| < 5 / 2 ∧ |t| < 5 / 2 := by
  have hv : coordX (5 / 2) = 13 / 16 ∧ coordX (-(5 / 2)) = -(13 / 16) := by
    constructor <;> rw [coordX, cutoff_eq_one (by norm_num)] <;> norm_num
  have high : ∀ x, 5 / 2 ≤ x → 13 / 16 ≤ coordX x := fun x hx => hv.1 ▸
    strictMonoOn_coordX.1.monotoneOn Set.self_mem_Ici hx hx
  have low : ∀ x, x ≤ -(5 / 2) → coordX x ≤ -(13 / 16) := fun x hx => hv.2 ▸
    strictMonoOn_coordX.2.monotoneOn hx Set.self_mem_Iic hx
  have mid : ∀ x, |x| < 5 / 2 → |coordX x| < 13 / 16 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rw [coordX, cutoff_eq_one hx.le, abs_lt]
    constructor <;> nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2),
      sq_nonneg (x + 5 / 4), sq_nonneg (x - 5 / 4)]
  suffices H : ∀ p q, p ≠ q → coordX p = coordX q → |p| < 5 / 2 from
    ⟨H s t hst h, H t s hst.symm h.symm⟩
  intro p q hpq hX
  by_contra hp
  rcases le_abs.1 (not_lt.1 hp) with hp | hp
  · rcases lt_or_ge |q| (5 / 2) with hq | hq
    · have := (abs_lt.1 (mid q hq)).2
      linarith [high p hp]
    · rcases le_abs.1 hq with hq | hq
      · exact hpq (strictMonoOn_coordX.1.injOn hp hq hX)
      · linarith [high p hp, low q (by linarith)]
  · have hp' : p ≤ -(5 / 2) := by linarith
    rcases lt_or_ge |q| (5 / 2) with hq | hq
    · have := (abs_lt.1 (mid q hq)).1
      linarith [low p hp']
    · rcases le_abs.1 hq with hq | hq
      · linarith [low p hp', high q hq]
      · exact hpq (strictMonoOn_coordX.2.injOn hp' (show q ≤ -(5 / 2) by linarith) hX)

/-- Two parameters over one point: opposite with square `3`, or with product `-1` and sum of
square `2`. -/
theorem crossing {s t : ℝ} (hst : s ≠ t) (hX : coordX s = coordX t) (hY : coordY s = coordY t) :
    |s| < 5 / 2 ∧ |t| < 5 / 2 ∧
      ((t = -s ∧ s ^ 2 = 3) ∨ (s * t = -1 ∧ (s + t) ^ 2 = 2)) := by
  obtain ⟨hs, ht⟩ := abs_lt_of_coordX_eq hst hX
  refine ⟨hs, ht, ?_⟩
  simp only [coordX, coordY, cutoff_eq_one hs.le, cutoff_eq_one ht.le] at hX hY
  have hne := sub_ne_zero.2 hst
  have e1 : (s - t) * (s ^ 2 + s * t + t ^ 2 - 3) = 0 := by linear_combination 10 * hX
  have e2 : (s - t) * ((s + t) * (s ^ 2 + t ^ 2 - 4)) = 0 := by linear_combination hY
  have e1' := (mul_eq_zero.1 e1).resolve_left hne
  rcases mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hne) with h | h
  · obtain rfl : t = -s := by linarith
    exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- The heights at the two parameters over one point differ, by `t - s` when their product is
`-1`. -/
theorem coordZ_sub {s t : ℝ} (hs : |s| < 5 / 2) (ht : |t| < 5 / 2) :
    (t = -s → s ^ 2 = 3 → coordZ s - coordZ t = -2 * s) ∧
      (s * t = -1 → (s + t) ^ 2 = 2 → coordZ s - coordZ t = s - t) := by
  simp only [coordZ, cutoff_eq_one hs.le, cutoff_eq_one ht.le]
  constructor
  · rintro rfl h
    linear_combination 2 * s * (s ^ 2 + 3) * h
  · intro h h'
    have e : s ^ 2 + t ^ 2 = 4 := by linarith
    have key : s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 - 10 = 1 := by
      linear_combination (s ^ 2 + t ^ 2 + 4 - 1) * e + (-(s * t - 1) + (s ^ 2 + t ^ 2)) * h
    linear_combination (s - t) * key

/-- The curve of the long trefoil. -/
noncomputable def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[coordX t, coordY t, coordZ t]

/-- The projection of the curve has an injective velocity map. -/
theorem velocity_ne_zero {t x' y' : ℝ} (hp : 5 / 2 < |t| → 0 < x')
    (hm : |t| ≤ 5 / 2 → x' = (3 * t ^ 2 - 3) / 10 ∧ y' = 4 * t ^ 3 - 8 * t) :
    x' ≠ 0 ∨ y' ≠ 0 := by
  rcases lt_or_ge (5 / 2) |t| with h | h
  · exact Or.inl (hp h).ne'
  · obtain ⟨rfl, rfl⟩ := hm h
    by_contra hc
    rw [not_or, not_ne_iff, not_ne_iff] at hc
    have h2 : t ^ 2 = 1 := by linarith [hc.1]
    have h3 : 4 * t = 0 := by linear_combination -hc.2 + 4 * t * h2
    obtain rfl : t = 0 := by linarith
    norm_num at h2

/-- The long trefoil. -/
noncomputable def knot : LongKnot where
  toFun := curve
  contDiff' := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact contDiff_coordX
    · exact contDiff_cutoff.mul ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2)))
    · exact contDiff_cutoff.mul ((contDiff_id.pow 5).sub (contDiff_const.mul contDiff_id))
  deriv_ne_zero' t := by
    obtain ⟨x', y', hx, hy, hp, hm⟩ := hasDerivAt_coord t
    obtain ⟨d, hd, -⟩ := hasDerivAt_cutoff t
    have h : HasDerivAt (fun u => ![coordX u, coordY u, coordZ u])
        ![x', y', deriv coordZ t] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hx
      · exact hy
      · exact (hd.mul (((hasDerivAt_id t).pow 5).sub
          ((hasDerivAt_id t).const_mul 10))).differentiableAt.hasDerivAt
    have h₂ : HasDerivAt (fun u => !₂[coordX u, coordY u, coordZ u]) !₂[x', y', deriv coordZ t] t :=
      (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h
    have h' : HasDerivAt curve !₂[x', y', deriv coordZ t] t := h₂
    rw [h'.deriv]
    intro e
    rcases velocity_ne_zero hp hm with h | h
    · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
    · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e)
  injective' s t e := by
    by_contra hst
    have h0 : coordX s = coordX t := by
      simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 : coordY s = coordY t := by
      simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have h2 : coordZ s = coordZ t := by
      simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    obtain ⟨hs, ht, ⟨hc, hc'⟩ | ⟨hc, hc'⟩⟩ := crossing hst h0 h1
    · have := (coordZ_sub hs ht).1 hc hc'
      exact hst (by linarith)
    · have := (coordZ_sub hs ht).2 hc hc'
      exact hst (by linarith)
  eq_line' := ⟨7 / 2, fun t ht => by
    simp [curve, line, coordX, coordY, coordZ, cutoff_eq_zero ht]⟩

/-- The projection of the long trefoil. -/
theorem proj_knot (t : ℝ) : knot.proj t = !₂[coordX t, coordY t] := by
  ext i
  fin_cases i <;> simp [proj, knot, curve, Diagram.vertProj]

/-- The velocity of the projection. -/
theorem deriv_proj_knot {t x' y' : ℝ} (hx : HasDerivAt coordX x' t) (hy : HasDerivAt coordY y' t) :
    deriv knot.proj t = !₂[x', y'] := by
  have h : HasDerivAt (fun u => ![coordX u, coordY u]) ![x', y'] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hx
    · exact hy
  rw [funext proj_knot]
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h).deriv

/-- Two parameters over one point satisfy the equations of the crossings. -/
theorem crossing_proj {s t : ℝ} (hst : s ≠ t) (h : knot.proj s = knot.proj t) :
    |s| < 5 / 2 ∧ |t| < 5 / 2 ∧
      ((t = -s ∧ s ^ 2 = 3) ∨ (s * t = -1 ∧ (s + t) ^ 2 = 2)) := by
  rw [proj_knot, proj_knot] at h
  exact crossing hst (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

/-- The oriented area of the two velocities over a crossing. -/
theorem planeDet_velocity {s t : ℝ} (hs : |s| < 5 / 2) (ht : |t| < 5 / 2) :
    (t = -s → s ^ 2 = 3 →
        Diagram.planeDet (deriv knot.proj s) (deriv knot.proj t) = -(24 / 5 * s)) ∧
      (s * t = -1 → (s + t) ^ 2 = 2 →
        Diagram.planeDet (deriv knot.proj s) (deriv knot.proj t) = 12 / 5 * (s - t)) := by
  obtain ⟨x, y, hx, hy, -, hm⟩ := hasDerivAt_coord s
  obtain ⟨x', y', hx', hy', -, hm'⟩ := hasDerivAt_coord t
  obtain ⟨rfl, rfl⟩ := hm hs.le
  obtain ⟨rfl, rfl⟩ := hm' ht.le
  rw [deriv_proj_knot hx hy, deriv_proj_knot hx' hy']
  constructor
  · rintro rfl h
    simp [Diagram.planeDet]
    linear_combination -(12 / 5 * s * (s ^ 2)) * h
  · intro h h'
    have e : s ^ 2 + t ^ 2 = 4 := by linarith
    simp [Diagram.planeDet]
    linear_combination (-(6 / 5) * (s - t) * (s * t - 1) - 6 / 5 * (s - t)) * h +
      6 / 5 * (s - t) * e

/-- The vertical projection of the long trefoil is regular. -/
theorem isRegular_knot : knot.IsRegular := by
  refine ⟨fun t => ?_, fun s t hst h => ?_, fun s t u h h' => ?_⟩
  · obtain ⟨x', y', hx, hy, hp, hm⟩ := hasDerivAt_coord t
    rw [deriv_proj_knot hx hy]
    intro e
    rcases velocity_ne_zero hp hm with h | h
    · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)
    · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e)
  · have hdet : Diagram.planeDet (deriv knot.proj s) (deriv knot.proj t) ≠ 0 := by
      obtain ⟨hs, ht, ⟨hc, hc'⟩ | ⟨hc, hc'⟩⟩ := crossing_proj hst h
      · rw [(planeDet_velocity hs ht).1 hc hc']
        intro e
        exact hst (by linarith)
      · rw [(planeDet_velocity hs ht).2 hc hc']
        intro e
        exact hst (by linarith)
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpq
    simp at h0 h1
    constructor
    · refine (mul_eq_zero.1 (?_ : p * Diagram.planeDet (deriv knot.proj s)
        (deriv knot.proj t) = 0)).resolve_right hdet
      simp only [Diagram.planeDet]
      linear_combination (deriv knot.proj t 1) * h0 - (deriv knot.proj t 0) * h1
    · refine (mul_eq_zero.1 (?_ : q * Diagram.planeDet (deriv knot.proj s)
        (deriv knot.proj t) = 0)).resolve_right hdet
      simp only [Diagram.planeDet]
      linear_combination (deriv knot.proj s 0) * h1 - (deriv knot.proj s 1) * h0
  · by_contra hne
    simp only [not_or] at hne
    obtain ⟨hst, htu, hsu⟩ := hne
    obtain ⟨-, -, c1⟩ := crossing_proj hst h
    obtain ⟨-, -, c2⟩ := crossing_proj hsu (h.trans h')
    rcases c1 with ⟨rfl, a1⟩ | ⟨a1, a2⟩ <;> rcases c2 with ⟨rfl, b1⟩ | ⟨b1, b2⟩
    · exact htu rfl
    · have : u ^ 2 * 3 = 1 := by linear_combination (s * u - 1) * b1 - u ^ 2 * a1
      nlinarith
    · have : t ^ 2 * 3 = 1 := by linear_combination (s * t - 1) * a1 - t ^ 2 * b1
      nlinarith
    · have hs0 : s ≠ 0 := fun e => by rw [e, zero_mul] at a1; norm_num at a1
      exact htu (mul_left_cancel₀ hs0 (a1.trans b1.symm))

/-- The Gauss diagram of the long trefoil: three positive arrows each crossing the other two,
head first. -/
def diagram : BasedGaussDiagram where
  arrows := 3
  partner := ![3, 4, 5, 0, 1, 2]
  isHead := ![true, false, true, false, true, false]
  sign := fun _ => 1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-- The long trefoil has the Gauss diagram `diagram`. -/
theorem hasGaussDiagram_knot : knot.HasGaussDiagram diagram := by
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = 3 :=
    ⟨√3, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨p, hp, hp2⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ^ 2 = 2 :=
    ⟨√2, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = 6 :=
    ⟨√6, Real.sqrt_nonneg 6, Real.sq_sqrt (by norm_num)⟩
  have r1 : (17 / 10 : ℝ) < r ∧ r < 9 / 5 := ⟨by nlinarith, by nlinarith⟩
  have p1 : (7 / 5 : ℝ) < p ∧ p < 3 / 2 := ⟨by nlinarith, by nlinarith⟩
  have q1 : (12 / 5 : ℝ) < q ∧ q < 5 / 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a, rfl⟩ : ∃ a, a = (q + p) / 2 := ⟨_, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, b = (q - p) / 2 := ⟨_, rfl⟩
  have hsmall : ∀ x : ℝ, -(5 / 2) < x → x < 5 / 2 → |x| < 5 / 2 := fun x h h' => abs_lt.2 ⟨h, h'⟩
  have hproj : ∀ {s t : ℝ}, |s| < 5 / 2 → |t| < 5 / 2 → s ^ 2 + s * t + t ^ 2 = 3 →
      (s + t) * (s ^ 2 + t ^ 2 - 4) = 0 → knot.proj s = knot.proj t := by
    intro s t hs ht e1 e2
    rw [proj_knot, proj_knot]
    simp only [coordX, coordY, cutoff_eq_one hs.le, cutoff_eq_one ht.le, one_mul]
    rw [show s + ((s ^ 3 - 3 * s) / 10 - s) = t + ((t ^ 3 - 3 * t) / 10 - t) by
      linear_combination (s - t) / 10 * e1,
      show s ^ 4 - 4 * s ^ 2 = t ^ 4 - 4 * t ^ 2 by linear_combination (s - t) * e2]
  have sa := hsmall (-((q + p) / 2)) (by linarith) (by linarith)
  have sa' := hsmall ((q + p) / 2) (by linarith) (by linarith)
  have sb := hsmall (-((q - p) / 2)) (by linarith) (by linarith)
  have sb' := hsmall ((q - p) / 2) (by linarith) (by linarith)
  have sr := hsmall (-r) (by linarith) (by linarith)
  have sr' := hsmall r (by linarith) (by linarith)
  have m1 : -((q + p) / 2) * ((q - p) / 2) = -1 := by linarith
  have m2 : (-((q + p) / 2) + (q - p) / 2) ^ 2 = 2 := by linarith
  have n1 : -((q - p) / 2) * ((q + p) / 2) = -1 := by linarith
  have n2 : (-((q - p) / 2) + (q + p) / 2) ^ 2 = 2 := by linarith
  have pa := hproj sa sb' (by linarith) (mul_eq_zero.2 (Or.inr (by linarith)))
  have pb := hproj sb sa' (by linarith) (mul_eq_zero.2 (Or.inr (by linarith)))
  have pr := hproj sr sr' (by linarith) (mul_eq_zero.2 (Or.inl (by linarith)))
  have za := (coordZ_sub sa sb').2 m1 m2
  have zb := (coordZ_sub sb sa').2 n1 n2
  have zr := (coordZ_sub sr sr').1 (by ring) (by linarith)
  refine ⟨isRegular_knot, (![-((q + p) / 2), -r, -((q - p) / 2), (q - p) / 2, r, (q + p) / 2] :
    Fin 6 → ℝ), ?_, fun i => ?_, fun i hi => ?_, fun s t hst h => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp <;> linarith
  · change Fin 6 at i
    fin_cases i
    · refine ⟨pa, ?_⟩
      change true = true ↔ coordZ (-((q + p) / 2)) < coordZ ((q - p) / 2)
      simp only [true_iff]; linarith
    · refine ⟨pr, ?_⟩
      change false = true ↔ coordZ (-r) < coordZ r
      simp only [Bool.false_eq_true, false_iff, not_lt]; linarith
    · refine ⟨pb, ?_⟩
      change true = true ↔ coordZ (-((q - p) / 2)) < coordZ ((q + p) / 2)
      simp only [true_iff]; linarith
    · refine ⟨pa.symm, ?_⟩
      change false = true ↔ coordZ ((q - p) / 2) < coordZ (-((q + p) / 2))
      simp only [Bool.false_eq_true, false_iff, not_lt]; linarith
    · refine ⟨pr.symm, ?_⟩
      change true = true ↔ coordZ r < coordZ (-r)
      simp only [true_iff]; linarith
    · refine ⟨pb.symm, ?_⟩
      change false = true ↔ coordZ ((q + p) / 2) < coordZ (-((q - p) / 2))
      simp only [Bool.false_eq_true, false_iff, not_lt]; linarith
  · change Fin 6 at i
    fin_cases i <;> first
      | exact absurd hi (by decide)
      | refine iff_of_true rfl ?_
    · change 0 < Diagram.planeDet (deriv knot.proj ((q - p) / 2))
        (deriv knot.proj (-((q + p) / 2)))
      rw [(planeDet_velocity sb' sa).2 (by linarith) (by linarith)]
      linarith
    · change 0 < Diagram.planeDet (deriv knot.proj ((q + p) / 2))
        (deriv knot.proj (-((q - p) / 2)))
      rw [(planeDet_velocity sa' sb).2 (by linarith) (by linarith)]
      linarith
    · change 0 < Diagram.planeDet (deriv knot.proj (-r)) (deriv knot.proj r)
      rw [(planeDet_velocity sr sr').1 (by ring) (by linarith)]
      linarith
  · obtain ⟨-, -, ⟨-, hc⟩ | ⟨hc, hc'⟩⟩ := crossing_proj hst h
    · rcases mul_eq_zero.1 (show (s - r) * (s + r) = 0 by linear_combination hc - hr2) with e | e
      · exact ⟨(4 : Fin 6), by simp; linarith⟩
      · exact ⟨(1 : Fin 6), by simp; linarith⟩
    · rcases mul_eq_zero.1 (show (s + t - p) * (s + t + p) = 0 by
        linear_combination hc' - hp2) with e | e
      · rcases mul_eq_zero.1 (show (s - (q + p) / 2) * (s + (q - p) / 2) = 0 by
          linear_combination s * e - hc - hq2 / 4 + hp2 / 4) with e' | e'
        · exact ⟨(5 : Fin 6), by simp; linarith⟩
        · exact ⟨(2 : Fin 6), by simp; linarith⟩
      · rcases mul_eq_zero.1 (show (s + (q + p) / 2) * (s - (q - p) / 2) = 0 by
          linear_combination s * e - hc - hq2 / 4 + hp2 / 4) with e' | e'
        · exact ⟨(0 : Fin 6), by simp; linarith⟩
        · exact ⟨(3 : Fin 6), by simp; linarith⟩

end Knot.LongKnot.Trefoil
