/-
Lemmas only: each turn of the framing of a link is a factor of its value.
-/
import Canon.Lemmas.BareCurves.AxisCube
import Canon.Lemmas.Homfly.Satellite.CoreValue
import Canon.Lemmas.Tangle.FramingClass

/-!
# Turns of the framing

Two framings of one link differ by a number of turns on each curve. Fields that turn equally often
give isotopic links, and one more turn, made on a short piece, is a curl. So each turn is a factor.

## Main results

* `BareCurves.HasTurns.exists_contDiff`: the angle between smooth fields is smooth.
* `BareCurves.IsFramingValue.exists_turn`: one more turn is a factor.
* `BareCurves.IsFramingValue.eq_of_hasTurns`: **each turn of the framing is a factor**.
-/

open Function Homfly Set Skein Knot SkeinStructure.BandBridge
open Homfly.Writhe (axisStrand)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {n : ℕ} {γ f : Fin n → ℝ → R3}

/-- Turned fields along the curves. -/
theorem isCurvesIn_turn (h : IsCurvesIn F γ f) {A : Fin n → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    {k : Fin n → ℤ} (hk : ∀ i t, A i (t + 1) = A i t + k i * (2 * Real.pi)) :
    IsCurvesIn F γ (Writhe.turn γ f A) :=
  ⟨h.1.turn hA hk, h.2⟩

variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V}

/-- The value of a link does not see positive factors and tangential parts of the field. -/
theorem IsFramingValue.eq_of_field (hΦ : IsFramingValue part a Φ) {g : Fin n → ℝ → R3}
    (hf : IsCurvesIn F γ f) (hg : IsCurvesIn F γ g)
    (h : ∀ i t, ∃ r b : ℝ, 0 < r ∧ g i t = r • f i t + b • deriv (γ i) t) :
    Φ ⟨closedCurves γ g, hg.isSurfaceTangle⟩ = Φ ⟨closedCurves γ f, hf.isSurfaceTangle⟩ := by
  refine hΦ.eq_of_mk (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
  rw [points_closedCurves, points_closedCurves]
  exact iUnion_congr fun i => framedPointsOn_eq_of_field _ _ _ (h i)

/-- **One more turn** of the framing of one curve is a factor. -/
theorem IsFramingValue.exists_turn (hΦ : IsFramingValue part a Φ) (h : IsCurvesIn F γ f)
    (j : Fin n) :
    ∃ (A : Fin n → ℝ → ℝ) (hA : ∀ i, ContDiff ℝ ∞ (A i))
      (hk : ∀ i t, A i (t + 1) = A i t + (Pi.single j 1 : Fin n → ℤ) i * (2 * Real.pi)),
      Φ ⟨closedCurves γ (Writhe.turn γ f A), (isCurvesIn_turn h hA hk).isSurfaceTangle⟩ =
        a (part (γ j 0)) • Φ ⟨closedCurves γ f, h.isSurfaceTangle⟩ := by
  classical
  have hT : ContDiff ℝ ∞ (deriv (γ j)) := (h.1.contDiff j).deriv'
  have hν := contDiff_normalPart hT (h.1.contDiff_field j) (h.1.deriv_ne j)
  have hQ := (contDiff_normalQuarter hT hν (h.1.deriv_ne j)).neg
  obtain ⟨l, hl, hl1, hφ, hin⟩ := exists_axisChart h j hQ hν (preservesAt_curveTube h j)
  obtain ⟨B, hB, hB1, hBu⟩ := Writhe.exists_twistAngle (X := fun u => u / l)
    (contDiff_id.div_const l) (a := -3 * l) (b := 3 * l) (by linarith) (by linarith)
    (by field_simp) (by field_simp)
  let A : Fin n → ℝ → ℝ := fun i => if i = j then B else 0
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i => by
    by_cases hi : i = j <;> simp only [A, hi, if_true, if_false]
    · exact hB
    · exact contDiff_const
  have hk : ∀ i t, A i (t + 1) =
      A i t + (Pi.single j 1 : Fin n → ℤ) i * (2 * Real.pi) := fun i t => by
    by_cases hi : i = j
    · subst hi
      simp [A, hB1]
    · simp [A, hi]
  refine ⟨A, hA, hk, ?_⟩
  have h0 : IsCurvesIn F γ (Writhe.turn γ f 0) :=
    isCurvesIn_turn h (fun _ => contDiff_const) (k := 0) fun i t => by simp
  have e0 : ∀ i t, Writhe.turn γ f 0 i t = normalPart (deriv (γ i) t) (f i t) := fun i t => by
    simp [Writhe.turn, normalRot_zero]
  rw [← hΦ.eq_of_field h h0 fun i t => ⟨1, _, one_pos, by
    rw [e0, normalPart, sub_eq_add_neg, ← neg_smul, one_smul]⟩]
  have hz : axisStrand 0 = 0 := by
    ext k; fin_cases k <;> simp [axisStrand]
  have hφ0 : axisCube γ f j l 0 = γ j 0 := by
    have := axisChart_axisStrand (c := γ j) (l := l)
      (p := fun t => -normalQuarter (deriv (γ j) t) (normalPart (deriv (γ j) t) (f j t)))
      (q := fun t => normalPart (deriv (γ j) t) (f j t)) (x := 0) (by simp)
    rwa [hz, mul_zero] at this
  rw [← hφ0]
  refine hΦ.curl _ _ _ hφ (showsPicture_twistedStrand h j hl hin
    ((isCurvesIn_turn h hA hk).1.periodic_field j) fun x hx => ?_)
    (showsPicture_twistedStrand h j hl hin (h0.1.periodic_field j) fun x hx => ?_) ?_
  · have hx' : |l * x| ≤ 3 * l := by
      rw [abs_mul, abs_of_pos hl, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hx) hl.le
    obtain ⟨m, ⟨hm, k, e⟩ | ⟨hm, -⟩⟩ := hBu (l * x)
    · obtain rfl : m = 0 := by
        have h1 := abs_le.1 hx'
        have h2 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      have e1 : A j (l * x) = Writhe.twistTurn 1 x + k * (2 * Real.pi) := by
        simp only [A, if_true]
        rw [e, Int.cast_zero, add_zero, mul_div_cancel_left₀ _ hl.ne', Writhe.twistTurn]
        simp
      rw [Writhe.turn, e1, normalRot_add_int_mul]
    · refine absurd ?_ (hm 0)
      have h1 := abs_le.1 hx'
      simp only [Int.cast_zero, add_zero]
      exact ⟨by linarith [h1.1], h1.2⟩
  · rw [e0, Writhe.twistTurn]
    simp [normalRot_zero]
  · have hoff : ∀ i t, γ i t ∉ axisCube γ f j l '' standardBall →
        Writhe.turn γ f A i t = Writhe.turn γ f 0 i t := fun i t ht => by
      by_cases hi : i = j
      · subst hi
        obtain ⟨m, ⟨hm, -⟩ | ⟨-, k, e⟩⟩ := hBu t
        · have hx : (t + m) / l ∈ Icc (-3 : ℝ) 3 := by
            rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hl, div_le_iff₀ hl]
            exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩
          refine absurd ⟨axisStrand ((t + m) / l), (Writhe.axisStrand_mem_iff _).2 hx,
            (axisChart_axisStrand hx).trans ?_⟩ ht
          have h1 := (h.1.periodic i).int_mul m t
          rw [mul_one] at h1
          rw [mul_div_cancel₀ _ hl.ne', h1]
        · have e1 : A i t = 0 + k * (2 * Real.pi) := by simp [A, e]
          rw [Writhe.turn, e1, normalRot_add_int_mul, e0, normalRot_zero]
      · simp [Writhe.turn, A, hi]
    rw [AgreeOff, points_closedCurves, points_closedCurves]
    ext q
    simp only [Set.mem_sdiff, mem_iUnion, mem_preimage]
    constructor
    all_goals
      rintro ⟨⟨i, τ, hu, x, y, w, hx, hy, rfl⟩, hq⟩
      refine ⟨⟨i, τ, hu, x, y, w, hx, hy, ?_⟩, hq⟩
      rw [hoff i τ hq]

/-- Fields that turn equally often have the same value. -/
theorem IsFramingValue.turn_eq_turn (hΦ : IsFramingValue part a Φ) (h : IsCurvesIn F γ f)
    {A B : Fin n → ℝ → ℝ} (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {k : Fin n → ℤ} (hAk : ∀ i t, A i (t + 1) = A i t + k i * (2 * Real.pi))
    (hBk : ∀ i t, B i (t + 1) = B i t + k i * (2 * Real.pi)) :
    Φ ⟨closedCurves γ (Writhe.turn γ f A), (isCurvesIn_turn h hA hAk).isSurfaceTangle⟩ =
      Φ ⟨closedCurves γ (Writhe.turn γ f B), (isCurvesIn_turn h hB hBk).isSurfaceTangle⟩ := by
  refine hΦ.eq_of_mk (curveClass_eq_of_family (isCurvesIn_turn h hA hAk) (isCurvesIn_turn h hB hBk)
    (fun _ => γ) (fun u => Writhe.turn γ f fun i t => (1 - u) * A i t + u * B i t)
    (fun i => (h.1.contDiff i).comp contDiff_snd)
    (fun i => contDiff_normalRot ((h.1.contDiff i).deriv'.comp contDiff_snd)
      ((contDiff_normalPart ((h.1.contDiff i).deriv') (h.1.contDiff_field i)
        (h.1.deriv_ne i)).comp contDiff_snd)
      (((contDiff_const.sub contDiff_fst).mul ((hA i).comp contDiff_snd)).add
        (contDiff_fst.mul ((hB i).comp contDiff_snd))) fun p => h.1.deriv_ne i p.2)
    (fun u _ => isCurvesIn_turn h (k := k) (fun i => ((hA i).const_smul (1 - u)).add
      ((hB i).const_smul u)) fun i t => by rw [hAk, hBk]; ring) rfl ?_ rfl ?_)
  · simp
  · simp

/-- The angle between smooth fields is smooth. -/
theorem HasTurns.exists_contDiff {T f g : ℝ → R3} {k : ℤ} (h : HasTurns T f g k)
    (hT : ContDiff ℝ ∞ T) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 1) = θ t + k * (2 * Real.pi)) ∧
      ∀ t, ∃ r b : ℝ, 0 < r ∧
        g t = r • normalRot (T t) (normalPart (T t) (f t)) (θ t) + b • T t := by
  obtain ⟨θ, hθ, hk, hfg⟩ := h
  choose hTf r hr b hb using hfg
  refine ⟨θ, ?_, hk, fun t => ⟨r t, b t, hr t, hb t⟩⟩
  have h0 : ∀ t, T t ≠ 0 := fun t => (hTf t).ne_zero 0
  let s : ℝ → ℝ := fun t => r t * ‖normalPart (T t) (f t)‖ ^ 2
  have hs : ∀ t, 0 < s t := fun t =>
    mul_pos (hr t) (pow_pos (norm_pos_iff.2 (normalPart_ne_zero_of_indep (hTf t)).2) 2)
  have hq : ∀ t, normalCoord (T t) (f t) (g t) = s t * Complex.exp (θ t * Complex.I) := fun t =>
    normalCoord_eq (h0 t) (hb t)
  have hs0 : ∀ t, (s t : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (hs t).ne'
  obtain ⟨L, hL, hL0, hqL⟩ := TangleB.Curve.exists_contDiff_log (contDiff_normalCoord hT hf hg h0)
    fun t => by
      rw [hq]
      exact mul_ne_zero (hs0 t) (Complex.exp_ne_zero _)
  have e : θ = fun t => θ 0 + (L t).im := funext fun t => by
    have h1 := eqOn_of_exp_eq isPreconnected_univ (g := fun t => (θ t : ℂ) * Complex.I)
      (h := fun t => ((θ 0 + (L t).im : ℝ) : ℂ) * Complex.I) (by fun_prop)
      (by have := hL.continuous; fun_prop) (fun t _ => ?_) (mem_univ 0) (by simp [hL0]) (mem_univ t)
    · simpa using congrArg Complex.im h1
    · have h2 := hqL t
      rw [hq, hq] at h2
      have h3 := congrArg norm h2
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp, mul_one, mul_one,
        Complex.norm_of_nonneg (hs t).le,
        Complex.norm_of_nonneg (hs 0).le] at h3
      refine mul_left_cancel₀ (hs0 t) (h2.trans ?_)
      rw [h3]
      push_cast
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [← Complex.re_add_im (L t)]
      ring
  rw [e]
  exact contDiff_const.add (Complex.imCLM.contDiff.comp hL)

/-- A function of integers that is multiplied by a unit at each step. -/
theorem eq_prod_smul_of_single {P : (Fin n → ℤ) → V} {u : Fin n → Rˣ}
    (h : ∀ k j, P (k + Pi.single j 1) = u j • P k) (k : Fin n → ℤ) :
    P k = (∏ j, u j ^ k j) • P 0 := by
  let S : AddSubgroup (Fin n → ℤ) :=
    { carrier := {x | ∀ k, P (k + x) = (∏ j, u j ^ x j) • P k}
      zero_mem' := fun k => by simp
      add_mem' := fun {x y} hx hy k => by
        rw [← add_assoc, hy, hx, smul_smul, ← Finset.prod_mul_distrib]
        simp only [Pi.add_apply, zpow_add, mul_comm]
      neg_mem' := fun {x} hx k => by
        have h1 := hx (k + -x)
        rw [neg_add_cancel_right] at h1
        rw [h1, smul_smul, ← Finset.prod_mul_distrib]
        simp }
  have hS : ∀ j, Pi.single j 1 ∈ S := fun j k => by
    rw [h]
    congr 1
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hk : k ∈ S := by
    rw [pi_eq_sum_univ k]
    refine S.sum_mem fun j _ => S.zsmul_mem ?_ _
    convert hS j using 1
    funext i
    simp [Pi.single_apply, eq_comm]
  simpa using hk 0

/-- **Each turn of the framing** of a curve is a factor. -/
theorem IsFramingValue.eq_of_hasTurns (hΦ : IsFramingValue part a Φ) {g : Fin n → ℝ → R3}
    (hf : IsCurvesIn F γ f) (hg : IsCurvesIn F γ g) (k : Fin n → ℤ)
    (hk : ∀ j, HasTurns (deriv (γ j)) (f j) (g j) (k j)) :
    Φ ⟨closedCurves γ g, hg.isSurfaceTangle⟩ =
      (∏ j, a (part (γ j 0)) ^ k j : Rˣ) • Φ ⟨closedCurves γ f, hf.isSurfaceTangle⟩ := by
  let L : (Fin n → ℤ) → Fin n → ℝ → ℝ := fun k i t => k i * (2 * Real.pi * t)
  have hL : ∀ k i, ContDiff ℝ ∞ (L k i) := fun k i =>
    contDiff_const.mul (contDiff_const.mul contDiff_id)
  have hLk : ∀ k i t, L k i (t + 1) = L k i t + k i * (2 * Real.pi) := fun k i t => by
    simp only [L]
    ring
  let P : (Fin n → ℤ) → V := fun k =>
    Φ ⟨closedCurves γ (Writhe.turn γ f (L k)), (isCurvesIn_turn hf (hL k) (hLk k)).isSurfaceTangle⟩
  have hP : ∀ k j, P (k + Pi.single j 1) = a (part (γ j 0)) • P k := fun k j => by
    obtain ⟨A, hA, hAk, e⟩ := hΦ.exists_turn (isCurvesIn_turn hf (hL k) (hLk k)) j
    have e1 : Writhe.turn γ (Writhe.turn γ f (L k)) A =
        Writhe.turn γ f fun i t => L k i t + A i t := by
      funext i t
      have hT := hf.1.deriv_ne i t
      have hν := inner_normalPart hT (f i t)
      simp only [Writhe.turn]
      rw [normalPart_of_inner_eq_zero (inner_normalRot hν _), normalRot_normalRot hT hν]
    refine Eq.trans ?_ e
    refine (hΦ.turn_eq_turn hf (hL _) (fun i => (hL k i).add (hA i)) (hLk _) fun i t => ?_).trans
      (congrArg Φ (Subtype.ext (congrArg (closedCurves γ) e1.symm)))
    rw [hLk, hAk, Pi.add_apply]
    push_cast
    ring
  choose θ hθ hθk hθg using fun j =>
    (hk j).exists_contDiff (hf.1.contDiff j).deriv' (hf.1.contDiff_field j) (hg.1.contDiff_field j)
  have h0 : P 0 = Φ ⟨closedCurves γ f, hf.isSurfaceTangle⟩ :=
    hΦ.eq_of_field hf (isCurvesIn_turn hf (hL 0) (hLk 0)) fun i t => ⟨1, _, one_pos, by
      simp only [Writhe.turn, L, Pi.zero_apply, Int.cast_zero, zero_mul, normalRot_zero]
      rw [normalPart, sub_eq_add_neg, ← neg_smul, one_smul]⟩
  rw [← h0, ← eq_prod_smul_of_single hP]
  exact (hΦ.eq_of_field (isCurvesIn_turn hf hθ hθk) hg hθg).trans
    (hΦ.turn_eq_turn hf hθ (hL k) hθk (hLk k))

end BareCurves
