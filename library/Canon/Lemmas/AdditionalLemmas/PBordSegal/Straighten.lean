import Canon.Lemmas.AdditionalLemmas.PBordSegal.Move

/-!
# Families of bordisms with fixed intervals, one coordinate at a time

Ordered intervals are moved in three steps to fixed intervals with gaps between them: they shrink
until they are separated, the coordinate moves to stairs with these steps, and the steps move to the
fixed intervals.

## Main definitions

* `AdditionalLemmas.PBordSegal.mix`: convex combinations of families of intervals.
* `AdditionalLemmas.PBordSegal.shrink`: small separated intervals within given ordered ones.

## Main results

* `AdditionalLemmas.PBordSegal.isMove_straighten`: the move to fixed intervals.
-/

open HigherBord Set
open scoped ContDiff

namespace AdditionalLemmas.PBordSegal

variable {k l : ℕ}

/-- The convex combination of two families of intervals, with the weight `smoothTransition (τ s)` on
the second one. -/
noncomputable def mix (τ : ExtSimplex l → ℝ) (hτ : ExtSimplex.IsSmooth τ) (I J : IntSimplex k l) :
    IntSimplex k l where
  a c s := (1 - Real.smoothTransition (τ s)) * I.a c s + Real.smoothTransition (τ s) * J.a c s
  b c s := (1 - Real.smoothTransition (τ s)) * I.b c s + Real.smoothTransition (τ s) * J.b c s
  smooth_a c := by
    have h := hτ.comp_contDiff Real.smoothTransition.contDiff
    exact (((ExtSimplex.isSmooth_const 1).sub h).mul (I.smooth_a c)).add (h.mul (J.smooth_a c))
  smooth_b c := by
    have h := hτ.comp_contDiff Real.smoothTransition.contDiff
    exact (((ExtSimplex.isSmooth_const 1).sub h).mul (I.smooth_b c)).add (h.mul (J.smooth_b c))
  lt c s := by
    have h0 := Real.smoothTransition.nonneg (τ s)
    have h1 := Real.smoothTransition.le_one (τ s)
    nlinarith [I.lt c s, J.lt c s, mul_nonneg h0 (sub_nonneg.2 (J.lt c s).le),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (I.lt c s).le)]
  a_mono c c' h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.a_mono c c' h s) (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (J.a_mono c c' h s) (Real.smoothTransition.nonneg _))
  b_mono c c' h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.b_mono c c' h s) (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (J.b_mono c c' h s) (Real.smoothTransition.nonneg _))

/-- The point that divides the interval `I_c` in the ratio `p : N - p`. -/
noncomputable def dividingPoint (I : IntSimplex k l) (p N : ℕ) (c : Fin (k + 1))
    (s : ExtSimplex l) : ℝ :=
  I.a c s + p / N * (I.b c s - I.a c s)

/-- The dividing points depend smoothly on the parameters. -/
theorem isSmooth_dividingPoint (I : IntSimplex k l) (p N : ℕ) (c : Fin (k + 1)) :
    ExtSimplex.IsSmooth (dividingPoint I p N c) :=
  (I.smooth_a c).add ((ExtSimplex.isSmooth_const _).mul ((I.smooth_b c).sub (I.smooth_a c)))

/-- Points further on in later intervals are larger. -/
theorem dividingPoint_lt (I : IntSimplex k l) {p q N : ℕ} (hpq : p < q) (hq : q ≤ N)
    {c c' : Fin (k + 1)} (h : c ≤ c') (s : ExtSimplex l) :
    dividingPoint I p N c s < dividingPoint I q N c' s := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le p).trans_lt (hpq.trans_le hq)
  have h0 : (0 : ℝ) ≤ p / N := by positivity
  have hμ : (p : ℝ) / N < q / N := div_lt_div_of_pos_right (by exact_mod_cast hpq) hN
  have h1 : (q : ℝ) / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hq)
  have ha := mul_le_mul_of_nonneg_left (I.a_mono c c' h s) (sub_nonneg.2 (hμ.le.trans h1))
  have hb := mul_le_mul_of_nonneg_left (I.b_mono c c' h s) h0
  have hc := mul_pos (sub_pos.2 hμ) (sub_pos.2 (I.lt c' s))
  unfold dividingPoint
  linarith

/-- The dividing points lie in the interior of the intervals. -/
theorem dividingPoint_mem (I : IntSimplex k l) {p N : ℕ} (hp : 0 < p) (hN : p < N) (c : Fin (k + 1))
    (s : ExtSimplex l) : dividingPoint I p N c s ∈ Ioo (I.a c s) (I.b c s) := by
  have h0 := dividingPoint_lt I hp hN.le (le_refl c) s
  have h1 := dividingPoint_lt I hN le_rfl (le_refl c) s
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (hp.trans hN).ne'
  exact ⟨by simpa [dividingPoint] using h0, by simpa [dividingPoint, hN'] using h1⟩

/-- Small intervals with gaps between them, within given ordered intervals. -/
noncomputable def shrink (I : IntSimplex k l) : IntSimplex k l where
  a c := dividingPoint I (3 * c + 1) (3 * k + 3) c
  b c := dividingPoint I (3 * c + 2) (3 * k + 3) c
  smooth_a c := isSmooth_dividingPoint I _ _ c
  smooth_b c := isSmooth_dividingPoint I _ _ c
  lt c s := dividingPoint_lt I (Nat.lt_succ_self _) (by omega) le_rfl s
  a_mono c c' h s := by
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (dividingPoint_lt I (by simpa using h') (by omega) h s).le
  b_mono c c' h s := by
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (dividingPoint_lt I (by simpa using h') (by omega) h s).le

/-- The small intervals are separated. -/
theorem isSeparated_shrink (I : IntSimplex k l) : IsSeparated (shrink I) := fun c c' h s =>
  dividingPoint_lt I (by have : (c : ℕ) < c' := h; omega) (by omega) h.le s

/-- Convex combinations of separated intervals are separated. -/
theorem IsSeparated.mix {I J : IntSimplex k l} (hI : IsSeparated I) (hJ : IsSeparated J)
    {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) : IsSeparated (mix τ hτ I J) :=
  fun c c' h s => by
    have h0 := Real.smoothTransition.nonneg (τ s)
    have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
    rcases h0.eq_or_lt with h2 | h2
    · simpa [PBordSegal.mix, ← h2] using hI c c' h s
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hI c c' h s).le h1)
        (mul_lt_mul_of_pos_left (hJ c c' h s) h2)

/-- The phases `3 τ - n` of the move are smooth. -/
theorem isSmooth_phase {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (n : ℝ) :
    ExtSimplex.IsSmooth fun s => 3 * τ s - n :=
  ((ExtSimplex.isSmooth_const 3).mul hτ).sub (ExtSimplex.isSmooth_const n)

section Straighten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (I J : IntSimplex k l)

/-- The steps of the stairs: the small intervals, which move to `J` in the last phase. -/
noncomputable def steps : IntSimplex k l :=
  mix _ (isSmooth_phase hτ 2) (shrink I) J

/-- The moving intervals: the intervals `I` shrink in the first phase and move to `J` in the last
one. -/
noncomputable def moving : IntSimplex k l :=
  mix _ (isSmooth_phase hτ 2) (mix _ (isSmooth_phase hτ 0) I (shrink I)) J

/-- The coordinate moves to the stairs in the second phase. -/
noncomputable def height (x : ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - Real.smoothTransition (3 * τ s - 1)) * x + Real.smoothTransition (3 * τ s - 1) *
    stairs ((steps hτ I J).a · s) ((steps hτ I J).b · s)
      (fun c => dividingPoint I (c + 1) (k + 2) c s) x

/-- **The move to fixed separated intervals.** -/
theorem isMove_height (hJ : IsSeparated J) : IsMove I (moving hτ I J) (height hτ I J) := by
  refine isMove_stairs ((isSmooth_phase hτ 1).comp_contDiff Real.smoothTransition.contDiff)
    (fun c => isSmooth_dividingPoint I _ _ c)
    (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    ((isSeparated_shrink I).mix hJ _) (fun c s => dividingPoint_mem I (by omega) (by omega) c s)
    (fun s c c' h => dividingPoint_lt I (Nat.succ_lt_succ h) (by omega) h.le s) ?_ ?_
  · intro s hs c
    have h2 : Real.smoothTransition (3 * τ s - 2) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h => hs ?_)
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have h0 := Real.smoothTransition.nonneg (3 * τ s)
    have ha : I.a c s ≤ (shrink I).a c s := (dividingPoint_mem I (by omega) (by omega) c s).1.le
    have hb : (shrink I).b c s ≤ I.b c s := (dividingPoint_mem I (by omega) (by omega) c s).2.le
    constructor
    · simp only [moving, mix, h2, sub_zero]
      linarith [mul_nonneg h0 (sub_nonneg.2 ha)]
    · simp only [moving, mix, h2, sub_zero]
      linarith [mul_nonneg h0 (sub_nonneg.2 hb)]
  · intro s hs c
    have h2 : Real.smoothTransition (3 * τ s) = 1 := by
      refine Real.smoothTransition.one_of_one_le (not_lt.1 fun h => hs ?_)
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [moving, steps, mix, h2]

end Straighten

/-- **The move of separated intervals to stairs with these steps.** -/
theorem isMove_flatten {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) {I : IntSimplex k l}
    (hI : IsSeparated I) : IsMove I I fun x s =>
      (1 - Real.smoothTransition (τ s)) * x + Real.smoothTransition (τ s) *
        stairs (I.a · s) (I.b · s) (fun c => dividingPoint I (c + 1) (k + 2) c s) x :=
  isMove_stairs (hτ.comp_contDiff Real.smoothTransition.contDiff)
    (fun c => isSmooth_dividingPoint I _ _ c)
    (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hI
    (fun c s => dividingPoint_mem I (by omega) (by omega) c s)
    (fun s c c' h => dividingPoint_lt I (Nat.succ_lt_succ h) (by omega) h.le s)
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩) fun _ _ _ => ⟨le_rfl, le_rfl⟩

end AdditionalLemmas.PBordSegal
