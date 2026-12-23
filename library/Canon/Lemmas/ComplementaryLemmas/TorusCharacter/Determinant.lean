/-
A homeomorphism of the torus that keeps the orientation has determinant one.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusCharacter.Slopes

/-!
# The determinant of a homeomorphism of the torus

The matrix of a homeomorphism of the torus has determinant `1` or `-1`. It is `1` if the
homeomorphism sends the standard square to a square that winds once counterclockwise: the
displacements `F (c + v) - F c` of a lift `F` to the plane and the displacements `A v` of its linear
part are joined by the fields `t (F (c + v / t) - F c)`, which have no zeros.

## Main results

* `ComplementaryLemmas.TorusMap.W_linear_of_neg`: a linear map of negative determinant changes the sign of
  the winding number of a field.
* `ComplementaryLemmas.TorusMap.det_eq_one`: the determinant of a homeomorphism that keeps the orientation.
-/

open TorusWinding unitInterval Filter Topology

noncomputable section

namespace ComplementaryLemmas.TorusMap

/-- A linear map of negative determinant changes the sign of the winding number of a field. -/
theorem W_linear_of_neg {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0)
    {a b c d : ℝ} (h : a * d - b * c < 0) :
    W (fun x => (⟨a * (V x).re + b * (V x).im, c * (V x).re + d * (V x).im⟩ : ℂ)) = -W V := by
  let α : ℂ := ⟨(a + d) / 2, (c - b) / 2⟩
  let β : ℂ := ⟨(a - d) / 2, (c + b) / 2⟩
  have hαβ : ‖α‖ < ‖β‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [α, β]
    nlinarith
  have hβ : β ≠ 0 := norm_pos_iff.1 ((norm_nonneg α).trans_lt hαβ)
  have hc : Continuous fun x => (starRingEnd ℂ) (V x) := Complex.continuous_conj.comp hV
  rw [← W_conj hV h0, ← W_const_mul hc (fun x hx => (map_ne_zero _).2 (h0 x hx)) hβ]
  refine (W_eq_of_homotopy ⟨fun p => ((p.1 : ℝ) : ℂ) * (α * V p.2) + β * (starRingEnd ℂ) (V p.2),
    by fun_prop⟩ (fun t x hx h => ?_) (fun x => ?_) fun x => ?_).symm
  · have h1 : ‖β * (starRingEnd ℂ) (V x)‖ = ‖((t : ℝ) : ℂ) * (α * V x)‖ := by
      rw [← norm_neg, neg_eq_of_add_eq_zero_left h]
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg t.2.1, ← mul_assoc] at h1
    have h2 := mul_right_cancel₀ (norm_ne_zero_iff.2 (h0 x hx)) h1
    nlinarith [t.2.2, norm_nonneg α]
  · simp
  · apply Complex.ext <;> simp [α, β] <;> ring

/-- A continuous function on the plane that is periodic in both coordinates is bounded. -/
theorem exists_abs_le_of_periodic {R : ℝ × ℝ → ℝ} (hR : Continuous R)
    (h : ∀ (x : ℝ × ℝ) (m n : ℤ), R (x.1 + m, x.2 + n) = R x) : ∃ B, ∀ x, |R x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).exists_bound_of_continuousOn
    hR.continuousOn
  refine ⟨B, fun x => ?_⟩
  rw [← Real.norm_eq_abs, show R x = R (Int.fract x.1, Int.fract x.2) by
    rw [← h (Int.fract x.1, Int.fract x.2) ⌊x.1⌋ ⌊x.2⌋, Int.fract_add_floor, Int.fract_add_floor]]
  exact hB _ ⟨⟨Int.fract_nonneg _, Int.fract_nonneg _⟩, (Int.fract_lt_one _).le,
    (Int.fract_lt_one _).le⟩

/-- A bounded function that is continuous where `t` does not vanish becomes continuous when it is
multiplied by `t`. -/
theorem continuous_mul_of_abs_le {X : Type*} [TopologicalSpace X] {t b : X → ℝ} (ht : Continuous t)
    (hb : ∀ x, t x ≠ 0 → ContinuousAt b x) {B : ℝ} (hB : ∀ x, |b x| ≤ B) :
    Continuous fun x => t x * b x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : t x = 0
  · have h : Tendsto (fun y => |t y| * B) (𝓝 x) (𝓝 0) := by
      simpa [hx] using (ht.abs.tendsto x).mul_const B
    rw [ContinuousAt, hx, zero_mul]
    refine squeeze_zero_norm (fun y => ?_) h
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
  · exact ht.continuousAt.mul (hb x hx)

/-- A lift of an injective map of the torus with an invertible matrix is injective. -/
theorem injective_lift {h : T2 → T2} (hh : Function.Injective h) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det ≠ 0) {P Q : ℝ × ℝ → ℝ}
    (hP : ∀ x : ℝ × ℝ, (P x : UnitAddCircle) = (h (x.1, x.2)).1)
    (hQ : ∀ x : ℝ × ℝ, (Q x : UnitAddCircle) = (h (x.1, x.2)).2)
    (hPs : ∀ (x : ℝ × ℝ) (m n : ℤ), P (x.1 + m, x.2 + n) = P x + (A 0 0 * m + A 0 1 * n))
    (hQs : ∀ (x : ℝ × ℝ) (m n : ℤ), Q (x.1 + m, x.2 + n) = Q x + (A 1 0 * m + A 1 1 * n))
    {x y : ℝ × ℝ} (h1 : P x = P y) (h2 : Q x = Q y) : x = y := by
  have h3 := hh (Prod.ext ((hP x).symm.trans ((congrArg _ h1).trans (hP y)))
    ((hQ x).symm.trans ((congrArg _ h2).trans (hQ y))))
  have hint : ∀ r s : ℝ, (r : UnitAddCircle) = s → ∃ m : ℤ, r = s + m := fun r s hrs => by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((AddCircle.coe_sub _ r s).trans (sub_eq_zero.2 hrs))
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩
  obtain ⟨m, hm⟩ := hint x.1 y.1 (congrArg Prod.fst h3)
  obtain ⟨n, hn⟩ := hint x.2 y.2 (congrArg Prod.snd h3)
  have hx : x = (y.1 + m, y.2 + n) := Prod.ext hm hn
  rw [hx, hPs] at h1
  rw [hx, hQs] at h2
  have e1 : A 0 0 * m + A 0 1 * n = 0 := by
    have : (A 0 0 * m + A 0 1 * n : ℝ) = 0 := by linarith
    exact_mod_cast this
  have e2 : A 1 0 * m + A 1 1 * n = 0 := by
    have : (A 1 0 * m + A 1 1 * n : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [Matrix.det_fin_two] at hA
  have hm0 : m = 0 := (mul_eq_zero.1 (show (A 0 0 * A 1 1 - A 0 1 * A 1 0) * m = 0 by
    linear_combination A 1 1 * e1 - A 0 1 * e2)).resolve_left hA
  have hn0 : n = 0 := (mul_eq_zero.1 (show (A 0 0 * A 1 1 - A 0 1 * A 1 0) * n = 0 by
    linear_combination A 0 0 * e2 - A 1 0 * e1)).resolve_left hA
  rw [hx, hm0, hn0, Int.cast_zero, add_zero, add_zero]

/-- The field `x ↦ (x - (1/2, 1/2)) / 2` of the square is continuous. -/
theorem continuous_stdVec : Continuous stdVec :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun x : I × I => ((x.1 : ℝ) / 2 - 1 / 4, (x.2 : ℝ) / 2 - 1 / 4))

/-- The field `x ↦ (x - (1/2, 1/2)) / 2` of the square vanishes only at the centre. -/
theorem stdVec_ne {x : I × I} (hx : x ≠ ctr) : stdVec x ≠ 0 := fun h => hx <| by
  have h1 : (x.1 : ℝ) / 2 - 1 / 4 = 0 := congrArg Complex.re h
  have h2 : (x.2 : ℝ) / 2 - 1 / 4 = 0 := congrArg Complex.im h
  exact Prod.ext (Subtype.ext (by simp only [ctr, half]; linarith))
    (Subtype.ext (by simp only [ctr, half]; linarith))

/-- The displacements of a coordinate `R` of a lift, seen at the scale `1 / t`, tend to those of its
linear part as `t` tends to `0`. -/
theorem exists_scaling (R : C(ℝ × ℝ, ℝ)) (a b : ℤ)
    (hR : ∀ (x : ℝ × ℝ) (m n : ℤ), R (x.1 + m, x.2 + n) = R x + (a * m + b * n)) :
    ∃ k : C(I × (I × I), ℝ), (∀ x, k (0, x) = a * (stdVec x).re + b * (stdVec x).im) ∧
      ∀ (t : I) x, (t : ℝ) ≠ 0 → k (t, x) =
        t * (R (1 / 4 + (stdVec x).re / t, 1 / 4 + (stdVec x).im / t) - R (1 / 4, 1 / 4)) := by
  let r : I × (I × I) → ℝ × ℝ := fun p =>
    (1 / 4 + (stdVec p.2).re / p.1, 1 / 4 + (stdVec p.2).im / p.1)
  let β : ℝ × ℝ → ℝ := fun x => R x - (a * x.1 + b * x.2)
  have hβ : Continuous β := by fun_prop
  have hv : Continuous fun p : I × (I × I) => stdVec p.2 := continuous_stdVec.comp continuous_snd
  have hre := Complex.continuous_re.comp hv
  have him := Complex.continuous_im.comp hv
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic hβ fun x m n => by simp only [β, hR]; ring
  have hc : Continuous fun p : I × (I × I) => (p.1 : ℝ) * (β (r p) - β (1 / 4, 1 / 4)) := by
    refine continuous_mul_of_abs_le (by fun_prop) (fun p hp => ?_) (B := B + B) fun p =>
      (abs_sub _ _).trans (add_le_add (hB _) (hB _))
    exact (hβ.continuousAt.comp ((continuousAt_const.add (hre.continuousAt.div (by fun_prop)
      hp)).prodMk (continuousAt_const.add (him.continuousAt.div (by fun_prop) hp)))).sub
        continuousAt_const
  refine ⟨⟨fun p => a * (stdVec p.2).re + b * (stdVec p.2).im + p.1 * (β (r p) - β (1 / 4, 1 / 4)),
    ((hre.const_mul _).add (him.const_mul _)).add hc⟩, fun x => ?_, fun t x ht => ?_⟩
  · simp
  · simp only [ContinuousMap.coe_mk, β, r]
    field_simp
    ring

/-- An injective map of the torus whose matrix has negative determinant sends the standard square to
a square that winds once clockwise. -/
theorem wind_comp_halfSquare {h : C(T2, T2)} (hh : Function.Injective h)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : HasMatrix h A) (hdet : A.det < 0) :
    wind (h.comp halfSquare) = -(2 * Real.pi) := by
  obtain ⟨⟨P, hP, hPs⟩, Q, hQ, hQs⟩ := hA
  obtain ⟨k, hk0, hk⟩ := exists_scaling P _ _ hPs
  obtain ⟨l, hl0, hl⟩ := exists_scaling Q _ _ hQs
  have hdet' : (A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) < 0 := by
    rw [Matrix.det_fin_two] at hdet
    exact_mod_cast hdet
  rw [← W_stdVec, ← W_linear_of_neg continuous_stdVec (fun x hx => stdVec_ne hx) hdet', wind]
  refine (W_eq_of_homotopy ⟨fun p => (⟨k p, l p⟩ : ℂ), Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p => (k p, l p))⟩ (fun t x hx h0 => stdVec_ne hx ?_)
    (fun x => Complex.ext (hk0 x) (hl0 x)) fun x => ?_).symm
  · have h1 : k (t, x) = 0 := congrArg Complex.re h0
    have h2 : l (t, x) = 0 := congrArg Complex.im h0
    by_cases ht : (t : ℝ) = 0
    · rw [show t = 0 from Subtype.ext ht, hk0] at h1
      rw [show t = 0 from Subtype.ext ht, hl0] at h2
      refine Complex.ext ((mul_eq_zero.1 (?_ : (A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) * _ =
        0)).resolve_left hdet'.ne) ((mul_eq_zero.1 (?_ : (A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) * _ =
          0)).resolve_left hdet'.ne)
      · linear_combination A 1 1 * h1 - A 0 1 * h2
      · linear_combination A 0 0 * h2 - A 1 0 * h1
    · rw [hk t x ht, mul_eq_zero_iff_left ht, sub_eq_zero] at h1
      rw [hl t x ht, mul_eq_zero_iff_left ht, sub_eq_zero] at h2
      have h3 := injective_lift hh hdet.ne hP hQ hPs hQs h1 h2
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      simp only [add_eq_left, div_eq_zero_iff, ht, or_false] at h4 h5
      exact Complex.ext h4 h5
  · rw [vec_eq (h.comp halfSquare) ⟨fun x => P (x.1 / 2, x.2 / 2), by fun_prop⟩
      ⟨fun x => Q (x.1 / 2, x.2 / 2), by fun_prop⟩ (fun x => hP _) fun x => hQ _]
    have h1 : ((1 : I) : ℝ) ≠ 0 := by simp
    apply Complex.ext
    · refine (hk 1 x h1).trans ?_
      norm_num [vecOf, ctr, half, stdVec]
    · refine (hl 1 x h1).trans ?_
      norm_num [vecOf, ctr, half, stdVec]

/-- **The matrix of a homeomorphism of the torus that keeps the orientation has determinant `1`.**
It is enough that the image of the standard square winds once counterclockwise. -/
theorem det_eq_one {h : T2 ≃ₜ T2} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : HasMatrix h A)
    (hpos : (h : C(T2, T2)).comp halfSquare ∈ posSquares) : A.det = 1 := by
  obtain ⟨B, hB⟩ := exists_hasMatrix h.symm.continuous
  have hid : HasMatrix (fun x => h (h.symm x)) 1 := by
    have e : (fun x => h (h.symm x)) = id := funext h.apply_symm_apply
    rw [e]
    have h1 := hasSlopes_linear 1 0
    have h2 := hasSlopes_linear 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have h1 := congrArg Matrix.det ((hA.comp hB).unique (by fun_prop) hid)
  rw [Matrix.det_mul, Matrix.det_one] at h1
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1) with h2 | h2
  · exact h2
  · have h3 := wind_comp_halfSquare (h := h) h.injective hA (by rw [h2]; decide)
    have h4 : wind ((h : C(T2, T2)).comp halfSquare) = 2 * Real.pi := hpos.2
    linarith [Real.pi_pos]

end ComplementaryLemmas.TorusMap

end
