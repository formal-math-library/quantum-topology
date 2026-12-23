/-
Values of the coloured Jones polynomials of the figure-eight knot at roots of unity.
-/
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.VolumeConjecture.FigureEightSquaredSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConnectedSumColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FigureEightValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams

/-!
# The coloured Jones polynomials of the figure-eight knot at `A = exp (πi / r)`

Habiro's formula gives the values, and the sum of their squares over the colours up to `m` is, up
to a factor, the Turaev–Viro invariant of level `r = 2m + 1` of the exterior of the knot.

## Main results

* `Canon.FigureEight.bracketEval_reducedSum`: the value of Habiro's sum.
* `Knot.isFigureEight_toPeriodOne`: the standard curve has the standard diagram.
* `Knot.unknotColourValue_mul_coloredBracket_mirror_sum`: the brackets of the knot summed with its
  mirror image.
* `Knot.tendsto_log_figureEightTuraevViro`: the growth of the sum of squares.
-/

noncomputable section

open Filter LaurentPolynomial Finset
open scoped Real Topology

namespace Canon.FigureEight

open Trefoil (qSub)

variable {r : ℕ} {a : ℂˣ}

/-- At `A = exp (πi / r)` a power of `A` is an exponential. -/
theorem bracketEval_T_of_eq_exp (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (z : ℤ) :
    bracketEval a (T z) = Complex.exp ((z * (π / r) : ℝ) * Complex.I) := by
  rw [bracketEval_T, ha, ← Complex.exp_int_mul]
  push_cast
  ring_nf

/-- At `A = exp (πi / r)` the factor `A^(2k) - A^(-2k)` is `2i sin (2πk / r)`. -/
theorem bracketEval_qSub (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) (k : ℤ) :
    bracketEval a (qSub k) = 2 * (Real.sin (k * (2 * π / r)) : ℂ) * Complex.I := by
  rw [qSub, map_sub, bracketEval_T_of_eq_exp ha, bracketEval_T_of_eq_exp ha, Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin,
    show ((-2 * k : ℤ) : ℝ) * (π / r) = -((k : ℝ) * (2 * π / r)) by push_cast; ring,
    show ((2 * k : ℤ) : ℝ) * (π / r) = (k : ℝ) * (2 * π / r) by push_cast; ring,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- At `A = exp (πi / r)` Habiro's sum in colour `n` is its real form at `q = exp (4πi / r)`. -/
theorem bracketEval_reducedSum (ha : (a : ℂ) = Complex.exp (π * Complex.I / r)) {n : ℕ}
    (hn : n ≠ 0) : bracketEval a (reducedSum n) =
      (VolumeConjecture.figureEightSum (2 * n / r) n : ℂ) := by
  simp only [reducedSum, map_sum, map_prod, map_mul, bracketEval_qSub ha,
    VolumeConjecture.figureEightSum,
    VolumeConjecture.figureEightProd, VolumeConjecture.figureEightFactor]
  push_cast
  refine sum_congr rfl fun k _ => prod_congr rfl fun j _ => ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set x : ℝ := (n : ℝ) * (2 * π / r)
  set y : ℝ := ((j : ℝ) + 1) * (2 * π / r)
  have hx : 2 * π * (2 * n / r) = 2 * x := by ring
  have hy : 2 * π * (2 * n / r) * ((j + 1 : ℕ) : ℝ) / n = 2 * y := by
    simp only [y]; field_simp; push_cast; ring
  have key : 2 * Real.cos (2 * x) - 2 * Real.cos (2 * y) =
      -(4 * (Real.sin (x - y) * Real.sin (x + y))) := by
    have h := Real.cos_sub_cos (2 * x) (2 * y)
    rw [show (2 * x + 2 * y) / 2 = x + y by ring,
      show (2 * x - 2 * y) / 2 = x - y by ring] at h
    linear_combination (2 : ℝ) * h
  have h := congrArg (fun t : ℝ => (t : ℂ)) key
  rw [← hx, ← hy] at h
  push_cast at h ⊢
  rw [h, show ((n : ℂ) - ((j : ℂ) + 1)) * (2 * (π : ℂ) / r) = (x : ℂ) - (y : ℂ) by
      simp only [x, y]; push_cast; ring,
    show ((n : ℂ) + ((j : ℂ) + 1)) * (2 * (π : ℂ) / r) = (x : ℂ) + (y : ℂ) by
      simp only [x, y]; push_cast; ring]
  linear_combination
    4 * (Complex.sin ((x : ℂ) - (y : ℂ)) * Complex.sin ((x : ℂ) + (y : ℂ))) * Complex.I_sq

/-- At `A = exp (πi / r)` the quantum integer is a ratio of sines. -/
theorem bracketEval_bracketQInt_of_eq_exp (ha : (a : ℂ) = Complex.exp (π * Complex.I / r))
    (hr : 3 ≤ r) (n : ℕ) :
    bracketEval a (bracketQInt n) =
      ((Real.sin (n * (2 * π / r)) / Real.sin (2 * π / r) : ℝ) : ℂ) := by
  have hs : 0 < Real.sin (2 * π / r) := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have h := congrArg (bracketEval a) (bracketQInt_mul n)
  rw [map_mul, bracketEval_qSub ha, bracketEval_qSub ha, Int.cast_one, one_mul,
    Int.cast_natCast] at h
  have hne : (Real.sin (2 * π / r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [Complex.ofReal_div, eq_div_iff hne]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination h)

/-- Habiro's sum without the quantum integer is invariant under `A ↦ A⁻¹`. -/
theorem invert_reducedSum (n : ℕ) : invert (reducedSum n) = reducedSum n := by
  simp only [reducedSum, map_sum, map_prod, qSub, map_mul, map_sub, invert_T]
  exact sum_congr rfl fun k _ => prod_congr rfl fun j _ => by ring_nf

/-- The coloured Jones value of the figure eight that is not divided by that of the unknot is
symmetric under `n ↦ r - n`, up to sign. -/
theorem sq_colourValue_sub {n : ℕ} (hn : 0 < n) (hnr : n < r) :
    (Real.sin (((r - n : ℕ) : ℝ) * (2 * π / r)) / Real.sin (2 * π / r) *
      VolumeConjecture.figureEightSum (2 * ((r - n : ℕ) : ℝ) / r) (r - n)) ^ 2 =
    (Real.sin (n * (2 * π / r)) / Real.sin (2 * π / r) *
      VolumeConjecture.figureEightSum (2 * n / r) n) ^ 2 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub : ((r - n : ℕ) : ℝ) = r - n := Nat.cast_sub hnr.le
  have hsin : Real.sin (((r - n : ℕ) : ℝ) * (2 * π / r)) = -Real.sin (n * (2 * π / r)) := by
    rw [hsub, show ((r : ℝ) - n) * (2 * π / r) = 2 * π - n * (2 * π / r) by field_simp,
      Real.sin_two_pi_sub]
  have hprod : ∀ N k : ℕ, N ≠ 0 →
      VolumeConjecture.figureEightProd (2 * N / r) N k =
        ∏ i ∈ range k,
          (2 * Real.cos (4 * π * N / r) - 2 * Real.cos (4 * π * (i + 1) / r)) := by
    intro N k hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    refine prod_congr rfl fun i _ => ?_
    rw [VolumeConjecture.figureEightFactor, show 2 * π * (2 * N / r) = 4 * π * N / r by ring,
      show 4 * π * N / r * ((i + 1 : ℕ) : ℝ) / N = 4 * π * (i + 1) / r by
        field_simp; push_cast; ring]
  have hcos : Real.cos (4 * π * ((r - n : ℕ) : ℝ) / r) = Real.cos (4 * π * n / r) := by
    rw [hsub, show 4 * π * ((r : ℝ) - n) / r = (2 : ℕ) * (2 * π) - 4 * π * n / r by
      field_simp; push_cast; ring, Real.cos_nat_mul_two_pi_sub]
  set f : ℕ → ℝ :=
    fun i => 2 * Real.cos (4 * π * n / r) - 2 * Real.cos (4 * π * (i + 1) / r)
  have hS : ∀ N : ℕ, N ≠ 0 → Real.cos (4 * π * N / r) = Real.cos (4 * π * n / r) →
      (f (N - 1) = 0) ∧ VolumeConjecture.figureEightSum (2 * N / r) N =
        ∑ k ∈ range N, ∏ i ∈ range k, f i := by
    intro N hN hc
    refine ⟨?_, sum_congr rfl fun k _ => by rw [hprod N k hN, hc]⟩
    simp only [f]
    rw [← hc, show ((N - 1 : ℕ) : ℝ) + 1 = N by
      rw [Nat.cast_sub (by omega)]; simp]
    ring
  obtain ⟨h0, e⟩ := hS n hn.ne' rfl
  obtain ⟨h0', e'⟩ := hS (r - n) (by omega) hcos
  have key : ∀ M N : ℕ, 0 < M → M ≤ N → f (M - 1) = 0 →
      ∑ k ∈ range N, ∏ i ∈ range k, f i = ∑ k ∈ range M, ∏ i ∈ range k, f i := by
    intro M N hM hMN hf
    refine (Finset.sum_subset (range_mono hMN) fun k _ hk => ?_).symm
    exact prod_eq_zero (mem_range.2 (by simp at hk; omega)) hf
  rw [hsin, e, e']
  rcases le_total n (r - n) with h | h
  · rw [key n (r - n) hn h h0]; ring
  · rw [key (r - n) n (by omega) h h0']; ring

end Canon.FigureEight

namespace Knot

open Canon in
set_option maxRecDepth 10000 in
/-- The code of the 2-bridge diagram of the list `[2, 2]` is that of the figure eight. -/
theorem isIso_twoBridge_two_two_figureEight :
    (Diagram.twoBridge [2, 2]).toUnoriented.IsIso
      Canon.LinkDiagram.figureEight.toUnorientedDiagram :=
  ⟨rfl, (⟨![0, 2, 3, 1], ![0, 3, 1, 2], by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩ : Fin 4 ≃ Fin 4),
    ![false, true, true, false], by decide +kernel⟩

/-- The standard figure-eight knot is a figure eight in period one. -/
theorem isFigureEight_toPeriodOne : figureEight.toPeriodOneKnot.1.IsFigureEight :=
  (isDiagramOf_twoBridge_figureEightCurve figureEight fun _ => rfl).represents_toUnoriented
    isIso_twoBridge_two_two_figureEight

open Canon Canon.FigureEight in
/-- **The brackets of the figure-eight knot summed with its mirror image.**  In a diagram of writhe
zero the bracket in an even colour is the square of Habiro's sum. -/
theorem unknotColourValue_mul_coloredBracket_mirror_sum {K : Canon.Knot} {D : Canon.LinkDiagram}
    (hK : Canon.Knot.IsConnectedSum figureEight.toPeriodOneKnot
      ⟨figureEight.toPeriodOneKnot.1.mirror, figureEight.toPeriodOneKnot.2⟩ K)
    (hD : D.Represents K.1) (hw : D.writhe = 0) (c : ℕ) :
    unknotColourValue (2 * c) * D.coloredBracket (fun _ => 2 * (c : ℤ)) =
      (bracketQInt ((2 * c + 1 : ℕ) : ℤ) * reducedSum (2 * c + 1)) ^ 2 := by
  obtain ⟨E, E₁, E₂, hE₁, hE₂, hE, -⟩ := Canon.Knot.exists_diagrams_of_isConnectedSum hK
  set n := 2 * c + 1 with hn
  have hJ : D.coloredBracket (fun _ => 2 * (c : ℤ)) = D.coloredJones n := by
    rw [Canon.LinkDiagram.coloredJones, hw]
    simp [hn]
  have hmir : E₂.coloredJones n = invert (E₁.coloredJones n) := by
    rw [← LinkDiagram.coloredJones_mirror]
    exact LinkDiagram.coloredJones_eq_of_isIsotopic hE₂ hE₁.mirror (Link.isIsotopic_refl _)
      (hE₂.isKnotDiagram_iff.2 figureEight.toPeriodOneKnot.2) _
  have hmul := hK.coloredJones_mul hE₁ hE₂ hD (n := n) (by omega)
  rw [hmir, coloredJones_eq_of_represents isFigureEight_toPeriodOne hE₁, coloredJones_eq, map_mul,
    Canon.invert_bracketQInt, invert_reducedSum] at hmul
  rw [unknotColourValue_eq, hJ, show ((-1 : ℤ[T;T⁻¹]) ^ (2 * c)) = 1 by simp, one_mul,
    show ((2 * c : ℕ) : ℤ) + 1 = (n : ℤ) by push_cast [hn]; ring, mul_comm, hmul]
  ring

/-- The Turaev–Viro invariant of level `r = 2m + 1` at `exp (πi/r)` of the exterior of the
figure-eight knot: `(4 sin² (2π/r) / r) ∑_{i=1}^m ((sin (2πi/r) / sin (2π/r)) J_i)²`, where `J_i`
is the coloured Jones value at `exp (4πi/r)`. -/
def figureEightTuraevViro (m : ℕ) : ℝ :=
  4 * Real.sin (2 * π / (2 * m + 1 : ℕ)) ^ 2 / (2 * m + 1 : ℕ) *
    ∑ i ∈ Finset.Icc 1 m,
      (Real.sin (i * (2 * π / (2 * m + 1 : ℕ))) / Real.sin (2 * π / (2 * m + 1 : ℕ)) *
        VolumeConjecture.figureEightSum (2 * i / (2 * m + 1 : ℕ)) i) ^ 2

/-- The values are positive. -/
theorem figureEightTuraevViro_pos {m : ℕ} (hm : 1 ≤ m) : 0 < figureEightTuraevViro m := by
  have hs : 0 < Real.sin (2 * π / (2 * m + 1 : ℕ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast show 3 ≤ 2 * m + 1 by omega
    nlinarith [Real.pi_pos]
  refine mul_pos (by positivity) (lt_of_lt_of_le one_pos (le_of_eq_of_le ?_
    (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_Icc.2 ⟨le_refl 1, hm⟩))))
  simp only [VolumeConjecture.figureEightSum, VolumeConjecture.figureEightProd,
    Finset.sum_range_one, Finset.range_zero, Finset.prod_empty, Nat.cast_one, one_mul, mul_one,
    div_self hs.ne', one_pow]

/-- `(2π/r) log` of the values tends to `6 Λ(π/3)`. -/
theorem tendsto_log_figureEightTuraevViro :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * Real.log (figureEightTuraevViro m)) atTop
      (𝓝 (6 * Hyperbolic.lobachevsky (π / 3))) := by
  set R : ℕ → ℝ := fun m => ((2 * m + 1 : ℕ) : ℝ) with hR
  have hR' : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)
  -- the factor `4 sin² (2π/r) / r` lies between `64 / r³` and `4`
  have hc : Tendsto (fun m => 2 * π / R m * Real.log (4 * Real.sin (2 * π / R m) ^ 2 / R m))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun m => Real.log (R m) / R m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hR'
    have hbound : Tendsto (fun m => 2 * π * (Real.log 4 / R m + 3 * (Real.log (R m) / R m)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.div_atTop hR').add (hlog.const_mul 3)).const_mul (2 * π)
    refine squeeze_zero_norm' ((hR'.eventually_ge_atTop 4).mono fun m hm => ?_) hbound
    have h0 : 0 < R m := by linarith
    have hx : 0 < 2 * π / R m := by positivity
    have hx' : 2 * π / R m ≤ π / 2 := by
      rw [div_le_div_iff₀ h0 two_pos]; nlinarith [Real.pi_pos]
    have hlow : 4 / R m ≤ Real.sin (2 * π / R m) := by
      refine le_trans (le_of_eq ?_) (Real.mul_le_sin hx.le hx')
      field_simp
      ring
    set c := 4 * Real.sin (2 * π / R m) ^ 2 / R m
    have hc0 : 64 / R m ^ 3 ≤ c := by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      calc 64 / R m ^ 3 = 4 * (4 / R m) ^ 2 / R m := by field_simp; norm_num
        _ ≤ c := by simp only [c]; gcongr
    have hc4 : c ≤ 4 := by
      rw [div_le_iff₀ h0]
      nlinarith [Real.sin_sq_le_one (2 * π / R m)]
    have h1 : Real.log c ≤ Real.log 4 :=
      Real.log_le_log (lt_of_lt_of_le (by positivity) hc0) hc4
    have h2 : Real.log (64 / R m ^ 3) ≤ Real.log c := Real.log_le_log (by positivity) hc0
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h2
    have h3 : 0 ≤ Real.log (R m) := Real.log_nonneg (by linarith)
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 64 := Real.log_pos (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx, div_mul_eq_mul_div, mul_div_assoc,
      ← mul_div_assoc 3, ← add_div]
    gcongr
    push_cast at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h := hc.add VolumeConjecture.tendsto_log_sum_sq_figureEightSum
  rw [zero_add] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
  have hpos := figureEightTuraevViro_pos hm
  unfold figureEightTuraevViro at hpos ⊢
  obtain ⟨hc0, hs0⟩ := mul_ne_zero_iff.1 hpos.ne'
  simp only [hR, Real.log_mul hc0 hs0, mul_add]

end Knot

end
