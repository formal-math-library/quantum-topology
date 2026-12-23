/-
The winding of a diagonal along an inner circle from the cells of the outer circle.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Staircase

/-!
# The inner circle and the cells of the outer one

Let a function of two points of the closed disc have no zeros at the pairs of the left half circle
and let the right half circle be subdivided.  If on each sector the diagonal has a logarithm whose
change between the outer ends is that along two sides of the cell plus a defect, the winding of
the diagonal along an inner circle is that of the two partial functions at `∓i`, corrected by
the defects and the loops round the cells below the diagonal.

## Main results

* `BorderedFloer.Strips.Adjunction.circle_winding`.
-/

open Set Complex ContinuousLog Metric HeegaardFloer.ModelDisk
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The point of the circle at an angle. -/
def circlePoint (t : ℝ) : ℂ :=
  exp (t * I)

/-- The point at an angle is on the circle. -/
theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 :=
  norm_exp_ofReal_mul_I t

/-- The real part of the point at an angle is its cosine. -/
theorem re_circlePoint (t : ℝ) : (circlePoint t).re = Real.cos t :=
  exp_ofReal_mul_I_re t

/-- The point at an angle depends continuously on it. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

/-- The point at the angle `-π/2` is `-i`. -/
theorem circlePoint_neg_pi_div_two : circlePoint (-(π / 2)) = -I := by
  rw [circlePoint, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp

/-- The point at the angle `π/2` is `i`. -/
theorem circlePoint_pi_div_two : circlePoint (π / 2) = I := by
  rw [circlePoint, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp

/-- The point at the angle `3π/2` is `-i`. -/
theorem circlePoint_three_pi_div_two : circlePoint (3 * π / 2) = -I := by
  rw [circlePoint, show (((3 * π / 2 : ℝ)) : ℂ) * I = π / 2 * I + π * I by push_cast; ring,
    exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]
  ring

variable {G : ℂ × ℂ → ℂ} {τ : ℕ → ℝ} {m : ℕ} {n₁ n₂ W : ℤ} {ρ : ℝ} {D : ℕ → ℝ} {c : ℕ → ℕ → ℝ}

/-- **The winding along an inner circle.** -/
theorem circle_winding (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hτ0 : τ 0 = -(π / 2)) (hτm : τ m = π / 2)
    (hτ : ∀ i < m, τ i ≤ τ (i + 1))
    (hG : ContinuousOn G (closedBall 0 1 ×ˢ closedBall 0 1))
    (hβ : ∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → z.re ≤ 0 → z'.re ≤ 0 → G (z, z') ≠ 0)
    (hleft : ∀ t ∈ Icc ρ 1, ∀ θ ∈ Icc (π / 2) (3 * π / 2),
      G (t * circlePoint θ, t * circlePoint θ) ≠ 0)
    (hn₁ : HasWinding (fun z => G (z, -I)) n₁) (hn₂ : HasWinding (fun z => G (I, z)) n₂)
    (hW : HasWinding (fun z => G (ρ * z, ρ * z)) W)
    (hD : ∀ i < m, ∃ (S : Set ℂ) (L : ℂ → ℂ) (h v : ℝ), ContinuousOn L S ∧
      (∀ z ∈ S, G (z, z) = exp (L z)) ∧
      (∀ t ∈ Icc ρ 1, (t : ℂ) * circlePoint (τ i) ∈ S ∧ (t : ℂ) * circlePoint (τ (i + 1)) ∈ S) ∧
      (∀ θ ∈ Icc (τ i) (τ (i + 1)), (ρ : ℂ) * circlePoint θ ∈ S) ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint (τ i))) (τ i) (τ (i + 1)) h ∧
      HasArgChange (fun t => G (circlePoint (τ (i + 1)), circlePoint t)) (τ i) (τ (i + 1)) v ∧
      (L (circlePoint (τ (i + 1)))).im - (L (circlePoint (τ i))).im = h + v + D i)
    (hc : ∀ i < m, ∀ j < i, ∃ h₀ h₁ v₀ v₁,
      HasArgChange (fun t => G (circlePoint t, circlePoint (τ j))) (τ i) (τ (i + 1)) h₀ ∧
      HasArgChange (fun t => G (circlePoint t, circlePoint (τ (j + 1)))) (τ i) (τ (i + 1)) h₁ ∧
      HasArgChange (fun t => G (circlePoint (τ i), circlePoint t)) (τ j) (τ (j + 1)) v₀ ∧
      HasArgChange (fun t => G (circlePoint (τ (i + 1)), circlePoint t)) (τ j) (τ (j + 1)) v₁ ∧
      c i j = h₀ + v₁ - v₀ - h₁) :
    2 * π * (W - n₁ - n₂) =
      (∑ i ∈ Finset.range m, D i) - ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, c i j := by
  classical
  have hπ := Real.pi_pos
  have hball : ∀ {t : ℝ} (θ : ℝ), t ∈ Icc 0 1 → (t : ℂ) * circlePoint θ ∈ closedBall (0 : ℂ) 1 :=
    fun {t} θ ht => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_circlePoint, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
  have hcb : ∀ θ, circlePoint θ ∈ closedBall (0 : ℂ) 1 := fun θ => by
    simp [norm_circlePoint]
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcI : -I ∈ closedBall (0 : ℂ) 1 ∧ I ∈ closedBall (0 : ℂ) 1 := by simp
  -- the two partial functions
  obtain ⟨H, H', hH, hH', eH⟩ := exists_argChange_of_hasWinding
    (hG.comp (f := fun z => (z, -I)) (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => ⟨hsph hz, hcI.1⟩) hn₁
  obtain ⟨V, V', hV, hV', eV⟩ := exists_argChange_of_hasWinding
    (hG.comp (f := fun z => (I, z)) (continuous_const.prodMk continuous_id).continuousOn
      fun z hz => ⟨hcI.2, hsph hz⟩) hn₂
  obtain ⟨Wa, Wb, hWa, hWb, eW⟩ := exists_argChange_of_hasWinding
    (hG.comp (f := fun z : ℂ => ((ρ : ℂ) * z, (ρ : ℂ) * z))
      ((by fun_prop : Continuous fun z : ℂ => ((ρ : ℂ) * z, (ρ : ℂ) * z))).continuousOn
      fun z hz => by
        have : (ρ : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one,
            norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
          exact hρ.2
        exact ⟨this, this⟩) hW
  -- the left half
  have h32 : π / 2 ≤ 3 * π / 2 := by linarith
  obtain ⟨M, hM, heM⟩ := hasLogOn_of_isCompact_convex
    (f := fun p : ℝ × ℝ => G (circlePoint p.1, circlePoint p.2))
    (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (π / 2) (3 * π / 2)).prod (convex_Icc (π / 2) (3 * π / 2)))
    (hG.comp ((continuous_circlePoint.comp continuous_fst).prodMk
      (continuous_circlePoint.comp continuous_snd)).continuousOn fun p _ => ⟨hcb _, hcb _⟩)
    fun p hp => hβ _ _ (norm_circlePoint _) (norm_circlePoint _)
      (re_circlePoint _ ▸ Real.cos_nonpos_of_pi_div_two_le_of_le hp.1.1 (by linarith [hp.1.2]))
      (re_circlePoint _ ▸ Real.cos_nonpos_of_pi_div_two_le_of_le hp.2.1 (by linarith [hp.2.2]))
  have hdiag := argChange_of_log hM heM (γ := fun t : ℝ => (t, t))
    (a := π / 2) (b := 3 * π / 2) (by fun_prop) fun t ht => ⟨ht, ht⟩
  have hfst := argChange_of_log hM heM (γ := fun t : ℝ => (π / 2, t))
    (a := π / 2) (b := 3 * π / 2) (by fun_prop) fun t ht => ⟨left_mem_Icc.2 h32, ht⟩
  have hsnd := argChange_of_log hM heM (γ := fun t : ℝ => (t, 3 * π / 2))
    (a := π / 2) (b := 3 * π / 2) (by fun_prop) fun t ht => ⟨ht, right_mem_Icc.2 h32⟩
  simp only [circlePoint_pi_div_two, circlePoint_three_pi_div_two] at hfst hsnd
  have eH' := hH'.unique h32 hsnd
  have eV' := hV'.unique h32 hfst
  obtain ⟨N, hN, heN⟩ := hasLogOn_of_isCompact_convex
    (f := fun p : ℝ × ℝ => G (p.2 * circlePoint p.1, p.2 * circlePoint p.1))
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (π / 2) (3 * π / 2)).prod (convex_Icc ρ 1))
    (hG.comp (((continuous_ofReal.comp continuous_snd).mul (continuous_circlePoint.comp
      continuous_fst)).prodMk ((continuous_ofReal.comp continuous_snd).mul
        (continuous_circlePoint.comp continuous_fst))).continuousOn
      fun p hp => ⟨hball _ ⟨hρ.1.trans hp.2.1, hp.2.2⟩, hball _ ⟨hρ.1.trans hp.2.1, hp.2.2⟩⟩)
    fun p hp => hleft p.2 hp.2 p.1 hp.1
  have side : ∀ θ ∈ Icc (π / 2) (3 * π / 2), HasArgChange
      (fun t => G (t * circlePoint θ, t * circlePoint θ)) ρ 1
      ((N (θ, 1)).im - (N (θ, ρ)).im) := fun θ hθ =>
    argChange_of_log hN heN (γ := fun t => (θ, t)) (by fun_prop) fun t ht => ⟨hθ, ht⟩
  have across : ∀ t ∈ Icc ρ 1, HasArgChange
      (fun θ => G (t * circlePoint θ, t * circlePoint θ)) (π / 2) (3 * π / 2)
      ((N (3 * π / 2, t)).im - (N (π / 2, t)).im) := fun t ht =>
    argChange_of_log hN heN (γ := fun θ => (θ, t)) (by fun_prop) fun θ hθ => ⟨hθ, ht⟩
  have eWb := hWb.unique h32 (across ρ (left_mem_Icc.2 hρ.2))
  have eOut := hdiag.unique h32 ((across 1 (right_mem_Icc.2 hρ.2)).congr fun t _ => by simp)
  -- the radial sides
  have hex : ∀ i ≤ m, ∃ r, HasArgChange
      (fun t => G (t * circlePoint (τ i), t * circlePoint (τ i))) ρ 1 r := fun i hi => by
    rcases hi.lt_or_eq with h | rfl
    · obtain ⟨S, L, -, -, hL, he, hrad, -⟩ := hD i h
      exact ⟨_, argChange_of_log (F := fun z => G (z, z)) hL he
        (γ := fun t : ℝ => (t : ℂ) * circlePoint (τ i)) (by fun_prop) fun t ht => (hrad t ht).1⟩
    · exact ⟨_, hτm ▸ side _ (left_mem_Icc.2 h32)⟩
  choose! r hr using hex
  have hr0 : r 0 = (N (3 * π / 2, 1)).im - (N (3 * π / 2, ρ)).im := by
    have h := side _ (right_mem_Icc.2 h32)
    rw [circlePoint_three_pi_div_two] at h
    have h' := hr 0 (Nat.zero_le m)
    rw [hτ0, circlePoint_neg_pi_div_two] at h'
    exact h'.unique hρ.2 h
  have hrm : r m = (N (π / 2, 1)).im - (N (π / 2, ρ)).im := by
    have h' := hr m le_rfl
    rw [hτm] at h'
    exact h'.unique hρ.2 (side _ (left_mem_Icc.2 h32))
  -- the sectors
  have hsec : ∀ i < m, ∃ d, HasArgChange (fun t => G (ρ * circlePoint t, ρ * circlePoint t))
        (τ i) (τ (i + 1)) (r i - r (i + 1) + d) ∧
      ∃ h v, HasArgChange (fun t => G (circlePoint t, circlePoint (τ i))) (τ i) (τ (i + 1)) h ∧
        HasArgChange (fun t => G (circlePoint (τ (i + 1)), circlePoint t)) (τ i) (τ (i + 1)) v ∧
        d = h + v + D i := fun i hi => by
    obtain ⟨S, L, h, v, hL, he, hrad, harc, hh, hv, hd⟩ := hD i hi
    have hx := argChange_of_log (F := fun z => G (z, z)) hL he
      (γ := fun t : ℝ => (ρ : ℂ) * circlePoint t) (a := τ i) (b := τ (i + 1))
      ((continuous_const.mul continuous_circlePoint).continuousOn) harc
    refine ⟨_, ?_, h, v, hh, hv, hd⟩
    have := inner_change (F := fun z => G (z, z)) hρ.2 (hτ i hi) hL he
      (r₀ := r i) (r₁ := r (i + 1)) hrad harc (hr i hi.le) (hr (i + 1) hi) hx
    simp only [circlePoint] at this ⊢
    rw [← this]
    exact hx
  choose! d hd using hsec
  choose! h v hh hv hdd using fun i hi => (hd i hi).2
  have hWsum : Wa = ∑ i ∈ Finset.range m, (r i - r (i + 1) + d i) := by
    refine (hτ0 ▸ hτm ▸ hWa :
      HasArgChange (fun t => G (ρ * circlePoint t, ρ * circlePoint t)) (τ 0) (τ m) Wa).unique
        (tau_le hτ (Nat.zero_le m) le_rfl) (argChange_sum hτ ?_ fun i hi => (hd i hi).1)
    exact (hτ0 ▸ hWa).ne_zero (left_mem_Icc.2 (by linarith))
  have hdiagonal := diagonal_change (G := fun t t' => G (circlePoint t, circlePoint t'))
    (D := D) (c := c) (H := H) (V := V) (d := d) hτ
    (fun i hi => ⟨h i, v i, hh i hi, hv i hi, hdd i hi⟩) hc
    (by rw [hτ0, hτm, circlePoint_neg_pi_div_two]; exact hH)
    (by rw [hτ0, hτm, circlePoint_pi_div_two]; exact hV)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub'] at hWsum
  linarith

end BorderedFloer.Strips.Adjunction
