/-
One coordinate of the Gaussian splitting: a line integral as a sum of residues.
-/
import Canon.Lemmas.Analysis.SlantedStripResidue
import Canon.Lemmas.ChernSimons.SurgerySplitting.Integrand
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One step of the splitting

With the other coordinates fixed, the summand over `1 - exp (-2πi (z - d / 2))` differs between
the two edges of a strip of width `L = l P` by the summand on one of them.  So the integral of the
summand over that line is `2πi` times the residues in the strip: at a lattice point off the walls
the summand itself, and residue terms on the walls.

## Main results

* `ChernSimons.SurgerySplitting.integral_summand_line_eq_sum_residues`
* `ChernSimons.SurgerySplitting.residue_stepKernel_lattice`
* `ChernSimons.SurgerySplitting.integral_summand_line_eq_lattice_add_wall`
-/

noncomputable section

open Complex Filter Finset MeasureTheory TopologicalRecursion
open scoped Real Topology

namespace ChernSimons.SurgerySplitting

variable {n N K : ℕ}

/-- The summand in the coordinate `j` over the function that vanishes on the lattice. -/
def stepKernel (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (d : ℤ) (x : Fin N → ℂ) (j : Fin N)
    (z : ℂ) : ℂ :=
  seifertSurgerySummand k p q (Function.update x j z) /
    (1 - exp (-(2 * π * I * (z - (d : ℂ) / 2))))

/-- The denominator vanishes on the lattice only. -/
theorem stepDenominator_ne_zero {d : ℤ} {z : ℂ} (hz : ∀ m : ℤ, z ≠ (m : ℂ) + (d : ℂ) / 2) :
    1 - exp (-(2 * π * I * (z - (d : ℂ) / 2))) ≠ 0 := fun h => by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
  refine hz (-m) ?_
  have h2 : (2 * π * I : ℂ) * (z - (d : ℂ) / 2 + m) = 0 := by linear_combination -hm
  have := (mul_eq_zero.1 h2).resolve_left two_pi_I_ne_zero
  push_cast
  linear_combination this

/-- The kernel is meromorphic. -/
theorem meromorphicAt_stepKernel (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (d : ℤ) (x : Fin N → ℂ) (j : Fin N) (z : ℂ) :
    MeromorphicAt (stepKernel k p q d x j) z :=
  (meromorphicAt_summand_update hn k p q x j z).div
    (AnalyticAt.meromorphicAt (by fun_prop))

/-- The kernel is analytic off the walls and the lattice. -/
theorem analyticAt_stepKernel (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) {d : ℤ} (x : Fin N → ℂ) (j : Fin N) {z : ℂ}
    (hz : ∀ i, i ≠ j → OffPoles (k + N) p (z - x i))
    (hd : ∀ m : ℤ, z ≠ (m : ℂ) + (d : ℂ) / 2) : AnalyticAt ℂ (stepKernel k p q d x j) z :=
  (analyticAt_summand_update hn k p q hl hp x j hz).div (by fun_prop) (stepDenominator_ne_zero hd)

/-- At a lattice point off the walls `2πi` times the residue is the summand. -/
theorem residue_stepKernel_lattice (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (d : ℤ) (x : Fin N → ℂ) (j : Fin N) (m : ℤ)
    (hz : ∀ i, i ≠ j → OffPoles (k + N) p ((m : ℂ) + (d : ℂ) / 2 - x i)) :
    2 * π * I * residue (stepKernel k p q d x j) ((m : ℂ) + (d : ℂ) / 2) =
      seifertSurgerySummand k p q (Function.update x j ((m : ℂ) + (d : ℂ) / 2)) := by
  set a : ℂ := (m : ℂ) + (d : ℂ) / 2 with ha
  set D : ℂ → ℂ := fun z => 1 - exp (-(2 * π * I * (z - (d : ℂ) / 2))) with hD
  have hone : exp (-(2 * π * I * (a - (d : ℂ) / 2))) = 1 := by
    refine exp_eq_one_iff.2 ⟨-m, ?_⟩
    simp [ha]; ring
  have hDa : D a = 0 := by simp [hD, hone]
  have hder : HasDerivAt D (2 * π * I) a := by
    have h := (((((hasDerivAt_id a).sub_const ((d : ℂ) / 2)).const_mul (2 * π * I)).neg).cexp).const_sub 1
    simp only [id_eq, Pi.neg_apply, mul_one, hone, one_mul, neg_neg] at h
    exact h
  have hval : dslope D a a = 2 * π * I := by rw [dslope_same]; exact hder.deriv
  have hdan : AnalyticAt ℂ (dslope D a) a := by
    obtain ⟨c, hc⟩ := (show AnalyticAt ℂ D a by fun_prop)
    exact ⟨_, hc.has_fpower_series_dslope_fslope⟩
  set g : ℂ → ℂ := fun z => seifertSurgerySummand k p q (Function.update x j z) / dslope D a z
  have hg : AnalyticAt ℂ g a :=
    (analyticAt_summand_update hn k p q hl hp x j hz).div hdan (hval ▸ two_pi_I_ne_zero)
  have heq : stepKernel k p q d x j =ᶠ[𝓝[≠] a] fun z => g z / (z - a) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
    have h := sub_smul_dslope D a z
    rw [hDa, sub_zero, smul_eq_mul] at h
    simp only [stepKernel, g, div_div]
    rw [mul_comm (dslope D a z), h]
  rw [residue_congr heq, residue_div_sub hg]
  simp only [g, hval]
  field_simp

/-- Far out on a strip of the direction of the contour the kernel is below a Gaussian. -/
theorem exists_norm_stepKernel_le (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) (d : ℤ)
    (x : Fin N → ℂ) (j : Fin N) (α W : ℝ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 W, ∀ v : ℝ, R ≤ |v| →
      ‖stepKernel k p q d x j ((α : ℂ) + t + dualLine (seifertH p q) * v)‖ ≤
        C * Real.exp (-(π / (2 * (((k + N) * ∏ m, p m : ℕ) : ℝ))) * v ^ 2) := by
  set s := seifertH p q with hsdef
  set L := (k + N) * ∏ m, p m with hL
  set ω := dualLine s with hω
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero
    (mul_ne_zero hl (prod_ne_zero_iff.2 fun m _ => hp m)))
  have hωi : 0 < |ω.im| := abs_pos.2 (dualLine_im_ne_zero hs)
  set R : ℝ := (1 + ∑ i, |(x i).im|) / |ω.im| with hR
  obtain ⟨C₀, c₀, hC₀, hc₀, hb₀⟩ := exists_norm_pairRatio_le (k + N) p K hl
  have hfar : ∀ t v : ℝ, R ≤ |v| → 1 + ∑ i, |(x i).im| ≤ |((α : ℂ) + t + ω * v).im| := by
    intro t v hv
    rw [hR, div_le_iff₀ hωi] at hv
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_add, mul_zero]
    rw [abs_mul]
    linarith
  have himle : ∀ t v : ℝ, |((α : ℂ) + t + ω * v).im| = |ω.im| * |v| := fun t v => by
    simp [abs_mul]
  have hfree : ∀ t v : ℝ, R ≤ |v| → ∀ i, i ≠ j →
      ‖pairRatio (k + N) p K ((α : ℂ) + t + ω * v - x i)‖ ≤
        C₀ * Real.exp (c₀ * ∑ a, |(x a).im|) * Real.exp (c₀ * |ω.im| * |v|) ∧
      ‖pairRatio (k + N) p K (x i - ((α : ℂ) + t + ω * v))‖ ≤
        C₀ * Real.exp (c₀ * ∑ a, |(x a).im|) * Real.exp (c₀ * |ω.im| * |v|) := by
    intro t v hv i _
    have h1 := hfar t v hv
    have h2 : |(x i).im| ≤ ∑ a, |(x a).im| :=
      single_le_sum (f := fun a => |(x a).im|) (fun a _ => abs_nonneg _) (mem_univ i)
    have key : ∀ y : ℂ, |y.im| = |((α : ℂ) + t + ω * v - x i).im| →
        ‖pairRatio (k + N) p K y‖ ≤
          C₀ * Real.exp (c₀ * ∑ a, |(x a).im|) * Real.exp (c₀ * |ω.im| * |v|) := fun y hy => by
      have hge : 1 ≤ |y.im| := by
        rw [hy, sub_im]
        have := abs_sub_abs_le_abs_sub ((α : ℂ) + t + ω * v).im (x i).im
        linarith
      refine (hb₀ y hge).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀
      rw [mul_assoc c₀, ← mul_add, hy, sub_im]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hc₀
      rw [himle]
      linarith
    refine ⟨key _ rfl, key _ ?_⟩
    rw [sub_im, sub_im, abs_sub_comm]
  set D : Fin N → Fin N → ℝ := fun i i' =>
    C₀ * Real.exp (c₀ * ∑ a, |(x a).im|) + ‖pairRatio (k + N) p K (x i - x i')‖ with hDdef
  have hD : ∀ i i', 0 ≤ D i i' := fun i i' => by positivity
  have hpair : ∀ t v : ℝ, R ≤ |v| → ∀ i, ∀ i' ∈ Ioi i,
      ‖pairRatio (k + N) p K (Function.update x j ((α : ℂ) + t + ω * v) i -
        Function.update x j ((α : ℂ) + t + ω * v) i')‖ ≤
          D i i' * Real.exp (c₀ * |ω.im| * |v|) := by
    intro t v hv i i' hi'
    have hne : i ≠ i' := ne_of_lt (mem_Ioi.1 hi')
    have h1 : (1 : ℝ) ≤ Real.exp (c₀ * |ω.im| * |v|) := Real.one_le_exp (by positivity)
    rw [hDdef, add_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      exact ((hfree t v hv i' hne.symm).1).trans (le_add_of_nonneg_right (by positivity))
    by_cases hij' : i' = j
    · subst hij'
      simp only [Function.update_self, Function.update_of_ne hne]
      exact ((hfree t v hv i hne).2).trans (le_add_of_nonneg_right (by positivity))
    simp only [Function.update_of_ne hij, Function.update_of_ne hij']
    exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans (le_add_of_nonneg_left (by positivity))
  set M : ℝ := |α| + |W| with hM
  set A : ℝ := 2 * π / L * M + (∑ i : Fin N, ∑ _i' ∈ Ioi i, c₀ * |ω.im|) with hA
  set G : ℝ := ∏ i ∈ univ.erase j, ‖exp (-(π * I * (s : ℂ) * x i ^ 2) / (L : ℂ))‖ with hG
  set B : ℝ := 2 * (G * ∏ i, ∏ i' ∈ Ioi i, D i i') * Real.exp (π / L * M ^ 2)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∏ i, ∏ i' ∈ Ioi i, D i i' := prod_nonneg fun i _ => prod_nonneg fun i' _ => hD i i'
    have : 0 ≤ G := prod_nonneg fun i _ => norm_nonneg _
    positivity
  refine ⟨B * Real.exp (A ^ 2 * L / (2 * π)), R, by positivity, fun t ht v hv => ?_⟩
  set z : ℂ := (α : ℂ) + t + ω * v
  have hden : 1 / 2 ≤ ‖1 - exp (-(2 * π * I * (z - (d : ℂ) / 2)))‖ := by
    have he : ‖exp (-(2 * π * I * (z - (d : ℂ) / 2)))‖ = Real.exp (2 * π * z.im) := by
      rw [norm_exp]; congr 1; simp
    have h1 : 1 ≤ |z.im| := le_trans (le_add_of_nonneg_right (sum_nonneg fun a _ => abs_nonneg _))
      (hfar t v hv)
    have hπ := Real.two_le_pi
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h] at h1
      rw [norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [he, norm_one]
      nlinarith [Real.add_one_le_exp (2 * π * z.im)]
    · rw [abs_of_nonpos h] at h1
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [he, norm_one]
      have hpos := Real.exp_pos (2 * π * z.im)
      have hm : Real.exp (2 * π * z.im) * Real.exp (-(2 * π * z.im)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : (2 : ℝ) ≤ Real.exp (-(2 * π * z.im)) := by
        nlinarith [Real.add_one_le_exp (-(2 * π * z.im))]
      nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
  have hgauss : ‖exp (-(π * I * (s : ℂ) * ∑ i, Function.update x j z i ^ 2) / (L : ℂ))‖ ≤
      G * Real.exp (-(π / L) * v ^ 2 + 2 * π / L * M * |v| + π / L * M ^ 2) := by
    rw [mul_sum, ← sum_neg_distrib, sum_div, exp_sum, norm_prod,
      ← mul_prod_erase _ _ (mem_univ j), Function.update_self, mul_comm, hG,
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
    refine mul_le_mul_of_nonneg_left ((norm_gaussian_line_le hs ((α : ℂ) + t) v).trans
      (Real.exp_le_exp.2 ?_)) (prod_nonneg fun i _ => norm_nonneg _)
    have hz : ‖(α : ℂ) + t‖ ≤ M := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_real, Real.norm_eq_abs, hM]
      have := abs_le_abs_of_nonneg ht.1 ht.2
      linarith
    gcongr
  have hprod : ‖∏ i, ∏ i' ∈ Ioi i, pairRatio (k + N) p K
      (Function.update x j z i - Function.update x j z i')‖ ≤
      (∏ i, ∏ i' ∈ Ioi i, D i i') *
        Real.exp ((∑ i : Fin N, ∑ _i' ∈ Ioi i, c₀ * |ω.im|) * |v|) := by
    simp only [norm_prod, sum_mul, Real.exp_sum, ← prod_mul_distrib]
    exact prod_le_prod (fun i _ => prod_nonneg fun i' _ => norm_nonneg _) fun i _ =>
      prod_le_prod (fun i' _ => norm_nonneg _) fun i' hi' => hpair t v hv i i' hi'
  rw [stepKernel, norm_div, summand_eq hn, norm_mul, ← hsdef,
    show ((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) = (L : ℂ) by rw [hL, Nat.cast_mul]]
  refine (div_le_div₀ ?_ (mul_le_mul hgauss hprod (norm_nonneg _) ?_) one_half_pos hden).trans ?_
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => norm_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun i' _ => hD i i') (Real.exp_nonneg _))
  · exact mul_nonneg (prod_nonneg fun i _ => norm_nonneg _) (Real.exp_nonneg _)
  have hexp : -(π / L) * v ^ 2 + A * |v| ≤ A ^ 2 * L / (2 * π) + -(π / (2 * L)) * v ^ 2 := by
    have h := two_mul_le_add_sq (π * |v|) (A * L)
    rw [← sub_nonneg] at h ⊢
    have key : A ^ 2 * L / (2 * π) + -(π / (2 * L)) * v ^ 2 - (-(π / L) * v ^ 2 + A * |v|) =
        ((π * |v|) ^ 2 + (A * L) ^ 2 - 2 * (π * |v|) * (A * L)) / (2 * π * L) := by
      rw [mul_pow π, sq_abs]
      field_simp
      ring
    rw [key]
    positivity
  calc _ = B * Real.exp (-(π / L) * v ^ 2 + A * |v|) := by
        simp only [B, hA, Real.exp_add, add_mul]
        ring
    _ ≤ _ := by
        rw [mul_assoc B, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hB

/-- **One step of the splitting.**  Let no line through the real points `α`, `α + L` meet a wall
or the lattice, and `S` be points of the open strip between these lines that contain all walls and
lattice points there.  The integral of the summand over the line through `α` for `H = 1`, through
`α + L` for `H = -1`, is `2πi` times the sum of the residues of the kernel at `S`. -/
theorem integral_summand_line_eq_sum_residues (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0)
    (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ}
    (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
    (x : Fin N → ℂ) (j : Fin N) {α : ℝ} (S : Finset ℂ)
    (hα : ∀ i, i ≠ j → SeparatedCoord (k + N) p (α - lineCoord (seifertH p q) (x i)))
    (hlat : ∀ m : ℤ, α ≠ (m : ℝ) + (d : ℝ) / 2)
    (hS : ∀ c ∈ S, α < lineCoord (seifertH p q) c ∧
      lineCoord (seifertH p q) c < α + (((k + N) * ∏ m, p m : ℕ) : ℝ))
    (hcover : ∀ z : ℂ, α < lineCoord (seifertH p q) z →
      lineCoord (seifertH p q) z < α + (((k + N) * ∏ m, p m : ℕ) : ℝ) → z ∉ S →
      (∀ i, i ≠ j → OffPoles (k + N) p (z - x i)) ∧ ∀ m : ℤ, z ≠ (m : ℂ) + (d : ℂ) / 2) :
    let b : ℂ := if seifertH p q = 1 then (α : ℂ)
      else (α : ℂ) + (((k + N) * ∏ m, p m : ℕ) : ℂ)
    Integrable (fun u : ℝ => seifertSurgerySummand k p q
        (Function.update x j (b + dualLine (seifertH p q) * u))) ∧
      dualLine (seifertH p q) * ∫ u : ℝ, seifertSurgerySummand k p q
          (Function.update x j (b + dualLine (seifertH p q) * u)) =
        2 * π * I * ∑ c ∈ S, residue (stepKernel k p q d x j) c := by
  set s := seifertH p q with hsdef
  set L := (k + N) * ∏ m, p m with hL
  set ω := dualLine s with hω
  intro b
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero
    (mul_ne_zero hl (prod_ne_zero_iff.2 fun m _ => hp m)))
  have hcoord : ∀ t v : ℝ, lineCoord s ((α : ℂ) + t + ω * v) = α + t := fun t v => by
    rw [lineCoord_add_mul hs, ← ofReal_add, lineCoord_ofReal]
  have hedge : ∀ t : ℝ, (t = 0 ∨ t = L) → ∀ v : ℝ,
      (∀ i, i ≠ j → OffPoles (k + N) p ((α : ℂ) + t + ω * v - x i)) ∧
        ∀ m : ℤ, (α : ℂ) + t + ω * v ≠ (m : ℂ) + (d : ℂ) / 2 := by
    intro t ht v
    refine ⟨fun i hi => SeparatedCoord.offPoles (s := s) ?_, fun m hm => ?_⟩
    · rw [lineCoord_sub, hcoord]
      intro u hu
      rcases ht with rfl | rfl
      · exact hα i hi u (by linarith)
      · have h := hα i hi (u - ((∏ m, p m : ℕ) : ℤ))
          (by rw [hL] at hu; push_cast at hu ⊢; linear_combination hu)
        simpa using h
    · have h := congrArg (lineCoord s) hm
      rw [hcoord, show (m : ℂ) + (d : ℂ) / 2 = (((m : ℝ) + (d : ℝ) / 2 : ℝ) : ℂ) by
        push_cast; rfl, lineCoord_ofReal] at h
      rcases ht with rfl | rfl
      · exact hlat m (by linarith)
      · exact hlat (m - L) (by push_cast; linarith)
  obtain ⟨C, R, hC, hbound⟩ := exists_norm_stepKernel_le hn k p q hl hp hs d x j α L
  set c : ℝ := π / (2 * (L : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  have hint : ∀ t : ℝ, (t = 0 ∨ t = L) →
      Integrable fun u : ℝ => stepKernel k p q d x j ((α : ℂ) + t + ω * u) := by
    intro t ht
    have hcont : Continuous fun u : ℝ => stepKernel k p q d x j ((α : ℂ) + t + ω * u) :=
      continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
        (f := fun u : ℝ => (α : ℂ) + t + ω * u)
        (analyticAt_stepKernel hn k p q hl hp x j (hedge t ht u).1 (hedge t ht u).2).continuousAt
        (by fun_prop)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ((integrable_exp_neg_mul_sq hcpos).const_mul (C + max B 0 * Real.exp (c * R ^ 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [add_mul]
    rcases le_total R |u| with hu | hu
    · refine (hbound t ?_ u hu).trans (le_add_of_nonneg_right (by positivity))
      rcases ht with rfl | rfl <;> simp [hLpos.le]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have h1 : 1 ≤ Real.exp (c * R ^ 2) * Real.exp (-c * u ^ 2) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : u ^ 2 ≤ R ^ 2 := sq_le_sq.2 (hu.trans (le_abs_self R))
        nlinarith
      calc _ ≤ max B 0 := (hB u (abs_le.1 hu)).trans (le_max_left _ _)
        _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_right (le_max_right _ _) h1
  have hstrip := integral_sub_eq_sum_residues_slanted (F := stepKernel k p q d x j) (a := (α : ℂ))
    (ω := ω) (dualLine_im_ne_zero hs) hLpos S
    (fun c hc => by
      obtain ⟨v, hv⟩ := exists_eq_lineCoord_add hs c
      obtain ⟨h1, h2⟩ := hS c hc
      exact ⟨lineCoord s c - α, v, by linarith, by linarith, by
        conv_lhs => rw [hv]
        push_cast; ring⟩)
    (fun t ht v hv => by
      rcases eq_or_lt_of_le ht.1 with h | h1
      · exact (analyticAt_stepKernel hn k p q hl hp x j (hedge t (Or.inl h.symm) v).1
          (hedge t (Or.inl h.symm) v).2).differentiableAt
      rcases eq_or_lt_of_le ht.2 with h | h2
      · exact (analyticAt_stepKernel hn k p q hl hp x j (hedge t (Or.inr h) v).1
          (hedge t (Or.inr h) v).2).differentiableAt
      · obtain ⟨h3, h4⟩ := hcover _ (by rw [hcoord]; linarith) (by rw [hcoord]; linarith) hv
        exact (analyticAt_stepKernel hn k p q hl hp x j h3 h4).differentiableAt)
    (fun c _ => meromorphicAt_stepKernel hn k p q d x j c)
    (fun ε hε => by
      obtain ⟨R', hR'⟩ : ∃ R', C / (c * ε) ≤ R' := ⟨_, le_rfl⟩
      refine ⟨max (max R R') 1, fun t ht v hv => (hbound t ht v ?_).trans ?_⟩
      · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hv
      have h1 : 1 ≤ |v| := (le_max_right _ _).trans hv
      have h2 : C / (c * ε) ≤ |v| := hR'.trans (((le_max_right _ _).trans (le_max_left _ _)).trans hv)
      rw [div_le_iff₀ (mul_pos hcpos hε)] at h2
      have h3 : |v| ≤ v ^ 2 := by rw [← sq_abs]; nlinarith
      have h4 : c * |v| ≤ Real.exp (c * v ^ 2) := by
        nlinarith [Real.add_one_le_exp (c * v ^ 2)]
      have h5 : Real.exp (c * v ^ 2) * Real.exp (-c * v ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc C * Real.exp (-c * v ^ 2) ≤ ε * (c * |v|) * Real.exp (-c * v ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ ≤ ε * (Real.exp (c * v ^ 2) * Real.exp (-c * v ^ 2)) := by
            linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hε.le)
              (Real.exp_nonneg (-c * v ^ 2))]
        _ = ε := by rw [h5, mul_one])
    (by simpa using hint 0 (Or.inl rfl)) (hint L (Or.inr rfl))
  have hLc : ((L : ℝ) : ℂ) = (L : ℂ) := by simp
  have hh0 : Integrable fun u : ℝ => stepKernel k p q d x j ((α : ℂ) + ω * u) := by
    simpa using hint 0 (Or.inl rfl)
  have hh1 : Integrable fun u : ℝ => stepKernel k p q d x j ((α : ℂ) + L + ω * u) := by
    simpa using hint L (Or.inr rfl)
  simp only [hLc] at hstrip
  have hlatshift : ∀ z : ℂ, exp (-(2 * π * I * (z + (L : ℂ) - (d : ℂ) / 2))) =
      exp (-(2 * π * I * (z - (d : ℂ) / 2))) := fun z => by
    refine exp_eq_exp_iff_exists_int.2 ⟨-(L : ℤ), ?_⟩
    push_cast; ring
  have hne : ∀ u : ℝ, 1 - exp (-(2 * π * I * ((α : ℂ) + ω * u - (d : ℂ) / 2))) ≠ 0 := fun u => by
    have h := (hedge 0 (Or.inl rfl) u).2
    simp only [ofReal_zero, add_zero] at h
    exact stepDenominator_ne_zero h
  have hper : ∀ u : ℝ, seifertSurgerySummand k p q (Function.update x j (b + ω * u)) =
      (s : ℂ) * (stepKernel k p q d x j ((α : ℂ) + ω * u) -
        stepKernel k p q d x j ((α : ℂ) + L + ω * u)) := fun u => by
    simp only [stepKernel]
    rw [add_right_comm (α : ℂ) (L : ℂ), hlatshift,
      summand_update_add_period hn k p q hl hp hs hd x j, ← hsdef, ← sub_div]
    have hn0 := hne u
    rcases hs with h | h <;> simp only [b, h, if_true, show ((-1 : ℤ) = 1) = False by simp, if_false]
    · rw [Int.cast_one, one_mul, mul_one, eq_div_iff hn0]
      ring
    · rw [add_right_comm (α : ℂ) (L : ℂ), summand_update_add_period hn k p q hl hp
        (Or.inr h) hd x j, ← hsdef, h, Int.cast_neg, Int.cast_one, mul_div_assoc', eq_div_iff hn0,
        mul_neg_one, neg_mul, neg_neg, exp_neg]
      field_simp
      ring
  simp only [hper]
  refine ⟨(hh0.sub hh1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hh0 hh1, mul_left_comm, hstrip]
  have hsign : -(Real.sign ω.im : ℂ) = (s : ℂ) := by
    rw [hω, dualLine_eq hs]
    rcases hs with h | h <;> rw [h]
    · rw [Real.sign_of_neg (by simp)]; simp
    · rw [Real.sign_of_pos (by simp)]; simp
  rw [hsign, ← mul_assoc, ← mul_assoc]
  rcases hs with h | h <;> rw [h] <;> simp

/-- The points of the open strip between `-1/4` and `L - 1/4` on the walls through the other
coordinates. -/
def wallPoints (k : ℕ) (p : Fin n → ℕ) (s : ℤ) (x : Fin N → ℂ) (j : Fin N) : Set ℂ :=
  {w | lineCoord s w ∈ Set.Ioo (-1 / 4 : ℝ) ((((k + N) * ∏ m, p m : ℕ) : ℝ) - 1 / 4) ∧
    ∃ i, i ≠ j ∧ ∃ t : ℤ, w - x i = ((k + N : ℕ) : ℂ) * t}

/-- There are finitely many wall points in the strip. -/
theorem finite_wallPoints (k : ℕ) (p : Fin n → ℕ) (s : ℤ) (hl : k + N ≠ 0) (x : Fin N → ℂ)
    (j : Fin N) : (wallPoints k p s x j).Finite := by
  refine ((Set.finite_univ (α := Fin N)).biUnion fun i _ =>
    ((Set.finite_Icc ⌊((-1 / 4 : ℝ) - lineCoord s (x i)) / ((k + N : ℕ) : ℝ)⌋
      ⌈(((((k + N) * ∏ m, p m : ℕ) : ℝ) - 1 / 4) - lineCoord s (x i)) / ((k + N : ℕ) : ℝ)⌉).image
        fun t : ℤ => x i + ((k + N : ℕ) : ℂ) * t)).subset ?_
  rintro w ⟨⟨h1, h2⟩, i, -, t, ht⟩
  have hw : w = x i + ((k + N : ℕ) : ℂ) * t := by linear_combination ht
  have hc : lineCoord s w = lineCoord s (x i) + ((k + N : ℕ) : ℝ) * t := by
    rw [hw, lineCoord_add, show ((k + N : ℕ) : ℂ) * t = ((((k + N : ℕ) : ℝ) * t : ℝ) : ℂ) by
      push_cast; rfl, lineCoord_ofReal]
  have hlpos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
  refine Set.mem_iUnion₂.2 ⟨i, Set.mem_univ i, t, ⟨?_, ?_⟩, hw.symm⟩
  · refine Int.cast_le.1 ((Int.floor_le _).trans ?_)
    rw [div_le_iff₀ hlpos]
    linarith
  · refine Int.cast_le.1 (le_trans ?_ (Int.le_ceil _))
    rw [le_div_iff₀ hlpos]
    linarith

open Classical in
/-- **One step of the splitting, lattice and walls apart.**  With `a = -1/4` for `H = 1` and
`a = L - 1/4` for `H = -1`, the integral of the summand over the line through `a` in one
coordinate is its sum over the lattice points of a period off the walls plus `2πi` times the
residues on the walls. -/
theorem integral_summand_line_eq_lattice_add_wall (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0)
    (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ} (hd01 : d = 0 ∨ d = 1)
    (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
    (x : Fin N → ℂ) (j : Fin N)
    (hsep : ∀ i, i ≠ j →
      SeparatedCoord (k + N) p (lineCoord (seifertH p q) (x i) + 1 / 4)) :
    let a : ℂ := if seifertH p q = 1 then -1 / 4
      else (((k + N) * ∏ m, p m : ℕ) : ℂ) - 1 / 4
    Integrable (fun u : ℝ => seifertSurgerySummand k p q
        (Function.update x j (a + dualLine (seifertH p q) * u))) ∧
      dualLine (seifertH p q) * ∫ u : ℝ, seifertSurgerySummand k p q
          (Function.update x j (a + dualLine (seifertH p q) * u)) =
        (∑ m ∈ univ.filter fun m : Fin ((k + N) * ∏ m, p m) => ∀ i, i ≠ j → ∀ t : ℤ,
            ((m : ℕ) : ℂ) + (d : ℂ) / 2 - x i ≠ ((k + N : ℕ) : ℂ) * t,
          seifertSurgerySummand k p q (Function.update x j (((m : ℕ) : ℂ) + (d : ℂ) / 2))) +
          ∑ᶠ w ∈ wallPoints k p (seifertH p q) x j,
            2 * π * I * residue (stepKernel k p q d x j) w := by
  set s := seifertH p q with hsdef
  set L := (k + N) * ∏ m, p m with hL
  set lat : Finset ℂ := (univ.filter fun m : Fin L => ∀ i, i ≠ j → ∀ t : ℤ,
    ((m : ℕ) : ℂ) + (d : ℂ) / 2 - x i ≠ ((k + N : ℕ) : ℂ) * t).image
      fun m : Fin L => ((m : ℕ) : ℂ) + (d : ℂ) / 2 with hlatdef
  set W := (finite_wallPoints k p s hl x j).toFinset with hW
  intro a
  have hdc : (d : ℝ) = 0 ∨ (d : ℝ) = 1 := by
    rcases hd01 with rfl | rfl
    · left; simp
    · right; simp
  have hcoord : ∀ m : ℤ, lineCoord s ((m : ℂ) + (d : ℂ) / 2) = (m : ℝ) + (d : ℝ) / 2 := fun m => by
    rw [show (m : ℂ) + (d : ℂ) / 2 = (((m : ℝ) + (d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      lineCoord_ofReal]
  have hdisj : Disjoint lat W := by
    rw [Finset.disjoint_left]
    intro c hc hcW
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨-, i, hi, t, ht⟩ := (Set.Finite.mem_toFinset _).1 hcW
    exact (mem_filter.1 hm).2 i hi t ht
  have hstep := integral_summand_line_eq_sum_residues hn k p q hl hp hs hd x j
    (α := (-1 / 4 : ℝ)) (lat ∪ W)
    (fun i hi t ht => by
      have h := hsep i hi (-t) (by push_cast at ht ⊢; linarith)
      exact (dvd_neg).1 h)
    (fun m hm => by
      have h : 4 * m + 2 * d = -1 := by
        have h' : ((4 * m + 2 * d : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h'
      omega)
    (fun c hc => by
      rcases Finset.mem_union.1 hc with h | h
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h
        have h0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : ((m : ℕ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast m.isLt
        have hc := hcoord ((m : ℕ) : ℤ)
        push_cast at hc
        rw [hc]
        rcases hdc with h | h <;> rw [h] <;> constructor <;> linarith
      · obtain ⟨⟨h1, h2⟩, -⟩ := (Set.Finite.mem_toFinset _).1 h
        exact ⟨h1, by linarith⟩)
    (fun z h1 h2 hz => by
      rw [Finset.mem_union, not_or] at hz
      have hoff : ∀ i, i ≠ j → ∀ t : ℤ, z - x i ≠ ((k + N : ℕ) : ℂ) * t := fun i hi t ht =>
        hz.2 ((Set.Finite.mem_toFinset _).2 ⟨⟨h1, by linarith⟩, i, hi, t, ht⟩)
      refine ⟨fun i hi t ht => absurd ht (hoff i hi t), fun m hm => hz.1 ?_⟩
      subst hm
      rw [hcoord] at h1 h2
      have hm0 : 0 ≤ m := by
        have h' : ((-1 : ℤ) : ℝ) < m := by push_cast; rcases hdc with h | h <;> linarith
        have := Int.cast_lt.1 h'
        omega
      have hmL : m < (L : ℤ) := by
        have h' : (m : ℝ) < ((L : ℤ) : ℝ) := by push_cast; rcases hdc with h | h <;> linarith
        exact Int.cast_lt.1 h'
      obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      refine Finset.mem_image.2 ⟨⟨u, by exact_mod_cast hmL⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      simpa using hoff)
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_wallPoints k p s hl x j), ← hW]
  have hb : (if s = 1 then ((-1 / 4 : ℝ) : ℂ) else ((-1 / 4 : ℝ) : ℂ) + (L : ℂ)) = a := by
    simp only [a]
    split_ifs <;> push_cast <;> ring
  simp only [← hsdef, ← hL, hb] at hstep
  refine ⟨hstep.1, hstep.2.trans ?_⟩
  rw [mul_sum, Finset.sum_union hdisj, hlatdef, Finset.sum_image fun a _ b _ h => by
    simpa [Fin.ext_iff] using h]
  refine congrArg (· + _) (sum_congr rfl fun m hm => ?_)
  have h := residue_stepKernel_lattice hn k p q hl hp d x j ((m : ℕ) : ℤ) fun i hi t ht =>
    absurd (by simpa using ht) ((mem_filter.1 hm).2 i hi t)
  simpa using h

end ChernSimons.SurgerySplitting

end
