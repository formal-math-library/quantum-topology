import Canon.Bridge.Proofs.Plumbing.GaussSum
import Canon.Lemmas.Plumbing.WRTSum

/-!
# The normalised coloured sum of a plumbing tree

The coloured sum of the one-vertex tree of weight `-1` is
`e(3/4k) √(2k) e(-1/8) / (ζ^(1/2) - ζ^(-1/2))`, by reciprocity at the matrix `-1`. So the coloured
sum of a plumbing tree with `s` vertices, divided by the `s`-th power of that value, is
`e((-3s - ∑ m)/4k) C B₀ / (2 (ζ^(1/2) - ζ^(-1/2)) √|det M|)`, where
`C = e(s/8) √|det M| / √(2k)ˢ` is the factor of the reciprocity and `B₀` the sum over the vectors
modulo `2k` with no coordinate divisible by `k`.

## Main results

* `Plumbing.colourSum_unique`: the value at the one-vertex tree of weight `-1`.
* `Plumbing.colourSum_div_pow_eq`: the normalised coloured sum.
-/

noncomputable section

open Finset Matrix Complex Canon

namespace Plumbing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The coloured sum of the one-vertex tree of weight `-1`. -/
theorem colourSum_unique [Unique V] (G : SimpleGraph V) [DecidableRel G.Adj] {m : V → ℤ}
    (hm : ∀ v, m v = -1) {k : ℕ} (hk : 2 ≤ k) :
    ∑ n ∈ Fintype.piFinset fun _ : V => Finset.Ico (1 : ℤ) k,
        (∏ v, (quantumSine k (n v) / quantumSine k 1) ^ (2 - (G.degree v : ℤ)) *
            cexp (2 * Real.pi * I / k * ((m v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
          ∏ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u w => quantumSine k (n u * n w) / quantumSine k 1,
              fun u w => by simp only [mul_comm (n u)]⟩ e =
      cexp (2 * Real.pi * I * (3 / (4 * k))) * (Real.sqrt (2 * k) : ℂ) *
        cexp (-(2 * Real.pi * I / 8)) / quantumSine k 1 := by
  classical
  have hadj : ∀ u w, ¬G.Adj u w := fun u w h => h.ne (Subsingleton.elim u w)
  have hbot : G = ⊥ := by ext u w; simp [hadj]
  have htree : G.IsTree := hbot ▸ SimpleGraph.IsTree.of_subsingleton
  have hdeg : ∀ v, G.degree v = 0 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w
    simp
  have hk0 : k ≠ 0 := by omega
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  set M := diagonal m + G.adjMatrix ℤ with hM
  have hMeq : M = -1 := by
    ext u w
    obtain rfl : u = w := Subsingleton.elim u w
    simp [hM, hm]
  have hneg : (-M.map (Int.cast : ℤ → ℝ)).PosDef := by
    rw [show -M.map (Int.cast : ℤ → ℝ) = 1 by
      ext u w
      obtain rfl : u = w := Subsingleton.elim u w
      simp [hMeq]]
    exact PosDef.one
  have hsymm : M.IsSymm := by rw [hMeq]; exact isSymm_one.neg
  have hdet : M.det = -1 := by simp [hMeq, det_unique]
  have hdp : ∀ n : V → ℤ, dualPairing M n n = -((n default : ℚ) ^ 2) := fun n => by
    have h := dualPairing_mulVec_right (A := M) (by rw [hdet]; norm_num) n (-n)
    rw [show M *ᵥ -n = n by simp [hMeq, neg_mulVec]] at h
    rw [h]
    simp [dotProduct, sq]
  have hR : ∀ x : V → ℤ,
      ∃! a, a ∈ ({0} : Finset (V → ℤ)) ∧ x - a ∈ LinearMap.range M.mulVecLin :=
    fun x => ⟨0, ⟨mem_singleton_self _, -x, by simp [hMeq]⟩,
      fun a ha => mem_singleton.1 ha.1⟩
  set ε := cexp (2 * Real.pi * I / 8) with hε
  set r : ℂ := (Real.sqrt (2 * k) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr]
    have : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.2 (by positivity)
    exact ofReal_ne_zero.2 this.ne'
  -- reciprocity evaluates the sum with a linear term
  have hgauss : ∀ n : V → ℤ,
      ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) (2 * k),
          cexp (2 * Real.pi * I *
            (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ n : ℤ) : ℂ) / (2 * k))) =
        r / ε * cexp (2 * Real.pi * I * ((n default : ℂ) ^ 2 / (4 * k))) := fun n => by
    have h := sum_exp_reciprocity hsymm hneg (k := k) (by omega) n hR
    have h0 : dualPairing M (0 : V → ℤ) (0 : V → ℤ) = 0 := by simp [hdp]
    have h0' : dualPairing M (0 : V → ℤ) n = 0 := by
      simpa using dualPairing_smul_left M 0 (0 : V → ℤ) n
    rw [sum_singleton, h0, h0', hdp, hdet, Fintype.card_unique] at h
    set T := ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) (2 * k),
      cexp (2 * Real.pi * I *
        (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ n : ℤ) : ℂ) / (2 * k)))
    have h1 : cexp (2 * Real.pi * I * ((n default : ℂ) ^ 2 / (4 * k))) = ε / r * T := by
      rw [hε, hr]
      convert h using 2
      · push_cast; ring
      · push_cast
        simp only [Real.sqrt_one, ofReal_one, mul_one, pow_one]
        ring_nf
    rw [h1]
    have hε0 : ε ≠ 0 := by rw [hε]; exact Complex.exp_ne_zero _
    field_simp [hε0, hr0]
  rw [colourSum_eq m htree hk, Fintype.card_unique, Fintype.sum_unique]
  -- the residues divisible by `k` add nothing
  have hsub : ∑ μ ∈ Fintype.piFinset fun _ : V =>
        (Finset.Ico (0 : ℤ) (2 * k)).filter fun j => ¬(k : ℤ) ∣ j,
        cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
          ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) =
      ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) (2 * k),
        cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
          ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) := by
    refine sum_subset (Fintype.piFinset_subset _ _ fun _ => Finset.filter_subset _ _)
      fun μ hμ hμ' => ?_
    have hdvd : (k : ℤ) ∣ μ default := by
      by_contra hndvd
      refine hμ' (Fintype.mem_piFinset.2 fun v => ?_)
      rw [Unique.eq_default v]
      exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hμ default, hndvd⟩
    rw [Fintype.prod_unique, hdeg, (quantumSine_eq_zero_iff hk0 _).2 hdvd,
      _root_.zero_zpow _ (by norm_num), mul_zero]
  -- the square expands into three sums with linear terms
  have hexpand : ∀ μ : V → ℤ,
      cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
          ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ)) =
        cexp (2 * Real.pi * I *
            (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ fun _ => (2 : ℤ) : ℤ) : ℂ) / (2 * k))) +
          cexp (2 * Real.pi * I *
            (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ fun _ => (-2 : ℤ) : ℤ) : ℂ) / (2 * k))) -
          2 * cexp (2 * Real.pi * I *
            (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ fun _ => (0 : ℤ) : ℤ) : ℂ) / (2 * k))) :=
      fun μ => by
    rw [Fintype.prod_unique, hdeg, Nat.cast_zero, sub_zero, zpow_ofNat]
    have hdot : ∀ c : ℤ, (μ ⬝ᵥ fun _ => c) = μ default * c := fun c => Fintype.sum_unique _
    simp only [hdot]
    simp only [mul_add, Complex.exp_add, quantumSine]
    push_cast
    set q : ℂ := Real.pi * I * μ default / k
    rw [show 2 * Real.pi * I * ((μ default : ℂ) * 2 / (2 * k)) = q + q by ring,
      show 2 * Real.pi * I * ((μ default : ℂ) * -2 / (2 * k)) = -q + -q by ring,
      mul_zero, zero_div, mul_zero, Complex.exp_zero, Complex.exp_add, Complex.exp_add]
    have hq : cexp q * cexp (-q) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination
      -2 * cexp (2 * Real.pi * I * (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k))) * hq
  rw [hsub, sum_congr rfl fun μ _ => hexpand μ, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    hgauss, hgauss, hgauss, hm, Complex.exp_neg, ← hε]
  set D := quantumSine k 1 with hD
  have hD0 : D ≠ 0 := quantumSine_one_ne_zero hk
  set u := cexp (Real.pi * I / (2 * k)) with hu
  have hu' : D = u ^ 2 - (u ^ 2)⁻¹ := by
    rw [hD, hu, quantumSine, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast
    congr 2 <;> ring
  have hu4 : cexp (2 * Real.pi * I * ((2 : ℂ) ^ 2 / (4 * k))) = u ^ 4 := by
    rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu3 : cexp (2 * Real.pi * I * (3 / (4 * k))) = u ^ 3 := by
    rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu1 : cexp (2 * Real.pi * I * (-(-1 : ℂ) / (4 * k))) = u := by
    rw [hu]; congr 1; ring
  push_cast
  rw [neg_sq, hu4, hu1, hu3, zero_pow two_ne_zero, zero_div, mul_zero, Complex.exp_zero]
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u ^ 4 - 1 = u ^ 2 * D := by rw [hu']; field_simp
  field_simp [hr0, hD0, hu0, Complex.exp_ne_zero]
  linear_combination 2 * ε⁻¹ * hu2

/-- **The normalised coloured sum of a plumbing tree**, with `G₀` a one-vertex tree of weight
`-1`. -/
theorem colourSum_div_pow_eq {G : SimpleGraph V} [DecidableRel G.Adj] (m : V → ℤ) (hG : G.IsTree)
    {k : ℕ} (hk : 2 ≤ k) (hdet : (diagonal m + G.adjMatrix ℤ).det ≠ 0)
    {W : Type*} [Fintype W] [DecidableEq W] [Unique W] (G₀ : SimpleGraph W)
    [DecidableRel G₀.Adj] {m₀ : W → ℤ} (hm₀ : ∀ v, m₀ v = -1) :
    (∑ n ∈ Fintype.piFinset fun _ : V => Finset.Ico (1 : ℤ) k,
        (∏ v, (quantumSine k (n v) / quantumSine k 1) ^ (2 - (G.degree v : ℤ)) *
            cexp (2 * Real.pi * I / k * ((m v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
          ∏ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u w => quantumSine k (n u * n w) / quantumSine k 1,
              fun u w => by simp only [mul_comm (n u)]⟩ e) /
      (∑ n ∈ Fintype.piFinset fun _ : W => Finset.Ico (1 : ℤ) k,
        (∏ v, (quantumSine k (n v) / quantumSine k 1) ^ (2 - (G₀.degree v : ℤ)) *
            cexp (2 * Real.pi * I / k * ((m₀ v : ℂ) * ((n v : ℂ) ^ 2 - 1) / 4))) *
          ∏ e ∈ G₀.edgeFinset, Sym2.lift
            ⟨fun u w => quantumSine k (n u * n w) / quantumSine k 1,
              fun u w => by simp only [mul_comm (n u)]⟩ e) ^ Fintype.card V =
      cexp (2 * Real.pi * I * ((-3 * (Fintype.card V : ℂ) - ∑ v, (m v : ℂ)) / (4 * k))) *
          (cexp (2 * Real.pi * I * ((Fintype.card V : ℂ) / 8)) *
            (Real.sqrt ((diagonal m + G.adjMatrix ℤ).det.natAbs : ℕ) : ℂ) /
              (Real.sqrt (2 * k) : ℂ) ^ Fintype.card V) *
        (∑ μ ∈ Fintype.piFinset fun _ : V =>
            (Finset.Ico (0 : ℤ) (2 * k)).filter fun j => ¬(k : ℤ) ∣ j,
          cexp (2 * Real.pi * I *
              (((μ ⬝ᵥ (diagonal m + G.adjMatrix ℤ) *ᵥ μ : ℤ) : ℂ) / (4 * k))) *
            ∏ v, quantumSine k (μ v) ^ (2 - (G.degree v : ℤ))) /
      (2 * quantumSine k 1 *
        (Real.sqrt ((diagonal m + G.adjMatrix ℤ).det.natAbs : ℕ) : ℂ)) := by
  set d := (Real.sqrt ((diagonal m + G.adjMatrix ℤ).det.natAbs : ℕ) : ℂ)
  have hd : d ≠ 0 := by
    have : 0 < Real.sqrt ((diagonal m + G.adjMatrix ℤ).det.natAbs : ℕ) :=
      Real.sqrt_pos.2 (by exact_mod_cast Int.natAbs_pos.2 hdet)
    exact ofReal_ne_zero.2 this.ne'
  have hr : (Real.sqrt (2 * k) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  rw [colourSum_eq m hG hk, colourSum_unique G₀ hm₀ hk]
  set s := Fintype.card V
  set D := quantumSine k 1
  have hD : D ≠ 0 := quantumSine_one_ne_zero hk
  simp only [div_pow, mul_pow, ← Complex.exp_nat_mul]
  have he : cexp (2 * Real.pi * I * (-(∑ v, (m v : ℂ)) / (4 * k))) =
      cexp (2 * Real.pi * I * ((-3 * (s : ℂ) - ∑ v, (m v : ℂ)) / (4 * k))) *
        cexp ((s : ℂ) * (2 * Real.pi * I * (3 / (4 * k)))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [show cexp ((s : ℂ) * -(2 * Real.pi * I / 8)) =
      (cexp (2 * Real.pi * I * ((s : ℂ) / 8)))⁻¹ by rw [← Complex.exp_neg]; congr 1; ring, he,
    pow_succ]
  field_simp [hd, hr, hD, Complex.exp_ne_zero]

end Plumbing

end
