/-
A choice of coefficients that makes a sum of terms transverse.
-/
import Canon.Lemmas.ContactOpenBook.LocalLemma
import Canon.Lemmas.ContactOpenBook.Section

/-!
# Transversality by the local lemma

The coefficients of the terms run over a grid of mesh `η`.  The event that the section and the
linear part of its differential are both small near a centre has probability `O(B³ η)` and shares
coefficients with `O(ℓ³)` others, so some choice avoids all of them once `B³ ℓ³ η` is small.

## Main results

* `ContactOpenBook.Ambient.Bounds.exists_choice`: the choice.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric Filter Finset

noncomputable section

namespace ContactOpenBook

/-- A subset of functions on `ι` whose fibres over the values away from `i` have at most `m`
points has at most `m` times as many points as there are functions away from `i`. -/
theorem card_mul_card_le_of_fibre {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (i : ι) (s : Finset (ι → V)) (m : ℕ)
    (h : ∀ w ∈ s, #{w' ∈ s | ∀ j ≠ i, w' j = w j} ≤ m) :
    #(s) * Fintype.card V ≤ m * Fintype.card (ι → V) := by
  let r : (ι → V) → ({j // j ≠ i} → V) := fun w j => w j
  have h1 : #(s) ≤ m * #(s.image r) := by
    refine Finset.card_le_mul_card_image s m fun b hb => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun w' _ => ?_))) (h w hw)
    exact ⟨fun e j hj => congrFun e ⟨j, hj⟩, fun e => funext fun j => e j j.2⟩
  have h2 : Fintype.card (ι → V) = Fintype.card V * Fintype.card ({j // j ≠ i} → V) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i V), Fintype.card_prod]
  rw [h2]
  refine le_trans (Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left m (card_le_univ _)))) ?_
  rw [mul_assoc, mul_comm (Fintype.card ({j // j ≠ i} → V))]

/-- The numbers of a range within `D` of one of them are at most `2 D + 1`. -/
theorem card_close_le {n : ℕ} (j₀ : Fin n) {D : ℝ} (hD : 0 ≤ D) :
    (#{j : Fin n | |((j : ℕ) : ℝ) - (j₀ : ℕ)| ≤ D} : ℝ) ≤ 2 * D + 1 := by
  set m : ℤ := (⌊D⌋₊ : ℤ) with hm
  have h : #{j : Fin n | |((j : ℕ) : ℝ) - (j₀ : ℕ)| ≤ D} ≤
      #(Finset.Icc (((j₀ : ℕ) : ℤ) - m) ((j₀ : ℕ) + m)) := by
    refine card_le_card_of_injOn (fun j => ((j : ℕ) : ℤ)) (fun j hj => ?_)
      fun a _ b _ e => Fin.ext (by simpa using e)
    simp only [coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hj
    have e : (((|((j : ℕ) : ℤ) - (j₀ : ℕ)|).toNat : ℕ) : ℤ) = |((j : ℕ) : ℤ) - (j₀ : ℕ)| :=
      Int.toNat_of_nonneg (abs_nonneg _)
    have h1 : (|((j : ℕ) : ℤ) - (j₀ : ℕ)|).toNat ≤ ⌊D⌋₊ := Nat.le_floor (by
      rw [← Int.cast_natCast, e]
      push_cast
      exact hj)
    have hint : |((j : ℕ) : ℤ) - (j₀ : ℕ)| ≤ m := by
      rw [hm, ← e]
      exact_mod_cast h1
    rw [abs_le] at hint
    simp only [coe_Icc, Set.mem_Icc]
    constructor <;> linarith
  rw [Int.card_Icc, show ((j₀ : ℕ) + m + 1 - (((j₀ : ℕ) : ℤ) - m)).toNat = 2 * ⌊D⌋₊ + 1 by
    omega] at h
  have h2 : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD
  refine (Nat.cast_le.2 h).trans ?_
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two) (by norm_num)

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The section: the terms over `P` and a seed `G √k ζ` times the peak at `p₀`. -/
def seededSum (k ℓ : ℝ) (P : Finset (Space N)) (c : Space N → ℂ × ℂ) (p₀ : Space N) (G : ℝ)
    (x : Space N) : ℂ :=
  A.sumTerms k ℓ P c x + A.term k ℓ p₀ (0, (G : ℂ)) x

/-- The section and the linear part of its differential are small at `z`. -/
def IsSmallAt (k : ℝ) (S : Space N → ℂ) (η : ℝ) (z : Space N) : Prop :=
  ‖S z‖ ≤ 2 * η ∧ ‖A.holo z (fderiv ℝ S z)‖ ≤ 3 * η * √k

/-- Smallness depends on the section near the point only. -/
theorem IsSmallAt.congr {A : Ambient N} {k η : ℝ} {S S' : Space N → ℂ} {z : Space N}
    (h : A.IsSmallAt k S η z) (he : S =ᶠ[𝓝 z] S') : A.IsSmallAt k S' η z := by
  rw [IsSmallAt, ← he.eq_of_nhds, ← he.fderiv_eq]
  exact h

/-- The section is smooth. -/
theorem contDiff_seededSum (k ℓ : ℝ) (P : Finset (Space N)) (c : Space N → ℂ × ℂ) (p₀ : Space N)
    (G : ℝ) :
    ContDiff ℝ ∞ (A.seededSum k ℓ P c p₀ G) :=
  (A.contDiff_sumTerms k ℓ P c).add (A.contDiff_term k ℓ p₀ _)

end Ambient

namespace Ambient.Bounds

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- The value of a point of the grid with `n` steps in the unit square of `ℂ × ℂ`. -/
def gridValue {n : ℕ} (v : Fin 4 → Fin n) : ℂ × ℂ :=
  ((⟨((v 0 : ℕ) : ℝ) / n, ((v 1 : ℕ) : ℝ) / n⟩ : ℂ),
    (⟨((v 2 : ℕ) : ℝ) / n, ((v 3 : ℕ) : ℝ) / n⟩ : ℂ))

/-- A point of the grid has norm at most two. -/
theorem norm_gridValue_le {n : ℕ} (v : Fin 4 → Fin n) : ‖gridValue v‖ ≤ 2 := by
  have h : ∀ i, |((v i : ℕ) : ℝ) / n| ≤ 1 := fun i => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (v i).pos
    rw [abs_of_nonneg (by positivity), div_le_one hn]
    exact_mod_cast (v i).isLt.le
  have h2 : ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 → ‖z‖ ≤ 2 := fun z hr hi =>
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  exact max_le (h2 _ (h 0) (h 1)) (h2 _ (h 2) (h 3))

/-- The coefficients given by a choice of grid points. -/
def gridCoeff {P : Finset (Space N)} {M : ℕ} (w : {p // p ∈ P} → Fin 4 → Fin M) (p : Space N) :
    ℂ × ℂ :=
  open scoped Classical in if h : p ∈ P then gridValue (w ⟨p, h⟩) else 0

/-- Such coefficients have norm at most two. -/
theorem norm_gridCoeff_le {P : Finset (Space N)} {M : ℕ} (w : {p // p ∈ P} → Fin 4 → Fin M)
    (p : Space N) :
    ‖gridCoeff w p‖ ≤ 2 := by
  classical
  simp only [gridCoeff]
  split
  · exact norm_gridValue_le _
  · simp

variable (hB : A.Bounds C δ)
include hB

/-- Two choices of the coefficient at `q` with small values and small linear parts at a nearby
point are close. -/
theorem exists_norm_coeff_le :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ η : ℝ, 1 ≤ k → 2 ≤ ℓ → 4 * ℓ / √k ≤ δ → 3 * C ^ 7 * (1 / √k) ≤ 3 / 4 →
      ∀ q ∈ A.carrier, ∀ z ∈ A.carrier, ‖z - q‖ ≤ 1 / √k → ∀ c : ℂ × ℂ,
        ‖A.term k ℓ q c z‖ ≤ 4 * η → ‖A.holo z (fderiv ℝ (A.term k ℓ q c) z)‖ ≤ 6 * η * √k →
        ‖c‖ ≤ K * η := by
  obtain ⟨K, hK, hT⟩ := hB.exists_fderiv_term_inner
  refine ⟨(1 + K) * (2 * Real.exp K * (6 + 4 * K * Real.exp K)) + 4 * Real.exp K, ?_, ?_⟩
  · have h1 : 1 ≤ Real.exp K := Real.one_le_exp (zero_le_one.trans hK)
    have : 0 ≤ (1 + K) * (2 * Real.exp K * (6 + 4 * K * Real.exp K)) := by positivity
    linarith
  intro k ℓ η hk hℓ hsmall h7 q hq z hz hd c hv hl
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hη : 0 ≤ η := by linarith [(norm_nonneg (A.term k ℓ q c z)).trans hv]
  have hkd : k * ‖z - q‖ ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hk0.le).trans
      (le_of_eq ?_)
    rw [div_pow, one_pow, Real.sq_sqrt hk0.le, mul_one_div_cancel hk0.ne']
  obtain ⟨hZ, hpk, hlin⟩ := hT k ℓ hk hℓ hsmall q hq z hz hkd c
  rw [mul_comm] at hZ
  set Z := (√k : ℂ) * A.zeta q (z - q) with hZdef
  set g := A.peak k ℓ q z with hg
  have hE := Real.exp_pos K
  have hsum : ‖c.1 + c.2 * Z‖ ≤ 4 * η * Real.exp K := by
    have h1 : ‖c.1 + c.2 * Z‖ * ‖g‖ ≤ 4 * η := by
      rw [← norm_mul]
      exact hv
    have h2 : ‖c.1 + c.2 * Z‖ * Real.exp (-K) ≤ 4 * η :=
      (mul_le_mul_of_nonneg_left hpk (norm_nonneg _)).trans h1
    rwa [Real.exp_neg, mul_inv_le_iff₀ hE] at h2
  have hzeta : 1 / 2 ≤ ‖A.holo z (A.zeta q)‖ := by
    have hdδ : ‖z - q‖ ≤ δ := hd.trans (le_trans (div_le_div_of_nonneg_right (by linarith) hs.le)
      hsmall)
    have h1 := (hB.holo_antiholo_zeta hq hz hdδ).2
    have h2 : 3 * C ^ 7 * ‖z - q‖ ≤ 3 * C ^ 7 * (1 / √k) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num)
        (pow_nonneg (le_trans zero_le_one hB.one_le) 7))
    nlinarith [norm_nonneg (A.holo z (A.zeta q))]
  have h3 : ‖c.2 * (√k : ℂ) * g * A.holo z (A.zeta q)‖ ≤
      6 * η * √k + K * √k * (4 * η * Real.exp K) := by
    refine (norm_le_norm_sub_add _ (A.holo z (fderiv ℝ (A.term k ℓ q c) z))).trans ?_
    rw [norm_sub_rev, add_comm (6 * η * √k)]
    exact add_le_add (hlin.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hl
  have h4 : ‖c.2‖ * (Real.exp (-K) * (1 / 2)) * √k ≤
      (6 * η + K * (4 * η * Real.exp K)) * √k := by
    refine le_trans ?_ (h3.trans (le_of_eq (by ring)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc ‖c.2‖ * (Real.exp (-K) * (1 / 2)) * √k = ‖c.2‖ * √k * Real.exp (-K) * (1 / 2) := by ring
      _ ≤ ‖c.2‖ * √k * ‖g‖ * ‖A.holo z (A.zeta q)‖ := by gcongr
  have h5 : ‖c.2‖ ≤ 2 * Real.exp K * (6 + 4 * K * Real.exp K) * η := by
    have := le_of_mul_le_mul_right h4 hs
    rw [Real.exp_neg, ← le_div_iff₀ (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  have h6 : ‖c.1‖ ≤ 4 * η * Real.exp K + K * (2 * Real.exp K * (6 + 4 * K * Real.exp K) * η) := by
    rw [← add_sub_cancel_right c.1 (c.2 * Z)]
    refine (norm_sub_le _ _).trans (add_le_add hsum ?_)
    rw [norm_mul, mul_comm K]
    exact mul_le_mul h5 hZ (norm_nonneg _) (by positivity)
  have h7 : 0 ≤ 4 * η * Real.exp K := by positivity
  have h8 : 0 ≤ K * (2 * Real.exp K * (6 + 4 * K * Real.exp K) * η) := by positivity
  have h9 : 0 ≤ 2 * Real.exp K * (6 + 4 * K * Real.exp K) * η := by positivity
  refine max_le ?_ ?_ <;> linarith

/-- The section of the coefficients `c` with the seed `G` at `p₀` is bounded at the scale. -/
theorem exists_isScaledBound_seededSum :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ G : ℝ, 1 ≤ k → 2 ≤ ℓ → 0 ≤ G → 12 * ℓ / √k ≤ δ → ∀ P : Finset (Space N),
      ↑P ⊆ A.carrier → (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) → ∀ c : Space N → ℂ × ℂ,
      (∀ p, ‖c p‖ ≤ 2) → ∀ p₀ ∈ A.carrier, ∀ q ∈ A.carrier,
        IsScaledBound k (K * (ℓ ^ 8 * (1 + G))) (ball q (2 / √k))
          (A.gauge k q (A.seededSum k ℓ P c p₀ G)) := by
  obtain ⟨K₁, hK₁, hsum⟩ := hB.exists_isScaledBound_sumTerms
  obtain ⟨K₂, hK₂, hterm⟩ := hB.isScaledBound_gauge_term
  refine ⟨2 * K₁ + K₂, le_add_of_nonneg_of_le (mul_nonneg zero_le_two (zero_le_one.trans hK₁)) hK₂,
      ?_⟩
  intro k ℓ G hk hℓ hG hsmall P hP hsep c hc p₀ hp₀ q hq
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have h5 : 5 * ℓ / √k ≤ δ := le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_two.trans hℓ)) hs.le) hsmall
  have h1 := hsum k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two q hq
  have hG' : ‖((0 : ℂ), (G : ℂ))‖ = G := by simp [Prod.norm_def, abs_of_nonneg hG, hG]
  have h2 : IsScaledBound k (K₂ * ℓ ^ 5 * G) (ball q (2 / √k))
      (A.gauge k q (A.term k ℓ p₀ (0, (G : ℂ)))) := by
    by_cases hp : ‖p₀ - q‖ ≤ 3 * ℓ / √k
    · simpa [hG'] using hterm k ℓ hk hℓ h5 p₀ hp₀ q hq hp (0, (G : ℂ))
    · refine ((IsScaledBound.const (0 : ℂ)).congr isOpen_ball fun y hy => ?_).mono
        (by rw [norm_zero]; positivity)
      show _ * A.term k ℓ p₀ _ y = 0
      rw [A.term_eqOn_zero hk0 hℓ hp _ hy, Pi.zero_apply, mul_zero]
  refine ((h1.add isOpen_ball h2).congr isOpen_ball fun y _ => ?_).mono ?_
  · simp only [gauge, seededSum, mul_add]
  · have e1 : ℓ ^ 5 ≤ ℓ ^ 8 := pow_le_pow_right₀ (one_le_two.trans hℓ) (by norm_num)
    have e2 : K₁ * ℓ ^ 8 * 2 ≤ 2 * K₁ * (ℓ ^ 8 * (1 + G)) := by
      have : 0 ≤ K₁ * ℓ ^ 8 * G := by positivity
      linarith
    have e3 : K₂ * ℓ ^ 5 * G ≤ K₂ * (ℓ ^ 8 * (1 + G)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul e1 (le_add_of_nonneg_left zero_le_one) hG
          (by positivity))
          (zero_le_one.trans hK₂)
    linarith

/-- **The probability of one point.**  At a point `z` near the centre `q` at most the proportion
`(K η) ^ 4` of the coefficients make the section and its linear part small. -/
theorem exists_card_small_le :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ G η : ℝ, 1 ≤ k → 2 ≤ ℓ → 4 * ℓ / √k ≤ δ → 3 * C ^ 7 * (1 / √k) ≤ 3 / 4 →
      0 < η → ∀ M : ℕ, 1 ≤ (M : ℝ) * η → ∀ (P : Finset (Space N)) (p₀ : Space N), ∀ q ∈ P,
          q ∈ A.carrier →
      ∀ z ∈ A.carrier, ‖z - q‖ ≤ 1 / √k →
        (Nat.card {w : {p // p ∈ P} → Fin 4 → Fin M //
          A.IsSmallAt k (A.seededSum k ℓ P (gridCoeff w) p₀ G) η z} : ℝ) ≤
            (K * η) ^ 4 * Fintype.card ({p // p ∈ P} → Fin 4 → Fin M) := by
  classical
  obtain ⟨K₄, hK₄, hcoeff⟩ := hB.exists_norm_coeff_le
  refine ⟨4 * K₄ + 1, le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans hK₄)), ?_⟩
  intro k ℓ G η hk hℓ hsmall h7 hη M hMη P p₀ q hq hqX z hzX hzq
  have hM : (0 : ℝ) < M := by
    rcases (Nat.cast_nonneg (α := ℝ) M).lt_or_eq with h | h
    · exact h
    · rw [← h] at hMη; linarith
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set bad : Finset ({p // p ∈ P} → Fin 4 → Fin M) :=
    {w | A.IsSmallAt k (A.seededSum k ℓ P (gridCoeff w) p₀ G) η z} with hbad
  set i₀ : {p // p ∈ P} := ⟨q, hq⟩ with hi₀
  set D : ℝ := K₄ * η * M with hD
  have hD0 : 0 ≤ D := by positivity
  have hfib : ∀ w ∈ bad, #{w' ∈ bad | ∀ j ≠ i₀, w' j = w j} ≤ ⌊(2 * D + 1) ^ 4⌋₊ := by
    intro w hw
    rw [hbad, Finset.mem_filter] at hw
    let box : Finset (Fin 4 → Fin M) := Fintype.piFinset fun i =>
      {j : Fin M | |((j : ℕ) : ℝ) - (w i₀ i : ℕ)| ≤ D}
    have hsub : ∀ w' ∈ {w' ∈ bad | ∀ j ≠ i₀, w' j = w j}, w' i₀ ∈ box := by
      intro w' hw'
      rw [Finset.mem_filter, hbad, Finset.mem_filter] at hw'
      obtain ⟨⟨-, hb'⟩, hagree⟩ := hw'
      set c := gridValue (w' i₀) - gridValue (w i₀) with hc
      have h4 : ‖c‖ ≤ K₄ * η := by
        have hSd : (fun x => A.seededSum k ℓ P (gridCoeff w') p₀ G x -
            A.seededSum k ℓ P (gridCoeff w) p₀ G x) = A.term k ℓ q c := funext fun x => by
          simp only [seededSum, add_sub_add_right_eq_sub, sumTerms, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single_of_mem q hq fun p hp hpq => ?_]
          · simp only [gridCoeff, dif_pos hq, term, hc, ← hi₀, Prod.fst_sub, Prod.snd_sub]
            ring
          · simp only [gridCoeff, dif_pos hp]
            rw [hagree ⟨p, hp⟩ (by simp [hi₀, hpq]), sub_self]
        have hd : ∀ w, Differentiable ℝ (A.seededSum k ℓ P (gridCoeff (M := M) (P := P) w) p₀ G) :=
          fun w => (A.contDiff_seededSum k ℓ P _ p₀ G).differentiable (by simp)
        have h1 : ‖A.term k ℓ q c z‖ ≤ 4 * η := by
          rw [← hSd]
          exact (norm_sub_le _ _).trans (by linarith [hb'.1, hw.2.1])
        have h2 : ‖A.holo z (fderiv ℝ (A.term k ℓ q c) z)‖ ≤ 6 * η * √k := by
          rw [← hSd, fderiv_fun_sub (hd w' z) (hd w z)]
          have hl : ∀ l l' : Space N →L[ℝ] ℂ, A.holo z (l - l') = A.holo z l - A.holo z l' :=
            fun l l' => by simp only [holo, sub_apply]; ring
          rw [hl]
          exact (norm_sub_le _ _).trans (by linarith [hb'.2, hw.2.2])
        exact hcoeff k ℓ η hk hℓ hsmall h7 q hqX z hzX hzq c h1 h2
      have ha' := (Complex.abs_re_le_norm c.1).trans ((norm_fst_le c).trans h4)
      have hb'' := (Complex.abs_im_le_norm c.1).trans ((norm_fst_le c).trans h4)
      have hc' := (Complex.abs_re_le_norm c.2).trans ((norm_snd_le c).trans h4)
      have hd' := (Complex.abs_im_le_norm c.2).trans ((norm_snd_le c).trans h4)
      simp only [hc, gridValue, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
        at ha' hb'' hc' hd'
      refine Fintype.mem_piFinset.2 fun i => ?_
      rw [Finset.mem_filter, hD]
      refine ⟨Finset.mem_univ _, ?_⟩
      have key : ∀ u v : ℝ, |u / M - v / M| ≤ K₄ * η → |u - v| ≤ K₄ * η * M := fun u v h => by
        rwa [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hM] at h
      fin_cases i
      exacts [key _ _ ha', key _ _ hb'', key _ _ hc', key _ _ hd']
    refine le_trans (card_le_card_of_injOn (t := box) (fun w' => w' i₀) hsub ?_) ?_
    · intro w₁ h₁ w₂ h₂ he
      simp only [coe_filter, mem_setOf_eq] at h₁ h₂
      funext j
      by_cases hj : j = i₀
      · subst hj; exact he
      · rw [h₁.2 j hj, h₂.2 j hj]
    · refine Nat.le_floor ?_
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine (Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _)
        fun i _ => card_close_le (w i₀ i) hD0).trans (le_of_eq ?_)
      simp
  have h4 := card_mul_card_le_of_fibre i₀ bad _ hfib
  set V := Fintype.card ({p // p ∈ P} → Fin 4 → Fin M)
  have h5 : (#(bad) : ℝ) * (M : ℝ) ^ 4 ≤ (2 * D + 1) ^ 4 * V := by
    have h6 : ((#(bad) * Fintype.card (Fin 4 → Fin M) : ℕ) : ℝ) ≤
        ((⌊(2 * D + 1) ^ 4⌋₊ * V : ℕ) : ℝ) := by exact_mod_cast h4
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))
  refine le_of_mul_le_mul_right (h5.trans ?_) (pow_pos hM 4)
  rw [mul_right_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (Nat.cast_nonneg _)
  rw [hD]
  linarith [show 0 ≤ K₄ * (η * M) by positivity]

/-- **Smallness passes to a cell centre.**  If a section with bound `B` and the linear part of its
differential are small at `y`, then both are small at every point of the manifold within
`a / √k` of `y`, once `a B` is small against `η`. -/
theorem exists_isSmallAt_of_near :
    ∃ K, 1 ≤ K ∧ ∀ k B η a : ℝ, 1 ≤ k → 4 / √k ≤ δ → 0 ≤ a → K * B * a ≤ η →
      C * a * (K * B) ^ 2 ≤ η ^ 2 * √k → ∀ q ∈ A.carrier, ∀ S : Space N → ℂ, Differentiable ℝ S →
      IsScaledBound k B (ball q (2 / √k)) (A.gauge k q S) →
      ∀ y ∈ A.carrier, y ∈ ball q (2 / √k) → ∀ z ∈ A.carrier, z ∈ ball q (2 / √k) →
        ‖y - z‖ ≤ a / √k → ‖S y‖ < η → ‖A.holo y (fderiv ℝ S y)‖ ^ 2 < η ^ 2 * k →
          A.IsSmallAt k S η z := by
  obtain ⟨K₃, hK₃, hpsi⟩ := hB.exists_planeDeriv_bounds
  have hC := hB.one_le
  refine ⟨C * K₃, one_le_mul_of_one_le_of_one_le hC hK₃, ?_⟩
  intro k B η a hk hsmall ha hKBa hcell q hq S hS hSB y hy hyb z hzX hzb hyz hv hl
  have hk0 : 0 < k := by linarith
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hSB.norm_le hyb)
  have hη : 0 ≤ η := ((norm_nonneg _).trans_lt hv).le
  set f := A.gauge k q S with hf
  have hnorm : ∀ x, ‖f x‖ = ‖S x‖ := fun x => by simp [f, gauge, Complex.norm_exp]
  have hholo : ∀ x ∈ A.carrier,
      ‖A.holo x (A.planeDeriv k q f x)‖ = ‖A.holo x (fderiv ℝ S x)‖ := fun x hx => by
    rw [hf, A.planeDeriv_gauge k q (hS x)]
    have hF := A.isFrame hx
    simp only [holo, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      A.proj_eq hF.T_left hF.a_left, A.proj_eq hF.T_right hF.a_right]
    rw [mul_left_comm, ← mul_sub, mul_div_assoc, norm_mul, Complex.norm_exp]
    simp
  refine ⟨?_, ?_⟩
  · rw [← hnorm]
    have h1 := hSB.norm_sub_le isOpen_ball (convex_ball _ _) hyb hzb
    have h2 : B * √k * ‖z - y‖ ≤ η := by
      calc B * √k * ‖z - y‖ ≤ B * √k * (a / √k) := by rw [norm_sub_rev]; gcongr
        _ = 1 * B * a := by field_simp
        _ ≤ C * K₃ * B * a := by gcongr; exact one_le_mul_of_one_le_of_one_le hC hK₃
        _ ≤ η := hKBa
    rw [← hnorm] at hv
    linarith [norm_le_norm_sub_add (f z) (f y)]
  · rw [← hholo z hzX]
    obtain ⟨hbd, hlip⟩ := hpsi k B hk hsmall q hq f hSB y hy hyb
    have hlip' := hlip z hzX hzb
    set ψy := A.planeDeriv k q f y
    set ψz := A.planeDeriv k q f z
    have hd : ‖z - y‖ ≤ δ := by
      calc ‖z - y‖ = ‖(z - q) - (y - q)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ 2 / √k + 2 / √k := (norm_sub_le _ _).trans (add_le_add
            (by rw [← dist_eq_norm]; exact (mem_ball.1 hzb).le)
            (by rw [← dist_eq_norm]; exact (mem_ball.1 hyb).le))
        _ ≤ δ := by rw [← add_div]; norm_num; exact hsmall
    have h1 : ‖A.holo z ψy‖ ≤ 2 * η * √k := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      have e1 := hB.holo_sq_le hy hzX hd ψy
      have e2 : ‖A.holo y ψy‖ ^ 2 ≤ η ^ 2 * k := by rw [hholo y hy]; exact hl.le
      have e3 : C * ‖z - y‖ * ‖ψy‖ ^ 2 ≤ η ^ 2 * k :=
        calc C * ‖z - y‖ * ‖ψy‖ ^ 2 ≤ C * (a / √k) * (C * K₃ * B * √k) ^ 2 := by
              rw [norm_sub_rev]
              gcongr
              exact hbd.trans (by gcongr; exact le_mul_of_one_le_left (zero_le_one.trans hK₃) hC)
          _ = C * a * (C * K₃ * B) ^ 2 * √k := by field_simp
          _ ≤ η ^ 2 * √k * √k := mul_le_mul_of_nonneg_right hcell hs.le
          _ = η ^ 2 * k := by rw [mul_assoc, Real.mul_self_sqrt hk0.le]
      rw [mul_pow, mul_pow, Real.sq_sqrt hk0.le]
      linarith [mul_nonneg (sq_nonneg η) hk0.le]
    have h2 : ‖A.holo z ψz - A.holo z ψy‖ ≤ η * √k := by
      have : A.holo z ψz - A.holo z ψy = A.holo z (ψz - ψy) := by
        simp only [holo, sub_apply]; ring
      rw [this]
      refine (hB.norm_holo_le hzX _).trans ?_
      calc C * ‖ψz - ψy‖ ≤ C * (K₃ * B * k * (a / √k)) := by
            rw [norm_sub_rev]; gcongr; exact hlip'.trans (by gcongr)
        _ = C * K₃ * B * a * (k / √k) := by ring
        _ = C * K₃ * B * a * √k := by rw [Real.div_sqrt]
        _ ≤ η * √k := mul_le_mul_of_nonneg_right hKBa hs.le
    linarith [norm_le_norm_sub_add (A.holo z ψz) (A.holo z ψy)]

/-- **The choice.**  With the seed `G` at `p₀`, some coefficients of norm at most two make the
section transverse with margin `η` once `K (ℓ⁸ (1 + G))³ ℓ³ η ≤ 1` and `k` is large. -/
theorem exists_choice :
    ∃ K, 1 ≤ K ∧ ∀ ℓ G η : ℝ, 2 ≤ ℓ → 0 ≤ G → 0 < η →
      K * (ℓ ^ 8 * (1 + G)) ^ 3 * ℓ ^ 3 * η ≤ 1 → ∀ᶠ k in atTop,
      ∀ P : Finset (Space N), ↑P ⊆ A.carrier → (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) →
      (∀ y ∈ A.carrier, ∃ p ∈ P, ‖y - p‖ < 1 / √k) → ∀ p₀ ∈ A.carrier,
      ∃ c : Space N → ℂ × ℂ, (∀ p, ‖c p‖ ≤ 2) ∧ ∀ y ∈ A.carrier,
        η ≤ ‖A.seededSum k ℓ P c p₀ G y‖ ∨
          η ^ 2 * k ≤ ‖A.holo y (fderiv ℝ (A.seededSum k ℓ P c p₀ G) y)‖ ^ 2 := by
  classical
  obtain ⟨KB, hKB, hbound⟩ := hB.exists_isScaledBound_seededSum
  obtain ⟨Kp, hKp, hprob⟩ := hB.exists_card_small_le
  obtain ⟨Ka, hKa, hnearS⟩ := hB.exists_isSmallAt_of_near
  have hC := hB.one_le
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  set KP := (51 * C ^ 4 * (Ka * KB)) ^ 3 * Kp ^ 4 with hKP
  have hC4 : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ hC
  have hKP1 : 1 ≤ KP := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (hC4.trans (le_mul_of_one_le_left (zero_le_one.trans hC4) (by norm_num)))
      (one_le_mul_of_one_le_of_one_le hKa hKB))) (one_le_pow₀ hKp)
  have hK1 : 1 ≤ 4 * KP * (882 * C ^ 4) ^ 3 :=
    one_le_mul_of_one_le_of_one_le
        (hKP1.trans (le_mul_of_one_le_left (zero_le_one.trans hKP1) (by norm_num))) (one_le_pow₀
        (hC4.trans (le_mul_of_one_le_left (zero_le_one.trans hC4) (by norm_num))))
  refine ⟨4 * KP * (882 * C ^ 4) ^ 3, hK1, fun ℓ G η hℓ hG hη hsmallη => ?_⟩
  set X := ℓ ^ 8 * (1 + G) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two.trans hℓ))
      (le_add_of_nonneg_right hG)
  have hB1 : 1 ≤ KB * X := one_le_mul_of_one_le_of_one_le hKB hX1
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hX1)) (one_le_pow₀ (one_le_two.trans hℓ))))
        hsmallη
  set a := η / (Ka * (KB * X)) with hadef
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).2
    (hη1.trans (one_le_mul_of_one_le_of_one_le hKa hB1))
  have hKBa : Ka * (KB * X) * a ≤ η := by
    rw [hadef, mul_div_cancel₀ _ (ne_of_gt (by positivity))]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_sqrt_atTop.eventually_ge_atTop (12 * ℓ / δ + 4 * C ^ 7 +
      C * a * (Ka * (KB * X)) ^ 2 / η ^ 2))] with k hk hk'
  intro P hP hsep hcov p₀ hp₀
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hδ := hB.pos
  have p1 : 0 ≤ 12 * ℓ / δ := by positivity
  have p2 : 0 ≤ C * a * (Ka * (KB * X)) ^ 2 / η ^ 2 := by positivity
  have p3 : 0 ≤ C ^ 7 := by positivity
  have hsmall : 12 * ℓ / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hδ]; linarith
  have hsmall4 : 4 * ℓ / √k ≤ δ :=
    le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_two.trans hℓ)) hs.le) hsmall
  have h7 : 3 * C ^ 7 * (1 / √k) ≤ 3 / 4 := by
    rw [mul_one_div, div_le_iff₀ hs]; linarith
  have hcell : C * a * (Ka * (KB * X)) ^ 2 ≤ η ^ 2 * √k := by
    rw [← div_le_iff₀' (by positivity)]; linarith
  set M := ⌈1 / η⌉₊ with hM
  have hMη : 1 ≤ (M : ℝ) * η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have : Nonempty (Fin M) := ⟨⟨0, Nat.ceil_pos.2 (by positivity)⟩⟩
  have hR : 1 / √k ≤ δ / 2 := by
    have h : 2 * (1 / √k) ≤ 12 * ℓ / √k := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith
  have hcells : ∀ q ∈ P, ∃ s : Finset (Space N), (∀ z ∈ s, z ∈ A.carrier ∧ ‖z - q‖ ≤ 1 / √k) ∧
      (#(s) : ℝ) ≤ (48 * C ^ 4 * (1 / √k) / (a / √k) + 3) ^ 3 ∧
      ∀ y ∈ A.carrier, ‖y - q‖ ≤ 1 / √k → ∃ z ∈ s, ‖y - z‖ ≤ a / √k := fun q hq =>
    hB.exists_cover (hP hq) (by positivity) (by positivity) hR
  choose! cells hcells₁ hcells₂ hcells₃ using hcells
  let sec : ({p // p ∈ P} → Fin 4 → Fin M) → Space N → ℂ := fun w =>
    A.seededSum k ℓ P (gridCoeff w) p₀ G
  let Γ : Space N → Finset {p // p ∈ P} := fun q => {i | ‖(i : Space N) - q‖ ≤ 3 * ℓ / √k}
  let Ev : Space N → Finset ({p // p ∈ P} → Fin 4 → Fin M) := fun q =>
    {w | q ∈ P ∧ ∃ z ∈ cells q, A.IsSmallAt k (sec w) η z}
  have hnear : ∀ q z : Space N, ‖z - q‖ ≤ 1 / √k → z ∈ ball q (2 / √k) := fun q z h => by
    rw [mem_ball, dist_eq_norm]
    exact h.trans_lt (div_lt_div_of_pos_right one_lt_two hs)
  have hdep : ∀ q w w', (∀ i ∈ Γ q, w i = w' i) → w ∈ Ev q → w' ∈ Ev q := by
    intro q w w' heq hw
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨hq, z, hz, hb⟩ := hw
    refine ⟨hq, z, hz, ?_⟩
    have hzb := hnear q z (hcells₁ q hq z hz).2
    refine hb.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) fun x hx => ?_)
    simp only [sec, seededSum]
    rw [A.sumTerms_eqOn hk0 hℓ P _ q hx, A.sumTerms_eqOn hk0 hℓ P (gridCoeff w') q hx]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpP, hpq⟩ := Finset.mem_filter.1 hp
    simp only [gridCoeff, dif_pos hpP]
    rw [heq ⟨p, hpP⟩ (by simp [Γ, hpq])]
  have hbad : ∀ q ∈ P, (#(Ev q) : ℝ) ≤
      KP * X ^ 3 * η * Fintype.card ({p // p ∈ P} → Fin 4 → Fin M) := by
    intro q hq
    set V := Fintype.card ({p // p ∈ P} → Fin 4 → Fin M) with hV
    have hsub : Ev q ⊆ (cells q).biUnion fun z => {w | A.IsSmallAt k (sec w) η z} := fun w hw => by
      simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨-, z, hz, hb⟩ := hw
      exact Finset.mem_biUnion.2 ⟨z, hz, by simp [hb]⟩
    have hone : ∀ z ∈ cells q, (#{w | A.IsSmallAt k (sec w) η z} : ℝ) ≤ (Kp * η) ^ 4 * V :=
      fun z hz => by
        have := hprob k ℓ G η hk hℓ hsmall4 h7 hη M hMη P p₀ q hq (hP hq) z
          (hcells₁ q hq z hz).1 (hcells₁ q hq z hz).2
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    have hcnt : (#(cells q) : ℝ) ≤ (51 * C ^ 4 / a) ^ 3 := by
      refine (hcells₂ q hq).trans (pow_le_pow_left₀ (by positivity) ?_ 3)
      rw [show 48 * C ^ 4 * (1 / √k) / (a / √k) = 48 * C ^ 4 / a by field_simp]
      have : 3 ≤ 3 * C ^ 4 / a := by
        rw [le_div_iff₀ ha]
        exact mul_le_mul_of_nonneg_left (ha1.trans hC4) (by norm_num)
      have : 51 * C ^ 4 / a = 48 * C ^ 4 / a + 3 * C ^ 4 / a := by ring
      linarith
    calc (#(Ev q) : ℝ) ≤ ∑ z ∈ cells q, (#{w | A.IsSmallAt k (sec w) η z} : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ z ∈ cells q, (Kp * η) ^ 4 * (V : ℝ) := Finset.sum_le_sum hone
      _ = #(cells q) * ((Kp * η) ^ 4 * V) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (51 * C ^ 4 / a) ^ 3 * ((Kp * η) ^ 4 * V) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = _ := by
          rw [hKP, hadef]
          field_simp
  have hdeg : ∀ q ∈ P, #{r ∈ P | ¬Disjoint (Γ q) (Γ r)} ≤ ⌊(882 * C ^ 4 * ℓ) ^ 3⌋₊ := by
    intro q hq
    refine Nat.le_floor ?_
    have h1 : {r ∈ P | ¬Disjoint (Γ q) (Γ r)} ⊆ {r ∈ P | ‖r - q‖ ≤ 6 * ℓ / √k} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.not_disjoint_iff, Γ, Finset.mem_univ, true_and] at hr ⊢
      obtain ⟨hrP, i, hiq, hir⟩ := hr
      refine ⟨hrP, ?_⟩
      calc ‖r - q‖ = ‖((i : Space N) - q) - ((i : Space N) - r)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ 3 * ℓ / √k + 3 * ℓ / √k := (norm_sub_le _ _).trans (add_le_add hiq hir)
        _ = 6 * ℓ / √k := by ring
    refine (Nat.cast_le.2 (Finset.card_le_card h1)).trans ((hB.card_filter_le (m := 6)
        hk0 (one_le_two.trans hℓ)
      (by norm_num) ?_ hP hsep (hP hq)).trans (le_of_eq (by ring)))
    have : 12 * ℓ / √k = 2 * (6 * ℓ / √k) := by ring
    linarith
  have h4 : 4 * (KP * X ^ 3 * η) * (882 * C ^ 4 * ℓ) ^ 3 ≤ 1 :=
    le_trans (le_of_eq (by ring)) hsmallη
  have hD1 : (1 : ℝ) ≤ (882 * C ^ 4 * ℓ) ^ 3 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_two.trans hℓ))
  obtain ⟨w, hw⟩ := exists_forall_notMem Γ Ev hdep P hbad hdeg
    (le_trans (le_mul_of_one_le_right (by positivity) hD1) h4)
    (le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)) h4)
  refine ⟨gridCoeff w, norm_gridCoeff_le w, fun y hy => ?_⟩
  by_contra! hsm
  obtain ⟨q, hq, hyq⟩ := hcov y hy
  obtain ⟨z, hz, hyz⟩ := hcells₃ q hq y hy hyq.le
  obtain ⟨hzX, hzq⟩ := hcells₁ q hq z hz
  apply hw q hq
  simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hq, z, hz, hnearS k (KB * X) η a hk ?_ ha.le hKBa hcell q (hP hq) _
    ((A.contDiff_seededSum k ℓ P _ p₀ G).differentiable (by simp))
    (hbound k ℓ G hk hℓ hG hsmall P hP hsep _ (norm_gridCoeff_le w) p₀ hp₀ q (hP hq))
    y hy (hnear q y hyq.le) z hzX (hnear q z hzq) hyz hsm.1 hsm.2⟩
  exact le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall

end Ambient.Bounds

end ContactOpenBook
