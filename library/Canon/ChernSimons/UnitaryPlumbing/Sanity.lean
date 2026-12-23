/-
Tests for the surgery formula for the U(N) invariant of a plumbed 3-manifold.
-/
import Canon.ChernSimons.UnitaryMatrixModel
import Canon.ChernSimons.UnitaryPlumbing
import Canon.GPPV.BlowUp
import Canon.Lemmas.ComplementaryLemmas.SurgeryChain
import Canon.Lemmas.ChernSimons.PairProduct
import Canon.Lemmas.ChernSimons.UnitaryCategory.Existence
import Canon.Lemmas.ChernSimons.UnitaryCategory.PlumbingInvariant
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Acyclic
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.BlowUp
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Normalisation
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Unitary
import Mathlib.Tactic

/-!
# Tests of the U(N) surgery formula

* The modular `S`-matrix: the formula of the source, symmetry, unitarity, the entry `S₀₀`.
* The colours: one for each class of regular weights, their number, their positive quantum
  dimensions, and their degree, the braiding with the fermion `1^N ⊗ k`.
* The Kirby colour: sublinks that are not characteristic give `0`, the unknots of framing `±1` see
  one part of it, and the invariants of the spin structures add up.
* The fermion cancels, which leaves the sum over the fundamental chamber.
* The invariant is `1` on the 3-sphere, does not change under blow-ups, is multiplicative, and tells
  the two spin structures of a lens space apart.
* Times `S₀₀` it is the partition function by the formula of the source.
* The colours are the simple objects of a modular category, the Kirby sum is its evaluation of the
  plumbing link, and the value is its invariant of the plumbed manifold: at even `k`, of the spin
  structure.
* Surgery chains and the star graphs of the Poincaré sphere, with central weights `0` and `-1`.
-/

namespace ChernSimons

open Finset Matrix FurtherTheory.UnitaryPlumbing
open scoped Real

/-! ### The modular `S`-matrix -/

/-- The `S`-matrix is symmetric. -/
theorem unitarySMatrix_comm (N k : ℕ) (a b : Fin N → ℝ) :
    unitarySMatrix N k a b = unitarySMatrix N k b a := unitarySMatrix_symm N k a b

/-- `S_{ρρ}` is the entry `S₀₀`, the partition function of the 3-sphere without its phase. -/
theorem unitarySMatrix_vacuum (N k : ℕ) :
    unitarySMatrix N k (weylVector N) (weylVector N) = (unitaryVacuumEntry N k : ℂ) ∧
      unitarySMatrix N k (weylVector N) (weylVector N) =
        (‖unitaryPartitionFunctionS3 N k‖ : ℂ) := by
  refine ⟨vacuum_eq_unitaryVacuumEntry N k, ?_⟩
  rw [vacuum_eq_unitaryVacuumEntry, norm_unitaryPartitionFunctionS3, unitaryVacuumEntry]

/-- `U(2)` at level `0` is trivial. -/
theorem unitarySMatrix_two_zero : unitarySMatrix 2 0 (weylVector 2) (weylVector 2) = 1 := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  rw [(unitarySMatrix_vacuum 2 0).1, unitaryVacuumEntry]
  norm_num [h0, h1, Real.rpow_neg_one]

/-- The semion: the entry of the two non-trivial colours of `U(1)` at level `1` is `-1/√2`. -/
theorem unitarySMatrix_one_one :
    unitarySMatrix 1 1 ![1] ![1] = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  norm_num [unitarySMatrix, Matrix.det_unique]
  rw [show -(2 * (π : ℂ) * Complex.I) / 2 = -((π : ℂ) * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- The `S`-matrix is the alternating sum over the Weyl group, here `S_N`, in orthonormal
coordinates. -/
theorem unitarySMatrix_weyl_sum (N k : ℕ) (a b : Fin N → ℝ) :
    unitarySMatrix N k a b = Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^
        N *
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (-(2 * π * Complex.I * ∑ i, (a i : ℂ) * (b (σ i) : ℂ)) / ((k + N : ℕ) : ℂ)) :=
            by
  rw [unitarySMatrix, ← Matrix.det_transpose, Matrix.det_apply']
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- The `S`-matrix at `(p, q; r, s) = (0, 1; -1, 0)` is the Weyl sum of the exponentials
`exp (iπ/(l q) (p a² - 2 a · w(b) + s b²))`. -/
theorem unitarySMatrix_page_formula (N k : ℕ) (a b : Fin N → ℝ) :
    unitarySMatrix N k a b = Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^
        N *
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (π * Complex.I / (((k + N : ℕ) : ℂ) * 1) * (0 * ∑ i, (a i : ℂ) ^ 2 -
          2 * ∑ i, (a i : ℂ) * (b (σ i) : ℂ) + 0 * ∑ i, (b i : ℂ) ^ 2)) := by
  rw [unitarySMatrix_weyl_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  ring

/-- The entries with the vacuum do not vanish on the chamber, so the surgery formula divides by
nothing zero. -/
theorem unitarySMatrix_vacuum_ne_zero (N k : ℕ) (hl : 0 < k + N) (e : ℤ) {a : Fin N → ℝ}
    (ha : a ∈ unitaryChamber N k e) : unitarySMatrix N k (weylVector N) a ≠ 0 :=
  vacuum_entry_ne_zero_of_mem hl ha

/-- The `S`-matrix is unitary on the weights of a chamber. -/
theorem unitarySMatrix_unitary (N k : ℕ) (hl : 0 < k + N) (e e' : ℤ) {a b : Fin N → ℝ}
    (ha : a ∈ unitaryChamber N k e) (hb : b ∈ unitaryChamber N k e) :
    ∑ᶠ x ∈ unitaryChamber N k e', unitarySMatrix N k a x *
      (starRingEnd ℂ) (unitarySMatrix N k b x) = if a = b then 1 else 0 := by
  rw [unitaryChamber_eq_image] at ha hb
  obtain ⟨m, hm, rfl⟩ := ha
  obtain ⟨m', hm', rfl⟩ := hb
  have hz : ∀ i j, residueColour (chamberParity N e) m i - residueColour (chamberParity N e) m' j =
      (((m i : ℕ) : ℤ) - ((m' j : ℕ) : ℤ) : ℤ) := fun i j => by
    simp only [residueColour]
    push_cast
    ring
  have hdvd : ∀ i j, m i ≠ m' j → ¬ ((k + N : ℕ) : ℤ) ∣ ((m i : ℕ) : ℤ) - ((m' j : ℕ) : ℤ) :=
    fun i j hij h => hij (Fin.ext (by
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
      omega))
  by_cases hmm : m = m'
  · subst hmm
    rw [if_pos rfl]
    exact sum_unitarySMatrix_conj_self hl e' fun i j hij =>
      ⟨_, hz i j, hdvd i j fun h => hij (hm.injective h)⟩
  · rw [if_neg fun h => hmm (residueColour_injective _ h), sum_unitarySMatrix_conj hl]
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, m i ≠ m' j := by
      by_contra h
      push Not at h
      refine hmm ((StrictMono.range_inj hm hm').1 (Set.eq_of_subset_of_ncard_le ?_ ?_))
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := h i
        exact ⟨j, hj.symm⟩
      · rw [Set.ncard_range_of_injective hm.injective,
          Set.ncard_range_of_injective hm'.injective]
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h := fourier_sum_eq_zero (d := chamberParity N e') hl (hz i j) (hdvd i j (hi j))
    push_cast at h ⊢
    rw [Matrix.of_apply, h, mul_zero]

/-! ### The vacuum, the twist and the chamber -/

/-- The vacuum of `U(2)` has half-integral exponents. -/
theorem weylVector_two : weylVector 2 = ![-1 / 2, 1 / 2] := by
  funext i; fin_cases i <;> norm_num [weylVector]

/-- The sum of the squares of the exponents `ρ_i`. -/
theorem sum_weylVector_sq (N : ℕ) :
    ∑ i, weylVector N i ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := sum_weylVector_sq_eq N

/-- The exponents `ρ_i` are centred. -/
theorem sum_weylVector (N : ℕ) : ∑ i, weylVector N i = 0 := by
  have h := Equiv.sum_comp Fin.revPerm (weylVector N)
  have hneg : ∀ i, weylVector N (Fin.revPerm i) = -weylVector N i := fun i => by
    have hi : ((Fin.rev i : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℕ) := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Fin.revPerm_apply, weylVector, weylVector, hi]
    ring
  simp only [hneg, sum_neg_distrib] at h
  linarith

/-- The spin `1/8` of the shifted colour of `U(1)` at level `0`. -/
theorem unitaryTwist_half :
    unitaryTwist 1 0 ![1 / 2] = Complex.exp ((π : ℂ) * Complex.I / 4) := by
  norm_num [unitaryTwist, weylVector]
  ring_nf

/-- The chamber of `U(1)` at level `k`: the charges `0, …, k`. -/
theorem unitaryChamber_one (k : ℕ) :
    unitaryChamber 1 k 0 = Set.range fun m : Fin (k + 1) => fun _ : Fin 1 => ((m : ℕ) : ℝ) := by
  rw [unitaryChamber_eq_image]
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  have h0 : chamberParity 1 0 = 0 := by decide
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m 0, funext fun i => by simp [residueColour, h0, Subsingleton.elim i 0]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨fun _ => m, fun i j h => absurd h (by omega), funext fun i => ?_⟩
    simp [residueColour, h0]

/-- The chamber has one weight for each regular orbit of the Weyl group on the translate of
`ρ + ℤ^N`, mod `l`. -/
theorem existsUnique_unitaryChamber (N k : ℕ) (e : ℤ) (hl : 0 < k + N) (b : Fin N → ℝ)
    (hb : ∀ i, ∃ n : ℤ, b i = weylVector N i + (e : ℝ) / 2 + n)
    (hreg : ∀ i j, i ≠ j → ∀ n : ℤ, b i - b j ≠ n * ((k + N : ℕ) : ℝ)) :
    ∃! a, a ∈ unitaryChamber N k e ∧
      ∃ σ : Equiv.Perm (Fin N), ∀ i, ∃ n : ℤ, a i = b (σ i) + n * ((k + N : ℕ) : ℝ) := by
  set l := k + N with hldef
  set d := chamberParity N e with hd
  have hz : ∀ i, ∃ z : ℤ, b i = z + (d : ℝ) / 2 := fun i => by
    obtain ⟨n, hn⟩ := hb i
    obtain ⟨t, ht⟩ : ∃ t, (N : ℤ) - 1 + e = d + 2 * t :=
      ⟨((N : ℤ) - 1 + e) / 2, by rw [hd, chamberParity]; omega⟩
    refine ⟨(i : ℤ) - ((N : ℤ) - 1) + t + n, ?_⟩
    have ht' := congrArg (fun x : ℤ => (x : ℝ)) ht
    push_cast at ht'
    simp only [hn, weylVector]
    push_cast
    linarith
  choose z hz using hz
  have hl' : (l : ℤ) ≠ 0 := by omega
  let r : Fin N → Fin l := fun i => ⟨(z i % (l : ℤ)).toNat, by
    have := Int.emod_lt_of_pos (z i) (show (0 : ℤ) < l by omega)
    omega⟩
  have hr : ∀ i, ((r i : ℕ) : ℤ) = z i % (l : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hl')
  have hrinj : Function.Injective r := fun i j hij => by
    by_contra hne
    refine hreg i j hne (z i / l - z j / l) ?_
    have h := hr i
    rw [hij, hr j] at h
    have h1 : z i - z j = (z i / l - z j / l) * (l : ℤ) := by
      rw [Int.emod_def, Int.emod_def] at h
      linear_combination -h
    have h2 := congrArg (fun x : ℤ => (x : ℝ)) h1
    push_cast at h2 ⊢
    rw [hz i, hz j]
    linarith
  refine ⟨residueColour d (r ∘ Tuple.sort r), ⟨?_, Tuple.sort r, fun i => ?_⟩, ?_⟩
  · rw [unitaryChamber_eq_image]
    exact ⟨_, (Tuple.monotone_sort r).strictMono_of_injective
      (hrinj.comp (Tuple.sort r).injective), rfl⟩
  · refine ⟨-(z (Tuple.sort r i) / l), ?_⟩
    have h := congrArg (fun x : ℤ => (x : ℝ)) (hr (Tuple.sort r i))
    rw [Int.emod_def] at h
    push_cast at h
    simp only [residueColour, Function.comp_apply, hz]
    push_cast
    linarith
  · rintro a ⟨ha, σ, hσ⟩
    rw [unitaryChamber_eq_image] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    have hmr : m = r ∘ σ := by
      funext i
      obtain ⟨n, hn⟩ := hσ i
      rw [residueColour, hz, ← hd] at hn
      have h : ((m i : ℕ) : ℤ) = z (σ i) + n * (l : ℤ) := by
        exact_mod_cast (by linarith : ((m i : ℕ) : ℝ) = (z (σ i) : ℝ) + n * (l : ℝ))
      apply Fin.ext
      have h' := hr (σ i)
      rw [show z (σ i) = ((m i : ℕ) : ℤ) + -n * (l : ℤ) by linear_combination -h,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega)
        (by exact_mod_cast (m i).isLt)] at h'
      exact_mod_cast h'.symm
    have hs := (Tuple.monotone_sort r).strictMono_of_injective
      (hrinj.comp (Tuple.sort r).injective)
    congr 1
    refine (StrictMono.range_inj hm hs).1 ?_
    rw [hmr]
    simp [Set.range_comp]

/-- The translation only matters mod `2`. -/
theorem unitaryChamber_congr (N k : ℕ) {e e' : ℤ} (h : e ≡ e' [ZMOD 2]) :
    unitaryChamber N k e = unitaryChamber N k e' := by
  rw [unitaryChamber_eq_image, unitaryChamber_eq_image,
    show chamberParity N e = chamberParity N e' from h.add_left _]

/-- At `c = 0` the colours are the weights `ρ + Λ`, `Λ` integral, in the chamber. -/
theorem mem_unitaryChamber_zero (N k : ℕ) (a : Fin N → ℝ) :
    a ∈ unitaryChamber N k 0 ↔ StrictMono a ∧ ∀ i, 0 ≤ a i ∧ a i < ((k + N : ℕ) : ℝ) ∧
      ∃ n : ℤ, a i - weylVector N i = n := by
  simp [unitaryChamber, sub_eq_iff_eq_add']

/-! ### Coloured plumbing links -/

/-- The graph with two joined vertices of weights `w₀`, `w₁`, a Hopf link. -/
def twoPoints (w₀ w₁ : ℤ) : Plumbing.Graph 2 := ⟨⊤, ![w₀, w₁]⟩

theorem degree_twoPoints (w₀ w₁ : ℤ) (v : Fin 2) : (twoPoints w₀ w₁).degree v = 1 := by
  rw [Plumbing.Graph.degree, Set.ncard_eq_one]
  refine ⟨1 - v, ?_⟩
  ext u; fin_cases v <;> fin_cases u <;> simp [twoPoints]

/-- The vacuum has quantum dimension `1` and no twist. -/
theorem unitaryDimension_vacuum (N k : ℕ) (hl : 0 < k + N) :
    unitaryDimension N k (weylVector N) = 1 ∧ unitaryTwist N k (weylVector N) = 1 :=
  ⟨div_self (vacuum_ne_zero hl), by simp [unitaryTwist]⟩

/-- Weyl's formula for the quantum dimensions, real numbers. -/
theorem unitaryDimension_eq_prod (N k : ℕ) (hl : 0 < k + N) (a : Fin N → ℝ) :
    unitaryDimension N k a = ((∏ i, ∏ j ∈ Ioi i, Real.sin (π * (a j - a i) / ((k + N : ℕ) : ℝ)) /
      Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have hl' : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 hl
  have hpow := (Real.rpow_pos_of_pos hl' (-(N : ℝ) / 2)).ne'
  rw [unitaryDimension, vacuum_entry_eq_prod, vacuum_entry_eq_prod, ← Complex.ofReal_div,
    mul_div_mul_left _ _ hpow, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_div_mul_left _ _ two_ne_zero, weylVector, weylVector, sub_sub_sub_cancel_right]

/-- `U(2)` at level `2` has a colour of quantum dimension `√2`. -/
theorem unitaryDimension_two_two : unitaryDimension 2 2 ![1 / 2, 5 / 2] = (Real.sqrt 2 : ℂ) := by
  have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [unitaryDimension_eq_prod 2 2 (by norm_num)]
  norm_num [h0, h1]
  rw [show (π : ℂ) * 2 / 4 = π / 2 by ring, Complex.sin_pi_div_two]
  have h2' : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast h2
  have h3' : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast h3
  field_simp
  linear_combination -h2'

/-- On a split union of unknots the value is the product of the quantum dimensions and of the
twists of the framings. -/
theorem unitaryLinkValue_unlink (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : ∀ u v, ¬ Γ.graph.Adj u v) (α : Fin s → Fin N → ℝ) :
    unitaryLinkValue N k Γ α =
      ∏ v, unitaryDimension N k (α v) * unitaryTwist N k (α v) ^ Γ.weight v := by
  classical
  have hd : ∀ v, Γ.degree v = 0 := fun v => by
    simp [Plumbing.Graph.degree, SimpleGraph.neighborSet, hΓ]
  rw [unitaryLinkValue, Finset.filter_false_of_mem fun e _ h => hΓ _ _ h.2, prod_empty, mul_one]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hd, Nat.cast_zero, sub_zero, zpow_one]

/-- A Hopf link: the normalised entry of the `S`-matrix and the twists of the framings. -/
theorem unitaryLinkValue_hopf (N k : ℕ) (w₀ w₁ : ℤ) (α : Fin 2 → Fin N → ℝ) :
    unitaryLinkValue N k (twoPoints w₀ w₁) α =
      unitaryTwist N k (α 0) ^ w₀ * unitaryTwist N k (α 1) ^ w₁ *
        (unitarySMatrix N k (α 0) (α 1) / unitarySMatrix N k (weylVector N) (weylVector N)) := by
  classical
  have he : (univ.filter fun e : Fin 2 × Fin 2 =>
      e.1 < e.2 ∧ (twoPoints w₀ w₁).graph.Adj e.1 e.2) = {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [twoPoints]
  rw [unitaryLinkValue, he, prod_singleton, Fin.prod_univ_two, degree_twoPoints, degree_twoPoints,
    Nat.cast_one, sub_self, zpow_zero, zpow_zero, one_mul, one_mul]
  rfl

/-- The degrees of a star: `n` in the middle and `1` outside. -/
theorem degree_star {n : ℕ} (Γ : Plumbing.Graph (n + 1))
    (hstar : ∀ u v, Γ.graph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0)) :
    Γ.degree 0 = n ∧ ∀ j : Fin n, Γ.degree j.succ = 1 := by
  constructor
  · have : Γ.graph.neighborSet 0 = Set.range (Fin.succ : Fin n → Fin (n + 1)) := by
      ext v
      simp [SimpleGraph.mem_neighborSet, hstar, Fin.range_succ, eq_comm]
    rw [Plumbing.Graph.degree, this, Set.ncard_range_of_injective (Fin.succ_injective n)]
    simp
  · intro j
    rw [Plumbing.Graph.degree, Set.ncard_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp [SimpleGraph.mem_neighborSet, hstar, Fin.succ_ne_zero, eq_comm]
    rintro rfl
    exact (Fin.succ_ne_zero j).symm

open Classical in
/-- The edges of a star. -/
theorem edges_star {n : ℕ} (Γ : Plumbing.Graph (n + 1))
    (hstar : ∀ u v, Γ.graph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0)) :
    (univ.filter fun e : Fin (n + 1) × Fin (n + 1) => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2) =
      univ.image fun j : Fin n => ((0 : Fin (n + 1)), j.succ) := by
  ext ⟨u, v⟩
  simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, hstar]
  constructor
  · rintro ⟨hlt, -, rfl | rfl⟩
    · exact ⟨v.pred (Fin.pos_iff_ne_zero.1 hlt), rfl, Fin.succ_pred _ _⟩
    · exact absurd hlt (Fin.not_lt_zero _)
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨Fin.succ_pos j, (Fin.succ_ne_zero j).symm, Or.inl rfl⟩

/-- On a star, `n` unframed meridians of an unframed unknot, `S_{ρρ}` times the value is the
source's `∏ S_{β α_j} / S_{ρβ}^(n - 1)`. -/
theorem unitaryLinkValue_star (N k n : ℕ) (hl : 0 < k + N) (Γ : Plumbing.Graph (n + 1))
    (hstar : ∀ u v, Γ.graph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0)) (hw : ∀ v, Γ.weight v = 0)
    (α : Fin (n + 1) → Fin N → ℝ) :
    unitarySMatrix N k (weylVector N) (weylVector N) * unitaryLinkValue N k Γ α =
      (∏ j : Fin n, unitarySMatrix N k (α 0) (α j.succ)) /
        unitarySMatrix N k (weylVector N) (α 0) ^ ((n : ℤ) - 1) := by
  classical
  have hS0 := vacuum_ne_zero hl
  have hinj : Function.Injective fun j : Fin n => ((0 : Fin (n + 1)), j.succ) :=
    fun i j h => Fin.succ_injective n (Prod.ext_iff.1 h).2
  obtain ⟨hd0, hd⟩ := degree_star Γ hstar
  rw [unitaryLinkValue, edges_star Γ hstar, Finset.prod_image fun i _ j _ h => hinj h]
  simp only [Fin.prod_univ_succ, hd0, hd, hw, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, unitaryDimension, div_zpow, zpow_zero, mul_one]
  norm_num
  rw [show (1 : ℤ) - (n : ℤ) = -((n : ℤ) - 1) by ring, _root_.zpow_neg, _root_.zpow_neg,
    zpow_sub_one₀ hS0, zpow_natCast]
  field_simp

/-! ### The colours -/

/-- **The colours are the classes of regular weights** under permutations and translations by `l`,
for even `k` an even number of them. -/
theorem existsUnique_unitaryColours (N k : ℕ) (hN : 0 < N) (s : ℤ) (b : Fin N → ℝ)
    (hb : ∀ i, ∃ n : ℤ, b i = weylVector N i + ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n)
    (hreg : ∀ i j, i ≠ j → ∀ n : ℤ, b i - b j ≠ n * ((k + N : ℕ) : ℝ)) :
    ∃! a, a ∈ unitaryColours N k s ∧ ∃ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ),
      (∀ i, a i = b (σ i) + m i * ((k + N : ℕ) : ℝ)) ∧ (Even k → Even (∑ i, m i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set l : ℝ := ((k + (n + 1) : ℕ) : ℝ) with hl
  have hl0 : l ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : ∀ {a : Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin (n + 1))} {m : Fin (n + 1) → ℤ},
      (∀ i, a i = b (σ i) + m i * l) → ∑ i, a i = ∑ i, b i + (∑ i, m i : ℤ) * l := by
    intro a σ m h
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, Equiv.sum_comp σ b, ← sum_mul]
    push_cast
    rfl
  obtain ⟨a₀, ⟨ha₀, σ₀, hσ₀⟩, huniq⟩ :=
    existsUnique_unitaryChamber (n + 1) k (((k : ℤ) + 1) * s) (by omega) b hb hreg
  choose m₀ hm₀ using hσ₀
  simp only [← hl] at hm₀ huniq
  have hw₀ := (mem_chamber_iff.1 ha₀).1
  obtain ⟨j, hj⟩ : ∃ j : Fin (orbitCard k), Even k →
      Even (∑ i, m₀ i + ((j : ℕ) - ⌊(∑ i, a₀ i) / l⌋)) := by
    rcases em (Even k) with hk | hk
    · have h2 : orbitCard k = 2 := if_pos hk
      rcases Int.even_or_odd (∑ i, m₀ i - ⌊(∑ i, a₀ i) / l⌋) with h | h
      · exact ⟨⟨0, by omega⟩, fun _ => by simpa [sub_eq_add_neg] using h⟩
      · refine ⟨⟨1, by omega⟩, fun _ => ?_⟩
        have := h.add_one
        rwa [show ∑ i, m₀ i + (((⟨1, by omega⟩ : Fin (orbitCard k)) : ℕ) - ⌊(∑ i, a₀ i) / l⌋) =
          ∑ i, m₀ i - ⌊(∑ i, a₀ i) / l⌋ + 1 by simp only [Nat.cast_one]; ring]
    · exact ⟨⟨0, by simp [orbitCard, hk]⟩, fun h => absurd h hk⟩
  refine existsUnique_of_exists_of_unique ⟨orbitColour n k a₀ (j : ℕ),
    (bijOn_orbitColour s).mapsTo (x := (a₀, j)) ⟨ha₀, Set.mem_univ _⟩, ?_⟩
    fun a a' ⟨ha, σ, m, hm, hp⟩ ⟨ha', σ', m', hm', hp'⟩ => ?_
  · obtain ⟨σ, m, hm⟩ := exists_zpow_flow_eq l a₀ ((j : ℕ) - ⌊(∑ i, a₀ i) / l⌋)
    have h : ∀ i, orbitColour n k a₀ (j : ℕ) i =
        b (σ₀ (σ i)) + (m₀ (σ i) + m i : ℤ) * l := fun i => by
      rw [orbitColour, ← hl, hm, hm₀]
      push_cast
      ring
    refine ⟨σ.trans σ₀, fun i => m₀ (σ i) + m i, h, fun hk => ?_⟩
    have h1 := hsum (σ := σ.trans σ₀) h
    rw [orbitColour, ← hl, sum_zpow_flow] at h1
    have h2 : ((∑ i, (m₀ (σ i) + m i) : ℤ) : ℝ) =
        (∑ i, m₀ i + ((j : ℕ) - ⌊(∑ i, a₀ i) / l⌋) : ℤ) := by
      refine mul_right_cancel₀ hl0 ?_
      rw [Int.cast_add, add_mul]
      linarith [hsum hm₀]
    rw [Int.cast_injective h2]
    exact hj hk
  · have hz : ∀ {a : Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin (n + 1))} {m : Fin (n + 1) → ℤ},
        a ∈ unitaryColours (n + 1) k s → (∀ i, a i = b (σ i) + m i * l) →
        ∃ z : ℤ, (flow n l ^ z) a = a₀ := fun {a σ m} ha hm => by
      obtain ⟨z, hz⟩ := exists_zpow_flow_mem_chamber (mem_unitaryColours.1 ha).1
      obtain ⟨τ, y, hy⟩ := exists_zpow_flow_eq l a z
      refine ⟨z, huniq _ ⟨hz, τ.trans σ, fun i => ⟨m (τ i) + y i, ?_⟩⟩⟩
      rw [hy, hm, Equiv.trans_apply]
      push_cast
      ring
    obtain ⟨z, hz₀⟩ := hz ha hm
    obtain ⟨z', hz₀'⟩ := hz ha' hm'
    have haa : a' = (flow n l ^ (z - z')) a := by
      rw [sub_eq_neg_add, _root_.zpow_add, Equiv.Perm.mul_apply, hz₀, ← hz₀',
        ← Equiv.Perm.mul_apply, ← _root_.zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    have hzm : z - z' = ∑ i, m' i - ∑ i, m i := by
      have h := sum_zpow_flow l a (z - z')
      rw [← haa, hsum hm, hsum hm'] at h
      have h' : ((z - z' : ℤ) : ℝ) = (∑ i, m' i - ∑ i, m i : ℤ) := by
        refine mul_right_cancel₀ hl0 ?_
        rw [Int.cast_sub (∑ i, m' i), sub_mul]
        linarith
      exact Int.cast_injective h'
    obtain ⟨-, j, hj⟩ := mem_unitaryColours.1 ha
    obtain ⟨-, j', hj'⟩ := mem_unitaryColours.1 ha'
    rw [haa, ← hl, floor_zpow_flow, hj] at hj'
    have h0 : z - z' = 0 := by
      have h1 := j.isLt
      have h2 := j'.isLt
      rcases em (Even k) with hk | hk
      · have hcard : orbitCard k = 2 := if_pos hk
        obtain ⟨t, ht⟩ := (hp' hk).sub (hp hk)
        omega
      · have hcard : orbitCard k = 1 := if_neg hk
        omega
    rw [haa, h0, zpow_zero, Equiv.Perm.one_apply]

/-- The vacuum is a colour of degree `0`; the colour `1^N ⊗ k` is another one for even `k`. -/
theorem fermion_mem_unitaryColours (N k : ℕ) (hN : 0 < N) :
    weylVector N ∈ unitaryColours N k 0 ∧ (fermion N k ∈ unitaryColours N k 0 ↔ Even k) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hsum := sum_weylVector (n + 1)
  have hw : weylVector (n + 1) ∈ weights (n + 1) k 0 := by
    refine ⟨fun i j hij => ?_, fun i j => ?_, fun i => ⟨0, by simp⟩⟩
    · have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      simp only [weylVector]
      linarith
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
      have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      simp only [weylVector]
      push_cast at h1 ⊢
      linarith
  have hf : fermion (n + 1) k = flow n ((k + (n + 1) : ℕ) : ℝ) (weylVector (n + 1)) := by
    rw [fermion_eq, flow_apply]
  have hl : ((k + (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨⟨hw.1, hw.2.1, hw.2.2, Or.inl (by rw [hsum, zero_div, Int.floor_zero])⟩, ?_⟩
  have hfl : ⌊(∑ i, fermion (n + 1) k i) / ((k + (n + 1) : ℕ) : ℝ)⌋ = 1 := by
    rw [hf, sum_flow, hsum, zero_add, div_self hl, Int.floor_one]
  have hfw : fermion (n + 1) k ∈ weights (n + 1) k 0 := hf ▸ flow_mem_iff.2 hw
  constructor
  · rintro ⟨-, -, -, h | h⟩
    · rw [hfl] at h
      exact absurd h one_ne_zero
    · exact h.1
  · exact fun hk => ⟨hfw.1, hfw.2.1, hfw.2.2, Or.inr ⟨hk, hfl⟩⟩

/-- The colours of `U(1)` are the charges in `[0, k + 1)` for odd `k`, and in `[0, 2 (k + 1))` for
even `k`: integers of degree `0` and, for even `k`, half-integers of degree `1`. -/
theorem mem_unitaryColours_one (k : ℕ) (s : ℤ) (a : Fin 1 → ℝ) : a ∈ unitaryColours 1 k s ↔
    (∃ n : ℤ, a 0 = ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n) ∧ 0 ≤ a 0 ∧
      a 0 < (if Even k then 2 else 1) * ((k + 1 : ℕ) : ℝ) := by
  have hl : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 k.succ_pos
  have hw : weylVector 1 0 = 0 := by norm_num [weylVector]
  have h0 : a ∈ unitaryColours 1 k s ↔ (∃ n : ℤ, a 0 = ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n) ∧
      (⌊a 0 / ((k + 1 : ℕ) : ℝ)⌋ = 0 ∨ Even k ∧ ⌊a 0 / ((k + 1 : ℕ) : ℝ)⌋ = 1) := by
    constructor
    · rintro ⟨-, -, h, h'⟩
      exact ⟨by simpa [hw] using h 0, by simpa only [Fin.sum_univ_one] using h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨fun i j h => absurd h (by omega), fun i j => ?_, fun i => ?_, ?_⟩
      · rwa [Subsingleton.elim i j, sub_self]
      · rw [Subsingleton.elim i 0, hw, zero_add]
        exact h
      · rwa [Fin.sum_univ_one]
  rw [h0, Int.floor_eq_iff, Int.floor_eq_iff, le_div_iff₀ hl, div_lt_iff₀ hl, le_div_iff₀ hl,
    div_lt_iff₀ hl]
  refine and_congr_right fun _ => ?_
  rcases em (Even k) with hk | hk
  · simp only [hk, true_and, if_true]
    push_cast
    constructor
    · rintro (h | h) <;> constructor <;> linarith
    · rintro ⟨h, h'⟩
      rcases lt_or_ge (a 0) ((k : ℝ) + 1) with h1 | h1
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  · simp only [hk, false_and, or_false, if_false]
    push_cast
    simp

/-- The quantum dimensions of the colours are positive. -/
theorem unitaryDimension_pos (N k : ℕ) (s : ℤ) {a : Fin N → ℝ} (ha : a ∈ unitaryColours N k s) :
    ∃ d : ℝ, 0 < d ∧ unitaryDimension N k a = d := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨1, one_pos, by simp [unitaryDimension, unitarySMatrix]⟩
  have hl : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hsin : ∀ x : ℝ, 0 < x → x < ((k + N : ℕ) : ℝ) → 0 < Real.sin (π * x / ((k + N : ℕ) : ℝ)) :=
    fun x h0 h1 => Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hl]
      exact mul_lt_mul_of_pos_left h1 Real.pi_pos)
  refine ⟨_, Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_,
    unitaryDimension_eq_prod N k (by omega) a⟩
  have hij : i < j := mem_Ioi.1 hj
  refine div_pos (hsin _ (sub_pos.2 (ha.1 hij)) (ha.2.1 i j)) (hsin _ ?_ ?_)
  · exact sub_pos.2 (Nat.cast_lt.2 hij)
  · have h1 : ((j : ℕ) : ℝ) < N := Nat.cast_lt.2 j.isLt
    have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith

/-- There are `(k + N).choose N` colours of each degree for odd `k`, and twice as many for even
`k`. -/
theorem ncard_unitaryColours (N k : ℕ) (hN : 0 < N) (s : ℤ) :
    (unitaryColours N k s).ncard = (if Even k then 2 else 1) * (k + N).choose N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hmono : {m : Fin (n + 1) → Fin (k + (n + 1)) | StrictMono m}.ncard =
      (k + (n + 1)).choose (n + 1) := by
    have hcard := Finset.card_powersetCard (n + 1) (univ : Finset (Fin (k + (n + 1))))
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    rw [← hcard, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun m _ => univ.image m) (fun m hm => ?_) (fun m m' hm hm' h => ?_)
      fun A hA => ?_
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (StrictMono.injective hm), Finset.card_univ,
          Fintype.card_fin]⟩
    · refine (StrictMono.range_inj hm hm').1 ?_
      have h' := congrArg (fun A : Finset (Fin (k + (n + 1))) => (A : Set (Fin (k + (n + 1))))) h
      simpa using h'
    · have hc := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)).2
      exact ⟨A.orderEmbOfFin hc, (A.orderEmbOfFin hc).strictMono,
        Finset.coe_injective (by simp)⟩
  rw [← (bijOn_orbitColour s).image_eq, (bijOn_orbitColour s).injOn.ncard_image,
    Set.ncard_prod, unitaryChamber_eq_image,
    Set.ncard_image_of_injective _ (residueColour_injective _), hmono, Set.ncard_univ,
    Nat.card_fin, mul_comm]
  rfl

/-- **The degree is the braiding with the fermion**: for even `k`, the colours of degree `s` are
those that braid with it by `(-1)^s`. -/
theorem mem_unitaryColours_iff_braiding (N k : ℕ) (hN : 0 < N) (hk : Even k) (s : ℤ) (a : Fin N → ℝ)
    (ha : a ∈ ⋃ t, unitaryColours N k t) :
    a ∈ unitaryColours N k s ↔
      unitarySMatrix N k (fermion N k) a = (-1) ^ s * unitarySMatrix N k (weylVector N) a := by
  have hne : ((-1 : ℂ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hbraid : ∀ t, a ∈ unitaryColours N k t →
      unitarySMatrix N k (fermion N k) a = (-1) ^ t * unitarySMatrix N k (weylVector N) a :=
    fun t h => by
      rw [unitarySMatrix_fermion hN h.2.2.1, add_mul, one_mul, zpow_add₀ hne,
        ((Int.even_coe_nat k).2 hk |>.mul_right t).neg_one_zpow, one_mul]
  refine ⟨hbraid s, fun h => ?_⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 ha
  have h0 : unitarySMatrix N k (weylVector N) a ≠ 0 := fun h0 => by
    obtain ⟨d, hd, hda⟩ := unitaryDimension_pos N k t ht
    rw [unitaryDimension, h0, zero_div] at hda
    exact hd.ne (by exact_mod_cast hda)
  have hst : (-1 : ℂ) ^ (s - t) = 1 := by
    rw [zpow_sub₀ hne, mul_right_cancel₀ h0 (h.symm.trans (hbraid t ht)),
      div_self (zpow_ne_zero _ hne)]
  have heven : Even (s - t) := by
    by_contra hodd
    rw [(Int.not_even_iff_odd.1 hodd).neg_one_zpow] at hst
    norm_num at hst
  rwa [unitaryColours_congr ((Int.modEq_iff_dvd.2 (even_iff_two_dvd.1 heven)).mul_left _)] at ht

/-! ### The Kirby colour and the fermion -/

/-- For even `k` the colour `1^N ⊗ k` is a fermion: it has the twist `-1` and the quantum dimension
`1`. -/
theorem fermion_spin (N k : ℕ) (hN : 0 < N) (hk : Even k) :
    unitaryTwist N k (fermion N k) = -1 ∧ unitaryDimension N k (fermion N k) = 1 := by
  refine ⟨by rw [unitaryTwist_fermion hN, hk.add_one.neg_one_pow], ?_⟩
  rw [unitaryDimension, unitarySMatrix_comm, unitarySMatrix_fermion hN (s := 0)
    fun i => ⟨0, by simp⟩, mul_zero, zpow_zero, one_mul]
  exact div_self (vacuum_ne_zero (by omega))

/-- For a characteristic sublink no choice of representatives mod `l` enters: moving a coordinate
of one colour by `l`, the product with the fermion, leaves the summand. -/
theorem summand_add_period (N k : ℕ) (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s)
    (c : Fin s → ℤ) (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])
    (α : Fin s → Fin N → ℝ)
    (hα : ∀ v i, ∃ n : ℤ, α v i = weylVector N i + ((((k : ℤ) + 1) * c v : ℤ) : ℝ) / 2 + n)
    (v : Fin s) (i : Fin N) :
    let β := Function.update α v (Function.update (α v) i (α v i + ((k + N : ℕ) : ℝ)))
    (∏ u, unitaryDimension N k (β u)) * unitaryLinkValue N k Γ β =
      (∏ u, unitaryDimension N k (α u)) * unitaryLinkValue N k Γ α := by
  intro β
  have heven : Even (Γ.linkingMatrix.mulVec c v + Γ.weight v) := by
    obtain ⟨t, ht⟩ := (hc v).symm.dvd
    exact ⟨Γ.weight v + t, by linarith⟩
  rw [linkValue_add_period hl Γ c α hα v i, (heven.mul_left _).neg_one_zpow, one_mul]

/-- For even `k` a sublink that is not characteristic gives `0`. -/
theorem unitaryKirbySum_eq_zero_of_not_characteristic (N k : ℕ) (hN : 0 < N) (hk : Even k) {s : ℕ}
    (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    (hc : ¬ ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    unitaryKirbySum N k Γ (fun v => unitaryColours N k (c v)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨v, hv⟩ := not_forall.1 hc
  exact unitaryKirbySum_eq_zero hk Γ c hv

/-- **The unknots of framing `±1`** see the part of degree `1` of the Kirby colour alone, for even
`k`, and have non-zero values. -/
theorem unitaryKirbySum_unknot_parts (N k : ℕ) (hN : 0 < N) (hk : Even k) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    unitaryKirbySum N k (Plumbing.singleVertex ε) (fun _ => ⋃ t, unitaryColours N k t) =
        unitaryKirbySum N k (Plumbing.singleVertex ε) (fun _ => unitaryColours N k 1) ∧
      unitaryKirbySum N k (Plumbing.singleVertex ε) (fun _ => unitaryColours N k 0) = 0 ∧
      unitaryKirbySum N k (Plumbing.singleVertex ε) (fun _ => ⋃ t, unitaryColours N k t) ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hM : ∀ c : Fin 1 → ℤ, ∀ v,
      (Plumbing.singleVertex ε).linkingMatrix.mulVec c v = ε * c 0 := fun c v => by
    simp [Matrix.mulVec, dotProduct, Plumbing.Graph.linkingMatrix, Plumbing.singleVertex,
      Subsingleton.elim v 0]
  have h1 := unitaryKirbySum_eq_chamber (n := n) (k := k) (Plumbing.singleVertex ε) 1 fun v => by
    rw [hM, Pi.one_apply, mul_one]; rfl
  rw [pow_one] at h1
  rw [unitaryKirbySum_unknot hε]
  refine ⟨h1.symm, unitaryKirbySum_eq_zero hk (Plumbing.singleVertex ε) 0 (v := 0) ?_,
    mul_ne_zero (orbitCard_ne_zero k) ?_⟩
  · rw [hM, Pi.zero_apply, mul_zero]
    rcases hε with rfl | rfl <;> simp [Plumbing.singleVertex] <;> decide
  · rw [chamberKirbySum_unknot (by omega) hε]
    exact div_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (vacuum_ne_zero (by omega))

open Classical in
/-- **The invariants of the spin structures add up to the invariant** with the Kirby colour on every
component. -/
theorem sum_unitaryPlumbingValue (N k : ℕ) (hN : 0 < N) (hk : Even k) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) :
    let ω : Set (Fin N → ℝ) := ⋃ t, unitaryColours N k t
    ∑ c : {c : Fin s → Fin 2 // ∀ v, Γ.linkingMatrix.mulVec (fun u => ((c u : ℕ) : ℤ)) v ≡
        Γ.weight v [ZMOD 2]}, unitaryPlumbingValue N k Γ hΓ hdet (fun u => ((c.1 u : ℕ) : ℤ)) c.2 =
      unitaryKirbySum N k Γ (fun _ => ω) /
        (unitaryKirbySum N k (Plumbing.singleVertex 1) (fun _ => ω) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
          unitaryKirbySum N k (Plumbing.singleVertex (-1)) (fun _ => ω) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro ω
  simp only [unitaryPlumbingValue]
  rw [← Finset.sum_div]
  congr 1
  have hω : ω = ⋃ j : Fin 2, unitaryColours (n + 1) k ((j : ℕ) : ℤ) := by
    refine (Set.iUnion_subset fun t => ?_).antisymm (Set.iUnion_subset fun j =>
      Set.subset_iUnion _ _)
    refine (unitaryColours_congr (t := t % 2) (Int.ModEq.mul_left _
      (Int.mod_modEq t 2).symm)).subset.trans ?_
    rcases Int.emod_two_eq t with h | h
    · rw [h]; exact Set.subset_iUnion (fun j : Fin 2 => unitaryColours (n + 1) k ((j : ℕ) : ℤ)) 0
    · rw [h]; exact Set.subset_iUnion (fun j : Fin 2 => unitaryColours (n + 1) k ((j : ℕ) : ℤ)) 1
  have hpi : (Set.univ.pi fun _ : Fin s => ω) =
      ⋃ c : Fin s → Fin 2, Set.univ.pi fun v => unitaryColours (n + 1) k ((c v : ℕ) : ℤ) := by
    ext α
    simp only [hω, Set.mem_univ_pi, Set.mem_iUnion]
    exact ⟨fun h => ⟨fun v => (h v).choose, fun v => (h v).choose_spec⟩,
      fun ⟨c, hc⟩ v => ⟨c v, hc v⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun c : Fin s → Fin 2 =>
      Set.univ.pi fun v => unitaryColours (n + 1) k ((c v : ℕ) : ℤ)) := fun c c' hcc => by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hcc
    refine Set.disjoint_left.2 fun α h h' => ?_
    have h1 : α v ∈ unitaryColours (n + 1) k ((c v : ℕ) : ℤ) := h v (Set.mem_univ v)
    have h2 : α v ∈ unitaryColours (n + 1) k ((c' v : ℕ) : ℤ) := h' v (Set.mem_univ v)
    have hd := Set.disjoint_left.1 (disjoint_unitaryColours (n := n) hk)
    generalize c v = x at hv h1
    generalize c' v = y at hv h2
    fin_cases x <;> fin_cases y
    exacts [hv rfl, hd h1 h2, hd h2 h1, hv rfl]
  rw [unitaryKirbySum, hpi, finsum_mem_iUnion hdisj fun c => Set.Finite.pi fun v =>
    finite_unitaryColours _, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype (univ.filter fun c : Fin s → Fin 2 => ∀ v,
    Γ.linkingMatrix.mulVec (fun u => ((c u : ℕ) : ℤ)) v ≡ Γ.weight v [ZMOD 2]) (by simp) fun c =>
      unitaryKirbySum (n + 1) k Γ fun v => unitaryColours (n + 1) k ((c v : ℕ) : ℤ)]
  refine Finset.sum_filter_of_ne fun c _ hc => ?_
  by_contra h
  exact hc (unitaryKirbySum_eq_zero_of_not_characteristic _ k hN hk Γ _ h)

/-! ### The invariant -/

/-- **The fermion cancels**: the invariant is the sum over the weights of the fundamental chamber,
translated by `(k + 1) c v / 2`, one for each class mod `l`. -/
theorem unitaryPlumbingValue_chamber (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin s → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    unitaryPlumbingValue N k Γ hΓ hdet c hc =
      unitaryKirbySum N k Γ (fun v => unitaryChamber N k (((k : ℤ) + 1) * c v)) /
        (unitaryKirbySum N k (Plumbing.singleVertex 1) (fun _ => unitaryChamber N k (k + 1)) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
          unitaryKirbySum N k (Plumbing.singleVertex (-1)) (fun _ => unitaryChamber N k (k + 1)) ^
            (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia) := by
  rw [unitaryPlumbingValue_eq_chamber]
  simp only [chamberKirbySum, Pi.one_apply, mul_one]

/-- For `N = 0`, outside the domain of the source, the invariant is `1`. -/
theorem unitaryPlumbingValue_rank_zero (k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s) (hΓ hdet)
    (c : Fin s → ℤ) (hc) : unitaryPlumbingValue 0 k Γ hΓ hdet c hc = 1 := by
  have hA : ∀ e, unitaryChamber 0 k e = Set.univ := fun e => by
    ext a; simp [unitaryChamber, StrictMono]
  rw [unitaryPlumbingValue_chamber, unitaryKirbySum_zero k Γ _ fun v => hA _,
    unitaryKirbySum_zero k _ _ fun v => hA _, unitaryKirbySum_zero k _ _ fun v => hA _]
  simp

/-- A colour of quantum dimension `√2` contributes `2` to the unframed unknot. -/
theorem unitaryKirbySum_two_two :
    unitaryKirbySum 2 2 (Plumbing.singleVertex 0) (fun _ => {![1 / 2, 5 / 2]}) = 2 := by
  rw [unitaryKirbySum_singleVertex, finsum_mem_singleton, unitaryDimension_two_two, zpow_zero,
    mul_one, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The total dimension**: an unframed unknot with either part of the Kirby colour has the value
`S_{ρρ}^(-2)`, twice for even `k`. -/
theorem unitaryKirbySum_unframed (N k : ℕ) (hN : 0 < N) (s : ℤ) :
    unitaryKirbySum N k (Plumbing.singleVertex 0) (fun _ => unitaryColours N k s) =
      (if Even k then 2 else 1) * (unitarySMatrix N k (weylVector N) (weylVector N) ^ 2)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := unitaryKirbySum_eq_chamber (n := n) (k := k) (Plumbing.singleVertex 0) (fun _ => s)
    fun v => by
      simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex, Matrix.mulVec, dotProduct]
  rw [h, pow_one, chamberKirbySum, unitaryKirbySum_singleVertex,
    ← sum_unitaryDimension_sq (by omega) (((k : ℤ) + 1) * s), orbitCard]
  simp only [zpow_zero, mul_one]
  push_cast
  rfl

/-- Sublinks that agree mod `2` are the same spin structure. -/
theorem unitaryPlumbingValue_congr (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) {c c' : Fin s → ℤ}
    (h : ∀ v, c v ≡ c' v [ZMOD 2]) (hc) (hc') :
    unitaryPlumbingValue N k Γ hΓ hdet c hc = unitaryPlumbingValue N k Γ hΓ hdet c' hc' := by
  simp only [unitaryPlumbingValue, unitaryColours_congr ((h _).mul_left _)]

/-- At odd level the spin structure does not enter: the colours are the weights `ρ + Λ`. -/
theorem unitaryPlumbingValue_odd_level (N k : ℕ) (hk : Odd k) {s : ℕ} (Γ : Plumbing.Graph s)
    (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c c' : Fin s → ℤ) (hc) (hc') :
    unitaryPlumbingValue N k Γ hΓ hdet c hc = unitaryPlumbingValue N k Γ hΓ hdet c' hc' := by
  obtain ⟨j, rfl⟩ := hk
  have : ∀ c : Fin s → ℤ, ∀ v, unitaryColours N (2 * j + 1) (c v) =
      unitaryColours N (2 * j + 1) 0 := fun c v =>
    unitaryColours_congr (Int.modEq_iff_dvd.2 ⟨-(((j : ℤ) + 1) * c v), by push_cast; ring⟩)
  simp only [unitaryPlumbingValue, this]

/-- The empty link gives the 3-sphere. -/
theorem unitaryPlumbingValue_empty (N k : ℕ) (Γ : Plumbing.Graph 0) (hΓ : Γ.graph.IsAcyclic)
    (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin 0 → ℤ) (hc) :
    unitaryPlumbingValue N k Γ hΓ hdet c hc = 1 := by
  have h := Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero Γ.linkingMatrix_isSymm hdet
  rw [Fintype.card_fin, Nat.add_eq_zero_iff] at h
  have hpi : (Set.univ.pi fun v => unitaryColours N k (c v)) = Set.univ :=
    Set.eq_univ_of_forall fun α v => v.elim0
  rw [unitaryPlumbingValue, h.1, h.2, pow_zero, pow_zero, mul_one, div_one, unitaryKirbySum, hpi,
    finsum_mem_univ, finsum_unique, unitaryLinkValue]
  simp

/-- One unknot of framing `w` gives a lens space. -/
theorem unitaryPlumbingValue_lens (N k : ℕ) (w : ℤ) (hΓ : (Plumbing.singleVertex w).graph.IsAcyclic)
    (hdet : (Plumbing.singleVertex w).linkingMatrix.det ≠ 0) (c : Fin 1 → ℤ) (hc) :
    unitaryPlumbingValue N k (Plumbing.singleVertex w) hΓ hdet c hc =
      (∑ᶠ a ∈ unitaryChamber N k (((k : ℤ) + 1) * c 0),
          unitaryDimension N k a ^ 2 * unitaryTwist N k a ^ w) /
        ∑ᶠ a ∈ unitaryChamber N k ((k : ℤ) + 1),
          unitaryDimension N k a ^ 2 * unitaryTwist N k a ^ w.sign := by
  have hM : (Plumbing.singleVertex w).linkingMatrix = Matrix.diagonal fun _ => w := by
    ext i j
    fin_cases i; fin_cases j
    simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex]
  have hw : w ≠ 0 := fun h => hdet (by rw [hM, h]; simp)
  rw [unitaryPlumbingValue_chamber, unitaryKirbySum_singleVertex, unitaryKirbySum_singleVertex,
    unitaryKirbySum_singleVertex, hM,
    Matrix.diagonal_map (by simp), Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  rcases lt_or_gt_of_ne hw with h | h
  · simp [h, not_lt.2 (le_of_lt h), Int.sign_eq_neg_one_of_neg h]
  · simp [h, not_lt.2 (le_of_lt h), Int.sign_eq_one_of_pos h]

/-- **The 3-sphere has the value `1`** on the unknots of framing `±1`, at every rank and level. -/
theorem unitaryPlumbingValue_unknot (N k : ℕ) (hl : 0 < k + N) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hΓ hdet c hc) :
    unitaryPlumbingValue N k (Plumbing.singleVertex ε) hΓ hdet c hc = 1 := by
  have h0 := hc 0
  have hc0 : c 0 ≡ 1 [ZMOD 2] := by
    have hmul : (Plumbing.singleVertex ε).linkingMatrix.mulVec c 0 = ε * c 0 := by
      simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex, Matrix.mulVec, dotProduct]
    rw [hmul] at h0
    rcases hε with rfl | rfl
    · simpa [Plumbing.singleVertex] using h0
    · simpa [Plumbing.singleVertex] using h0.neg
  have hs : ε.sign = ε := by rcases hε with rfl | rfl <;> rfl
  have hK : chamberKirbySum N k (Plumbing.singleVertex ε) 1 ≠ 0 := by
    rw [chamberKirbySum_unknot hl hε]
    exact div_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (vacuum_ne_zero hl)
  rw [chamberKirbySum, unitaryKirbySum_singleVertex, Pi.one_apply, mul_one] at hK
  rw [unitaryPlumbingValue_lens, hs, unitaryChamber_congr N k (hc0.mul_left _), mul_one]
  exact div_self hK

/-- **Blowing up**: a new leaf of framing `±1` at a vertex, whose framing changes by as much, leaves
the manifold, its spin structure and the invariant. -/
theorem unitaryPlumbingValue_blowUp (N k : ℕ) (hl : 0 < k + N) {s : ℕ} {Γ : Plumbing.Graph s}
    {Γ' : Plumbing.Graph (s + 1)} {v : Fin s} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : IsBlowUpAt Γ Γ' v ε) (hΓ' hdet') (c : Fin (s + 1) → ℤ) (hc') :
    ∃ hΓ hdet hc, unitaryPlumbingValue N k Γ' hΓ' hdet' c hc' =
      unitaryPlumbingValue N k Γ hΓ hdet (fun i => c i.castSucc) hc :=
  ⟨h.isAcyclic hΓ', fun h0 => hdet' (by rw [h.det_eq hε, h0, mul_zero]),
    h.characteristic hε c hc', h.value_eq hε hl c⟩

/-- The blow-up of the library is one. -/
theorem isBlowUpAt_blowUpVertex {s : ℕ} (Γ : Plumbing.Graph s) (v : Fin s) :
    IsBlowUpAt Γ (Γ.blowUpVertex v) v (-1) where
  adj_old i j := by
    simp only [Plumbing.Graph.blowUpVertex, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.edge_adj, Fin.castSuccEmb_apply, ne_eq]
    simp [Fin.castSucc_ne_last]
  adj_new i := by
    simp only [Plumbing.Graph.blowUpVertex, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.edge_adj, Fin.castSuccEmb_apply, ne_eq]
    simp [Fin.castSucc_ne_last]
  weight_old i := by
    simp only [Plumbing.Graph.blowUpVertex, Fin.snoc_castSucc, Function.update_apply]
    split_ifs with hi
    · rw [hi, sub_eq_add_neg]
    · rw [add_zero]
  weight_new := by simp only [Plumbing.Graph.blowUpVertex, Fin.snoc_last]

/-- A Hopf link with one framing `ε` is a blown up unknot. -/
theorem isBlowUpAt_twoPoints (w ε : ℤ) :
    IsBlowUpAt (Plumbing.singleVertex w) (twoPoints (w + ε) ε) 0 ε where
  adj_old i j := by fin_cases i; fin_cases j; simp [twoPoints, Plumbing.singleVertex]
  adj_new i := by fin_cases i; simp [twoPoints]
  weight_old i := by fin_cases i; simp [twoPoints, Plumbing.singleVertex]
  weight_new := rfl

/-- The 3-sphere on the Hopf links of framings `2, 1`; `0, 1`; `0, -1` and `-2, -1`. -/
theorem unitaryPlumbingValue_hopf (N k : ℕ) (hl : 0 < k + N) (w ε : ℤ) (hw : w = 1 ∨ w = -1)
    (hε : ε = 1 ∨ ε = -1) (hΓ hdet c hc) :
    unitaryPlumbingValue N k (twoPoints (w + ε) ε) hΓ hdet c hc = 1 := by
  obtain ⟨hΓ', hdet', hc', h⟩ :=
    unitaryPlumbingValue_blowUp N k hl hε (isBlowUpAt_twoPoints w ε) hΓ hdet c hc
  rw [h, unitaryPlumbingValue_unknot N k hl w hw]

/-- A split union of framed unknots is their connected sum, the product of the invariants. -/
theorem unitaryPlumbingValue_split (N k : ℕ) {s : ℕ} (w c : Fin s → ℤ) (hΓ hdet hc)
    (hΓ' : ∀ v, (Plumbing.singleVertex (w v)).graph.IsAcyclic)
    (hdet' : ∀ v, (Plumbing.singleVertex (w v)).linkingMatrix.det ≠ 0)
    (hc' : ∀ v u, (Plumbing.singleVertex (w v)).linkingMatrix.mulVec (fun _ => c v) u ≡
      (Plumbing.singleVertex (w v)).weight u [ZMOD 2]) :
    unitaryPlumbingValue N k (⟨⊥, w⟩ : Plumbing.Graph s) hΓ hdet c hc =
      ∏ v, unitaryPlumbingValue N k (Plumbing.singleVertex (w v)) (hΓ' v) (hdet' v) (fun _ => c v)
        (hc' v) := by
  classical
  have hfin : ∀ e, (unitaryChamber N k e).Finite := fun e => by
    rw [unitaryChamber_eq_image]
    exact (Set.toFinite _).image _
  have hK : chamberKirbySum N k (⟨⊥, w⟩ : Plumbing.Graph s) c =
      ∏ v, chamberKirbySum N k (Plumbing.singleVertex (w v)) fun _ => c v := by
    have hT : (Set.univ.pi fun v => unitaryChamber N k (((k : ℤ) + 1) * c v)) =
        ↑(Fintype.piFinset fun v => (hfin (((k : ℤ) + 1) * c v)).toFinset) := by
      ext α; simp
    simp only [chamberKirbySum, unitaryKirbySum_singleVertex]
    rw [unitaryKirbySum, hT, finsum_mem_coe_finset]
    simp only [finsum_mem_eq_finite_toFinset_sum _ (hfin _)]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [unitaryLinkValue_unlink _ _ _ fun _ _ h => h, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← mul_assoc, sq]
  have hM : (⟨⊥, w⟩ : Plumbing.Graph s).linkingMatrix = Matrix.diagonal w := by
    ext i j
    by_cases h : i = j <;> simp [Plumbing.Graph.linkingMatrix, h]
  have hM1 : ∀ v, (Plumbing.singleVertex (w v)).linkingMatrix = Matrix.diagonal fun _ => w v :=
    fun v => by
      ext i j
      fin_cases i; fin_cases j
      simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex]
  simp only [unitaryPlumbingValue_eq_chamber]
  rw [hK, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, hM]
  simp only [hM1, Matrix.diagonal_map (Int.cast_zero : ((0 : ℤ) : ℝ) = 0),
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  congr 3
  · rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : 0 < w v <;> simp [h]
  · rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : w v < 0 <;> simp [h]

/-- The chamber of `U(1)` is a set of `k + 1` charges, integral or half-integral. -/
theorem finsum_unitaryChamber_one (k : ℕ) (e : ℤ) (f : (Fin 1 → ℝ) → ℂ) :
    ∑ᶠ a ∈ unitaryChamber 1 k e, f a =
      ∑ m : Fin (k + 1), f fun _ => ((m : ℕ) : ℝ) + ((e % 2 : ℤ) : ℝ) / 2 := by
  have himage : unitaryChamber 1 k e =
      Set.range fun (m : Fin (k + 1)) (_ : Fin 1) => ((m : ℕ) : ℝ) + ((e % 2 : ℤ) : ℝ) / 2 := by
    rw [unitaryChamber_eq_image]
    have hp : chamberParity 1 e = e % 2 := by simp [chamberParity]
    ext a
    constructor
    · rintro ⟨m, -, rfl⟩
      exact ⟨m 0, funext fun i => by simp [residueColour, hp, Subsingleton.elim i 0]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨fun _ => m, fun i j h => absurd h (by omega),
        funext fun i => by simp [residueColour, hp]⟩
  rw [himage, finsum_mem_range, finsum_eq_sum_of_fintype]
  intro m m' h
  have := congrFun h 0
  simp only [add_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

/-- `U(1)` is abelian, with the spins `a² / (2 (k + 1))`. -/
theorem unitaryTwist_one (k : ℕ) (x : ℝ) :
    unitaryDimension 1 k (fun _ => x) = 1 ∧
      unitaryTwist 1 k (fun _ => x) = Complex.exp (π * Complex.I * (x : ℂ) ^ 2 / (k + 1)) := by
  constructor
  · rw [unitaryDimension_eq_prod 1 k (by omega)]
    simp
  · simp [unitaryTwist, weylVector]

/-- The two spin structures of the lens space `L(2, 1)` have different values in `U(1)` at level
`0`. -/
theorem unitaryPlumbingValue_spin_structures :
    (∀ hΓ hdet hc, unitaryPlumbingValue 1 0 (Plumbing.singleVertex 2) hΓ hdet ![0] hc =
      Complex.exp (-((π : ℂ) * Complex.I / 4))) ∧
      ∀ hΓ hdet hc, unitaryPlumbingValue 1 0 (Plumbing.singleVertex 2) hΓ hdet ![1] hc =
        Complex.exp ((π : ℂ) * Complex.I / 4) := by
  constructor <;> intro hΓ hdet hc <;>
    rw [unitaryPlumbingValue_lens, finsum_unitaryChamber_one, finsum_unitaryChamber_one]
  · norm_num [(unitaryTwist_one _ _).1, (unitaryTwist_one _ _).2]
    rw [show Int.sign 2 = 1 from rfl, zpow_one, ← Complex.exp_neg]
    ring_nf
  · norm_num [(unitaryTwist_one _ _).1, (unitaryTwist_one _ _).2]
    rw [show Int.sign 2 = 1 from rfl, zpow_one, sq, mul_div_assoc, div_self (Complex.exp_ne_zero _)]
    ring_nf

/-- The semion theory, `U(1)` at level `1`, on the lens spaces `L(2, 1)` and `L(3, 1)`. -/
theorem unitaryPlumbingValue_semion :
    (∀ hΓ hdet c hc, unitaryPlumbingValue 1 1 (Plumbing.singleVertex 2) hΓ hdet c hc = 0) ∧
      ∀ hΓ hdet c hc, unitaryPlumbingValue 1 1 (Plumbing.singleVertex 3) hΓ hdet c hc =
        -Complex.I := by
  have hI : Complex.exp ((π : ℂ) * Complex.I / 2) = Complex.I := by
    rw [show (π : ℂ) * Complex.I / 2 = (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hK : ∀ e w : ℤ, e % 2 = 0 → (∑ m : Fin (1 + 1),
      unitaryDimension 1 1 (fun _ => ((m : ℕ) : ℝ) + ((e % 2 : ℤ) : ℝ) / 2) ^ 2 *
        unitaryTwist 1 1 (fun _ => ((m : ℕ) : ℝ) + ((e % 2 : ℤ) : ℝ) / 2) ^ w) =
          1 + Complex.I ^ w := fun e w he => by
    rw [Fin.sum_univ_two, he]
    norm_num [(unitaryTwist_one _ _).1, (unitaryTwist_one _ _).2, hI]
  constructor <;> intro hΓ hdet c hc <;>
    rw [unitaryPlumbingValue_lens, finsum_unitaryChamber_one, finsum_unitaryChamber_one,
      hK _ _ (by push_cast; omega), hK _ _ (by norm_num)]
  · norm_num [zpow_ofNat]
  · rw [show Int.sign 3 = 1 from rfl, zpow_one, zpow_ofNat]
    have h1 : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    rw [div_eq_iff h1, Complex.I_pow_three]
    linear_combination Complex.I_sq

open Classical in
/-- **The partition function** `S₀₀ τ` by the formula of the source: the framing correction
`exp (iπ c (∑ Φ - 3σ) / 12)`, `Φ = w`, times the sum over colours of the invariant of the plumbing
link by the matrices `U^(w, 1)` of the integral surgeries, entries with the vacuum. -/
theorem unitaryPlumbingValue_surgery_formula (N k : ℕ) (hl : 0 < k + N) {s : ℕ}
    (Γ : Plumbing.Graph s) (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0)
    (c : Fin s → ℤ) (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    let l : ℂ := ((k + N : ℕ) : ℂ)
    let edges := univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2
    let Z := fun α : Fin s → Fin N → ℝ =>
      unitarySMatrix N k (weylVector N) (weylVector N) ^ (1 + (edges.card : ℤ) - (s : ℤ)) *
        (∏ v, unitarySMatrix N k (weylVector N) (α v) ^ (1 - (Γ.degree v : ℤ))) *
        ∏ e ∈ edges, unitarySMatrix N k (α e.1) (α e.2)
    let U := fun (w : ℤ) (a : Fin N → ℝ) =>
      Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N *
        Complex.exp (-(π * Complex.I * (N : ℂ) ^ 2 * (w : ℂ) / 12)) *
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (π * Complex.I / l *
            ((w : ℂ) * ∑ i, (a i : ℂ) ^ 2 - 2 * ∑ i, (a i : ℂ) * (weylVector N (σ i) : ℂ)))
    let cc : ℂ := 1 + (k : ℂ) * ((N : ℂ) ^ 2 - 1) / l
    (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k Γ hΓ hdet c hc =
      Complex.exp (π * Complex.I * cc / 12 * ((∑ v, (Γ.weight v : ℂ)) -
          3 * (((Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℤ) : ℂ))) *
        ∑ᶠ α ∈ Set.univ.pi (fun v => unitaryChamber N k (((k : ℤ) + 1) * c v)),
          Z α * ∏ v, U (Γ.weight v) (α v) := by
  intro l edges Z U cc
  set σ₀ : ℤ := (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature
  have hl0 : l ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hU : ∀ (w : ℤ) (a : Fin N → ℝ), U w a =
      Complex.exp (-(π * Complex.I * cc * (w : ℂ) / 12)) *
        (unitaryTwist N k a ^ w * unitarySMatrix N k (weylVector N) a) := fun w a => by
    have hρ : (∑ i, (weylVector N i : ℂ) ^ 2) = (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12 := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_weylVector_sq N)
      push_cast at h
      exact h
    rw [unitarySMatrix_comm, unitarySMatrix_weyl_sum, unitaryTwist, ← Complex.exp_int_mul, hρ]
    simp only [U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [← mul_assoc, mul_comm _ (Complex.I ^ (N * (N - 1) / 2) /
      ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N)]
    simp only [mul_assoc]
    congr 1
    rw [mul_left_comm _ ((Equiv.Perm.sign τ : ℤ) : ℂ), mul_left_comm _
        ((Equiv.Perm.sign τ : ℤ) : ℂ),
      mul_left_comm _ ((Equiv.Perm.sign τ : ℤ) : ℂ), ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    have hl1 : (k : ℂ) + (N : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    simp only [cc, l, ← Finset.mul_sum]
    push_cast
    field_simp
    ring
  have hterm : ∀ α ∈ Set.univ.pi (fun v => unitaryChamber N k (((k : ℤ) + 1) * c v)),
      Z α * ∏ v, U (Γ.weight v) (α v) =
        Complex.exp (-(π * Complex.I * cc / 12 * ∑ v, (Γ.weight v : ℂ))) *
          (unitarySMatrix N k (weylVector N) (weylVector N) ^ (1 + (edges.card : ℤ) - (s : ℤ)) *
            ((∏ v, unitarySMatrix N k (weylVector N) (α v) ^ (2 - (Γ.degree v : ℤ)) *
                unitaryTwist N k (α v) ^ Γ.weight v) *
              ∏ e ∈ edges, unitarySMatrix N k (α e.1) (α e.2))) := fun α hα => by
    have hS : ∀ v, unitarySMatrix N k (weylVector N) (α v) ^ (2 - (Γ.degree v : ℤ)) =
        unitarySMatrix N k (weylVector N) (α v) ^ (1 - (Γ.degree v : ℤ)) *
          unitarySMatrix N k (weylVector N) (α v) := fun v => by
      rw [show (2 : ℤ) - (Γ.degree v : ℤ) = 1 - (Γ.degree v : ℤ) + 1 by ring,
        zpow_add_one₀ (unitarySMatrix_vacuum_ne_zero N k hl _ (hα v (Set.mem_univ v)))]
    simp only [Z, hU, hS, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [show (∑ v, -(π * Complex.I * cc * (Γ.weight v : ℂ) / 12)) =
      -(π * Complex.I * cc / 12 * ∑ v, (Γ.weight v : ℂ)) by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring]
    ring
  rw [finsum_mem_congr rfl hterm]
  have hfin : (Set.univ.pi (fun v => unitaryChamber N k (((k : ℤ) + 1) * c v))).Finite :=
    Set.Finite.pi fun v => by
      rw [unitaryChamber_eq_image]
      exact (Set.toFinite _).image _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc,
    ← mul_assoc, ← Complex.exp_add, ← vacuum_eq_unitaryVacuumEntry,
    vacuum_mul_unitaryPlumbingValue hl, finsum_mem_eq_finite_toFinset_sum _ hfin,
    unitaryFramingPhase, ← Complex.exp_int_mul]
  congr 3
  simp only [cc, l, σ₀]
  push_cast
  ring

open Classical in
/-- **The partition function of a star** is the source's sum: over the colours `β` of the middle, of
`S_{ρβ}^(2 - n)` and one factor `∑_α S_{βα} θ_α^w S_{αρ}` for each outer unknot of framing `w`, with
the framing phase. -/
theorem unitaryPlumbingValue_star (N k n : ℕ) (hl : 0 < k + N) (Γ : Plumbing.Graph (n + 1))
    (c : Fin (n + 1) → ℤ) (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])
    (hstar : ∀ u v, Γ.graph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0)) :
    let colours := univ.filter fun m : Fin N → Fin (k + N) => ∀ i j, i < j → m i < m j
    let a := fun v => residueColour (chamberParity N (((k : ℤ) + 1) * c v)) (N := N) (k := k)
    (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k Γ hΓ hdet c hc =
      unitaryFramingPhase N k ^ (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature) *
        ∑ β ∈ colours, unitarySMatrix N k (weylVector N) (a 0 β) ^ (2 - (n : ℤ)) *
          unitaryTwist N k (a 0 β) ^ Γ.weight 0 *
          ∏ j : Fin n, ∑ α ∈ colours, unitarySMatrix N k (a 0 β) (a j.succ α) *
            unitaryTwist N k (a j.succ α) ^ Γ.weight j.succ *
              unitarySMatrix N k (weylVector N) (a j.succ α) := by
  intro colours a
  obtain ⟨hd0, hd⟩ := degree_star Γ hstar
  have hinj : Function.Injective fun j : Fin n => ((0 : Fin (n + 1)), j.succ) :=
    fun i j h => Fin.succ_injective n (Prod.ext_iff.1 h).2
  rw [vacuum_mul_unitaryPlumbingValue_eq_sum_residues hl]
  simp only [edges_star Γ hstar, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  rw [show (1 : ℤ) + (n : ℤ) - ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one]
  congr 1
  refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => by rw [Finset.prod_univ_sum,
      Finset.mul_sum]).symm
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun m => (m 0, Fin.tail m)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Fintype.mem_piFinset] at hm
    exact Finset.mem_product.2 ⟨hm 0, Fintype.mem_piFinset.2 fun j => hm j.succ⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    exact Fintype.mem_piFinset.2 (Fin.cases hp.1 (fun j => Fintype.mem_piFinset.1 hp.2 j))
  · intro m _; exact Fin.cons_self_tail m
  · intro p _; simp
  · intro m _
    rw [Finset.prod_image fun i _ j _ h => hinj h]
    simp only [Fin.prod_univ_succ, hd0, hd, a, Fin.tail, Nat.cast_one]
    norm_num
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    ring

/-- The sublink of one framed unknot is characteristic exactly if it takes the unknot whenever the
framing is odd; so the empty one of framing `1` is not, and both of framing `2` are. -/
theorem characteristic_singleVertex (w c : ℤ) :
    (∀ v, (Plumbing.singleVertex w).linkingMatrix.mulVec ![c] v ≡
        (Plumbing.singleVertex w).weight v [ZMOD 2]) ↔ w * c ≡ w [ZMOD 2] := by
  simp [Plumbing.Graph.linkingMatrix, Plumbing.singleVertex, Matrix.mulVec, dotProduct]

/-- The triangle is outside the domain of the formula: its graph is no forest. -/
theorem not_isAcyclic_triangle :
    ¬ (⟨⊤, 0⟩ : Plumbing.Graph 3).graph.IsAcyclic := by
  intro h
  let c : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
      (.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
        (.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 2 0 by simp) .nil))
  exact h c (by simp [c, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def])

/-! ### The invariant of a modular category -/

section Category

open CategoryTheory TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff ComplexConjugate

/-- The simple objects of the modular category `D` are the colours of `U(N)` at level `k`, with
their twists, quantum dimensions and `S`-matrix. -/
def IsColourCategory (N k : ℕ) (D : LinearRibbonCat.{1, 0} ℂ)
    (e : SimpleClass D.Obj ≃ ⋃ t, unitaryColours N k t) : Prop :=
  IsModularTensorCategory ℂ D.twist ∧
    (∀ a, twistScalar ℂ D.twist a.out = unitaryTwist N k (e a)) ∧
    (∀ a, ribbonScalarDim ℂ D.twist a.out = unitaryDimension N k (e a)) ∧
    ∀ a b, sMatrix ℂ D.twist a b = conj (unitarySMatrix N k (e a) (e b) /
      unitarySMatrix N k (weylVector N) (weylVector N))

/-- Such a category exists for every `N ≥ 1` and `k`.  For even `k` its simple objects have the
degrees of the colours. -/
theorem exists_isColourCategory (N k : ℕ) (hN : 0 < N) :
    ∃ D e, IsColourCategory N k D e ∧ (Even k → ∃ deg : SimpleClass D.Obj → ℤˣ,
      ∀ a t, (e a : Fin N → ℝ) ∈ unitaryColours N k t → deg a = (-1) ^ t) := by
  obtain ⟨D, e, h⟩ := exists_isModularTensorCategory_unitary N k hN
  choose d hd using fun a => Set.mem_iUnion.1 (e a).2
  exact ⟨D, e, h, fun hk => ⟨fun a => (-1) ^ d a, fun a t ht =>
    (Int.negOnePow_eq_iff _ _).2 (even_sub_of_mem_unitaryColours hN hk (hd a) ht)⟩⟩

namespace IsColourCategory

variable {N k m : ℕ} {D : LinearRibbonCat.{1, 0} ℂ}
  {e : SimpleClass D.Obj ≃ ⋃ t, unitaryColours N k t} (h : IsColourCategory N k D e) (hN : 0 < N)
  {Γ : Plumbing.Graph m} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

include h hN

/-- In it the Reshetikhin–Turaev evaluation of the plumbing link, coloured by the parts of the Kirby
colour of the degrees `c`, is the sum of the surgery formula. -/
theorem isGradedEvaluation_iff (hL : Plumbing.IsChainedLink Γ.graph L)
    (hlk : ∀ i j, Γ.graph.Adj i j → L.sphereLinkingNumber i j = 1) {G : Type}
    {deg : SimpleClass D.Obj → G} {d : Fin m → G} {c : Fin m → ℤ}
    (hdeg : ∀ i a, deg a = d i ↔ (e a : Fin N → ℝ) ∈ unitaryColours N k (c i)) (F : ℂ) :
    IsGradedEvaluation ℂ D.twist deg ⟨L, Γ.weight⟩ d F ↔
      F = unitaryKirbySum N k Γ fun i => unitaryColours N k (c i) :=
  isGradedEvaluation_iff_eq_unitaryKirbySum h.2.2.1 h.2.1 h.2.2.2
    ((isModularTensorCategory_iff ℂ).1 h.1).1 hN hL hlk hdeg

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hp : Γ.IsPlumbingPresentation T o φ)
  (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin m → ℤ)
  (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])

include hp

/-- For even `k` the value is the invariant in this category of the plumbed manifold with the spin
structure of `c`. -/
theorem isStabilisedSpinValue [ConnectedSpace M] {deg : SimpleClass D.Obj → ℤˣ}
    (hdeg : ∀ a t, (e a : Fin N → ℝ) ∈ unitaryColours N k t → deg a = (-1) ^ t)
    {p₀ : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p₀}
    (hσ : ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ φ T i
      ((-1) ^ c i)) :
    IsStabilisedSpinValue ℂ D.twist deg σ (unitaryPlumbingValue N k Γ hΓ hdet c hc) :=
  isStabilisedSpinValue_unitaryPlumbingValue h.2.2.1 h.2.1 h.2.2.2
    ((isModularTensorCategory_iff ℂ).1 h.1).1 hp hΓ hdet hc hN hdeg hσ

/-- For odd `k` the value is the invariant of the plumbed manifold in this category. -/
theorem isStabilisedValue (hk : Odd k) :
    IsStabilisedValue ℂ D.twist o (unitaryPlumbingValue N k Γ hΓ hdet c hc) :=
  isStabilisedValue_unitaryPlumbingValue h.2.2.1 h.2.1 h.2.2.2
    ((isModularTensorCategory_iff ℂ).1 h.1).1 hp hΓ hdet hc hN hk

end IsColourCategory

end Category

/-! ### Surgery chains and stars -/

/-- Surgery chains for `2`, `-3`, `-5` as one or as two integers, `1/2`, `0` and `∞`; the first
integer is the one next to the rest of the link. -/
theorem isSurgeryChain_examples :
    IsSurgeryChain 2 1 [2] ∧ IsSurgeryChain 3 (-1) [-3] ∧ IsSurgeryChain 5 (-1) [-4, 1] ∧
      IsSurgeryChain 1 2 [0, -2] ∧ IsSurgeryChain 0 1 [0] ∧ IsSurgeryChain 1 0 [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩
  all_goals
    rw [← List.mem_tails] at ht
    simp [List.tails] at ht
    rcases ht with rfl | rfl | rfl <;> simp_all [Plumbing.chainPair]

/-- The order of the integers matters. -/
theorem not_isSurgeryChain_reversed : ¬ IsSurgeryChain 5 (-1) [1, -4] := fun h => by
  have := h.2.2
  norm_num [Plumbing.chainPair] at this

/-- The fraction alone does not suffice: the tail `[1, 1]` of `[7, 1, 1]` vanishes. -/
theorem not_isSurgeryChain_zero_tail (p q : ℤ) : ¬ IsSurgeryChain p q [7, 1, 1] := fun h =>
  h.2.1 [1, 1] ⟨[7], rfl⟩ (by simp) (by simp) (by simp [Plumbing.chainPair])

/-- The empty chain stands for `∞` alone, and `0 / 0` has no chain. -/
theorem isSurgeryChain_nil_iff (p q : ℤ) :
    (IsSurgeryChain p q [] ↔ p ≠ 0 ∧ q = 0) ∧ ∀ a, ¬ IsSurgeryChain 0 0 a := by
  refine ⟨⟨fun h => ?_, fun h => ⟨fun e => h.1 (congrArg Prod.fst e), fun t ht _ hne =>
    absurd (List.suffix_nil.1 ht) hne, ?_⟩⟩, fun a h => h.1 rfl⟩
  · have hq : q = 0 := by simpa [Plumbing.chainPair] using h.2.2.symm
    exact ⟨fun hp => h.1 (by simp [hp, hq]), hq⟩
  · simp [Plumbing.chainPair, h.2]

/-- Every coefficient `p / q` in `ℚ ∪ {∞}` has a surgery chain, and `0 / 0` has none. -/
theorem exists_isSurgeryChain_iff (p q : ℤ) : (∃ a, IsSurgeryChain p q a) ↔ (p, q) ≠ 0 :=
  ⟨fun ⟨_, h⟩ => h.1, ComplementaryLemmas.exists_isSurgeryChain⟩

/-- For `q ≠ 0` a chain is an expansion: its continued fraction is `p / q`. -/
theorem isSurgeryChain_iff_chainFraction {p q : ℤ} (hq : q ≠ 0) (a : List ℤ) :
    IsSurgeryChain p q a ↔
      (∀ t, t <:+ a → t ≠ a → t ≠ [] → (Plumbing.chainPair t).1 ≠ 0) ∧
        (Plumbing.chainPair a).2 ≠ 0 ∧ Plumbing.chainFraction a = (p : ℚ) / q := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  constructor
  · rintro ⟨-, ht, he⟩
    have h2 : (Plumbing.chainPair a).2 ≠ 0 := by
      rcases a with _ | ⟨x, l⟩
      · simp [Plumbing.chainPair, hq.symm] at he
      · rcases eq_or_ne l [] with rfl | hl
        · simp [Plumbing.chainPair]
        · exact ht l (List.suffix_cons x l) (List.cons_ne_self x l).symm hl
    refine ⟨ht, h2, ?_⟩
    rw [Plumbing.chainFraction, div_eq_div_iff (Int.cast_ne_zero.2 h2) hq']
    exact_mod_cast (by linear_combination -he : (Plumbing.chainPair a).1 * q = p * _)
  · rintro ⟨ht, h2, he⟩
    rw [Plumbing.chainFraction, div_eq_div_iff (Int.cast_ne_zero.2 h2) hq'] at he
    have he' : (Plumbing.chainPair a).1 * q = p * (Plumbing.chainPair a).2 := by exact_mod_cast he
    exact ⟨fun e => hq (congrArg Prod.snd e), ht, by linear_combination -he'⟩

/-- A slam dunk: `x` before a chain of `p / q`, `p ≠ 0`, is a chain of `x - q / p`. -/
theorem isSurgeryChain_cons {p q : ℤ} {l : List ℤ} (x : ℤ) (h : IsSurgeryChain p q l)
    (hp : p ≠ 0) (hl : (Plumbing.chainPair l).1 ≠ 0) :
    IsSurgeryChain (x * p - q) p (x :: l) := by
  refine ⟨fun e => hp (congrArg Prod.snd e), fun t ht hne ht0 => ?_, ?_⟩
  · rcases List.suffix_cons_iff.1 ht with rfl | ht
    · exact absurd rfl hne
    · rcases eq_or_ne t l with rfl | htl
      · exact hl
      · exact h.2.1 t ht htl ht0
  · simp only [Plumbing.chainPair]
    linear_combination h.2.2

/-- The continued fraction in the form of `SL(2, ℤ)`: its pair is the first column of the product
of the matrices `T^x S`. -/
theorem chainPair_eq_prod (a : List ℤ) :
    Plumbing.chainPair a = ((a.map fun x => !![x, -1; 1, 0]).prod 0 0,
      (a.map fun x => !![x, -1; 1, 0]).prod 1 0) := by
  induction a with
  | nil => simp [Plumbing.chainPair]
  | cons x l ih =>
    simp [Plumbing.chainPair, ih, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- The expansions with all integers at least `2` are surgery chains, of the coefficients greater
than `1`. -/
theorem isSurgeryChain_of_two_le {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) (hne : a ≠ []) :
    IsSurgeryChain (Plumbing.chainPair a).1 (Plumbing.chainPair a).2 a ∧
      0 < (Plumbing.chainPair a).2 ∧ (Plumbing.chainPair a).2 < (Plumbing.chainPair a).1 := by
  have key : ∀ t : List ℤ, (∀ x ∈ t, 2 ≤ x) →
      0 ≤ (Plumbing.chainPair t).2 ∧ (Plumbing.chainPair t).2 < (Plumbing.chainPair t).1 ∧
        (t ≠ [] → 0 < (Plumbing.chainPair t).2) := by
    intro t
    induction t with
    | nil => simp [Plumbing.chainPair]
    | cons x l ih =>
      intro h
      obtain ⟨h1, h2, -⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x (List.mem_cons_self ..)
      simp only [Plumbing.chainPair]
      exact ⟨by linarith, by nlinarith, fun _ => by linarith⟩
  obtain ⟨h1, h2, h3⟩ := key a ha
  refine ⟨⟨fun e => (h1.trans_lt h2).ne' (congrArg Prod.fst e), fun t ht _ _ => ?_, by ring⟩,
    h3 hne, h2⟩
  obtain ⟨k1, k2, -⟩ := key t fun x hx => ha x (ht.subset hx)
  exact (k1.trans_lt k2).ne'

/-- Another value is not a chain of the coefficient. -/
theorem not_isSurgeryChain_sign : ¬ IsSurgeryChain 3 1 [-3] := fun h => by
  have := h.2.2
  norm_num [Plumbing.chainPair] at this

/-- A linking matrix from a table of the edges and the weights. -/
theorem linkingMatrix_eq_table {s : ℕ} (Γ : Plumbing.Graph s) (R : Fin s → Fin s → Bool)
    (w : Fin s → ℤ) (hA : ∀ u v, Γ.graph.Adj u v ↔ R u v = true) (hw : ∀ u, Γ.weight u = w u) :
    Γ.linkingMatrix =
      Matrix.of fun i j => if i = j then w i else if R i j then 1 else 0 := by
  ext i j
  simp [Plumbing.Graph.linkingMatrix, hA, hw]

/-- The one-integer chains of the Poincaré sphere as the surgery on `2`, `-3`, `-5`. -/
theorem isSurgeryChain_poincare : ∀ j : Fin 3,
    IsSurgeryChain (![2, 3, 5] j) (![1, -1, -1] j) (![[2], [-3], [-5]] j) := by
  intro j
  fin_cases j <;>
    refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩
  all_goals
    rcases List.suffix_cons_iff.1 ht with rfl | ht
    · exact absurd rfl hta
    · exact absurd (List.suffix_nil.1 ht) h

/-- The one-integer chains of the Poincaré sphere as the negative definite plumbing. -/
theorem isSurgeryChain_poincare_negative : ∀ j : Fin 3,
    IsSurgeryChain (![2, 3, 5] j) (![-1, -1, -1] j) (![[-2], [-3], [-5]] j) := by
  intro j
  fin_cases j <;>
    refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩
  all_goals
    rcases List.suffix_cons_iff.1 ht with rfl | ht
    · exact absurd rfl hta
    · exact absurd (List.suffix_nil.1 ht) h

/-- The star with central weight `0` and the chains `[2]`, `[-3]`, `[-5]`: the unknot of framing
`0` and three meridians. -/
theorem linkingMatrix_seifertStar :
    (seifertStar 0 isSurgeryChain_poincare).linkingMatrix =
      (!![(0 : ℤ), 1, 1, 1; 1, 2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -5] :
        Matrix (Fin 4) (Fin 4) ℤ) := by
  change (_ : Matrix (Fin 4) (Fin 4) ℤ) = _
  have hA : ∀ u v : Fin 4, (seifertStar 0 isSurgeryChain_poincare).graph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0) := by
    change ∀ u v : Fin 4, (u ≠ v ∧ (_ ∨ _)) ↔ _
    decide
  have hw : ∀ u : Fin 4, (seifertStar 0 isSurgeryChain_poincare).weight u =
      (![0, 2, -3, -5] : Fin 4 → ℤ) u := by
    intro u; fin_cases u <;> rfl
  refine (linkingMatrix_eq_table (s := 4) _ (fun u v => decide (u ≠ v ∧ (u = 0 ∨ v = 0))) _
    (fun u v => by rw [hA]; simp) hw).trans ?_
  decide

/-- The Poincaré sphere with central weight `-1` and the chains `[-2]`, `[-3]`, `[-5]`. -/
theorem linkingMatrix_seifertStar_central :
    (seifertStar (-1) isSurgeryChain_poincare_negative).linkingMatrix =
      (!![(-1 : ℤ), 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -5] :
        Matrix (Fin 4) (Fin 4) ℤ) := by
  change (_ : Matrix (Fin 4) (Fin 4) ℤ) = _
  have hA : ∀ u v : Fin 4, (seifertStar (-1) isSurgeryChain_poincare_negative).graph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0) := by
    change ∀ u v : Fin 4, (u ≠ v ∧ (_ ∨ _)) ↔ _
    decide
  have hw : ∀ u : Fin 4, (seifertStar (-1) isSurgeryChain_poincare_negative).weight u =
      (![-1, -2, -3, -5] : Fin 4 → ℤ) u := by
    intro u; fin_cases u <;> rfl
  refine (linkingMatrix_eq_table (s := 4) _ (fun u v => decide (u ≠ v ∧ (u = 0 ∨ v = 0))) _
    (fun u v => by rw [hA]; simp) hw).trans ?_
  decide

/-- A chain of `-29/7` as two integers. -/
theorem isSurgeryChain_two_terms : ∀ j : Fin 1,
    IsSurgeryChain (![(-29)] j) (![7] j) (![[-4, 7]] j) := by
  intro j
  fin_cases j
  refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩
  rw [← List.mem_tails] at ht
  simp [List.tails] at ht
  rcases ht with rfl | rfl | rfl <;> simp_all [Plumbing.chainPair]

/-- A chain of two integers hangs on the centre by its first. -/
theorem linkingMatrix_seifertStar_chain :
    (seifertStar 0 isSurgeryChain_two_terms).linkingMatrix =
      (!![(0 : ℤ), 1, 0; 1, -4, 1; 0, 1, 7] : Matrix (Fin 3) (Fin 3) ℤ) := by
  change (_ : Matrix (Fin 3) (Fin 3) ℤ) = _
  have hA : ∀ u v : Fin 3, (seifertStar 0 isSurgeryChain_two_terms).graph.Adj u v ↔
      u ≠ v ∧ (u = 1 ∨ v = 1) := by
    change ∀ u v : Fin 3, (u ≠ v ∧ (_ ∨ _)) ↔ _
    decide
  have hw : ∀ u : Fin 3, (seifertStar 0 isSurgeryChain_two_terms).weight u =
      (![0, -4, 7] : Fin 3 → ℤ) u := by
    intro u; fin_cases u <;> rfl
  refine (linkingMatrix_eq_table (s := 3) _ (fun u v => decide (u ≠ v ∧ (u = 1 ∨ v = 1))) _
    (fun u v => by rw [hA]; simp) hw).trans ?_
  decide

/-- Chains of `-29/7` and `5/3`, two integers each. -/
theorem isSurgeryChain_two_legs : ∀ j : Fin 2,
    IsSurgeryChain (![-29, 5] j) (![7, 3] j) (![[-4, 7], [2, 3]] j) := by
  intro j
  fin_cases j <;>
    refine ⟨by simp [Prod.ext_iff], fun t ht hta h => ?_, by norm_num [Plumbing.chainPair]⟩ <;>
    rw [← List.mem_tails] at ht <;>
    simp [List.tails] at ht <;>
    rcases ht with rfl | rfl | rfl <;> simp_all [Plumbing.chainPair]

/-- Two chains of two integers are two legs: equal depths on different legs are not joined to each
other's successors. -/
theorem linkingMatrix_seifertStar_two_legs :
    (seifertStar 1 isSurgeryChain_two_legs).linkingMatrix =
      (!![(1 : ℤ), 1, 0, 1, 0; 1, -4, 1, 0, 0; 0, 1, 7, 0, 0; 1, 0, 0, 2, 1; 0, 0, 0, 1, 3] :
        Matrix (Fin 5) (Fin 5) ℤ) := by
  change (_ : Matrix (Fin 5) (Fin 5) ℤ) = _
  let R : Fin 5 → Fin 5 → Bool := fun u v =>
    (u.val, v.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (0, 3), (3, 0), (3, 4), (4, 3)]
  have hA : ∀ u v : Fin 5, (seifertStar 1 isSurgeryChain_two_legs).graph.Adj u v ↔
      R u v = true := by
    change ∀ u v : Fin 5, (u ≠ v ∧ (_ ∨ _)) ↔ _
    decide
  have hw : ∀ u : Fin 5, (seifertStar 1 isSurgeryChain_two_legs).weight u =
      (![1, -4, 7, 2, 3] : Fin 5 → ℤ) u := by
    intro u; fin_cases u <;> rfl
  refine (linkingMatrix_eq_table (s := 5) _ R _ hA hw).trans ?_
  decide

/-- Both presentations of the Poincaré sphere are homology spheres. -/
theorem det_seifertStar : (seifertStar 0 isSurgeryChain_poincare).linkingMatrix.det.natAbs = 1 ∧
    (seifertStar (-1) isSurgeryChain_poincare_negative).linkingMatrix.det.natAbs = 1 := by
  rw [linkingMatrix_seifertStar, linkingMatrix_seifertStar_central]
  decide

end ChernSimons
