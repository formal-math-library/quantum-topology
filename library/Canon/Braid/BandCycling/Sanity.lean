import Canon.Braid.BandCycling
import Canon.Garside.Cycling
import Canon.Lemmas.Braid.BandCanonicalForm
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Garside.CyclingCanonicalForm
import Canon.Lemmas.Garside.SummitRepresentative

/-!
# Tests for the cycling and the decycling of a braid

The automorphism `τ` shifts the indices of the band generators. The left-canonical form that
the definitions single out is a left-canonical form, and on at least two strands the only one,
so that cycling and decycling are given by the product formulas of Birman, Ko and Lee for
every left-canonical form of the braid. Both are conjugates of the braid, they are the
functions whose graphs are the relations `Garside.IsCycling` and `Garside.IsDecycling`, they
do not lower the infimum and do not raise the supremum, and finitely many cyclings followed by
finitely many decyclings bring a braid into its super summit set. Worked examples on three
strands: a cycling that raises the infimum, a braid whose cycling and decycling differ, a
braid with infimum `1`, where the twist by `δ` matters, and an orbit of period three.
-/

namespace Braid.BandCyclingSanity

open Garside Garside.Summit Braid.BraidGroup Braid.DualThree

variable {n : ℕ}

/-! ### The automorphism `τ` -/

/-- The automorphism `τ` is `X ↦ δ⁻¹ * X * δ`. -/
theorem bandShift_apply (X : BraidGroup n) :
    bandShift n X = (dualGarside n)⁻¹ * X * dualGarside n := by
  simp [bandShift]

/-- Moving a braid past `δ` applies `τ`: `X * δ = δ * τ X`. -/
theorem mul_dualGarside (X : BraidGroup n) :
    X * dualGarside n = dualGarside n * bandShift n X := by
  rw [bandShift_apply]
  group

/-- The automorphism `τ` shifts the indices of a band generator by one: it maps the band
generator of the strands `s < t` to that of the strands `s + 1 < t + 1`. -/
theorem bandShift_band {t s : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    bandShift n (band t s) = band (⟨t.val + 1, ht⟩ : Fin n) ⟨s.val + 1, by omega⟩ := by
  rw [bandShift_apply, ← dualGarside_conj_band h ht]
  group

/-- On three strands `τ` permutes the three band generators in a cycle: the indices are
shifted modulo `3`. -/
theorem bandShift_three :
    bandShift 3 (σ 0 : BraidGroup 3) = σ 1 ∧ bandShift 3 (σ 1 : BraidGroup 3) = band 2 0 ∧
      bandShift 3 (band (2 : Fin 3) 0) = σ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bandShift_apply, dualGarside_inv_conj_σ_zero]
  · rw [bandShift_apply, dualGarside_inv_conj_σ_one]
  · rw [bandShift_apply, ← dualGarside_conj_σ_zero]
    group

/-- The automorphism `τ` is not the identity on three strands, and neither is its inverse
`X ↦ δ * X * δ⁻¹` equal to it. -/
theorem bandShift_three_ne :
    bandShift 3 (σ 0 : BraidGroup 3) ≠ σ 0 ∧
      bandShift 3 (σ 0 : BraidGroup 3) ≠ dualGarside 3 * σ 0 * (dualGarside 3)⁻¹ := by
  rw [bandShift_three.1, dualGarside_conj_σ_zero]
  exact ⟨fun h => σ_zero_ne_σ_one h.symm, fun h => band_two_zero_ne_σ.2 h.symm⟩

/-! ### The left-canonical form that is singled out -/

/-- The pair that the definition singles out is a left-canonical form of the braid, on any
number of strands. -/
theorem isLeftCanonicalForm_bandLeftCanonicalForm (W : BraidGroup n) :
    IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W (bandLeftCanonicalForm W).1
      (bandLeftCanonicalForm W).2 :=
  Classical.choose_spec (exists_isLeftCanonicalForm_band W)

/-- On at least two strands it is the only left-canonical form of the braid. -/
theorem bandLeftCanonicalForm_eq (hn : 2 ≤ n) {W : BraidGroup n} {u : ℤ}
    {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u l) :
    bandLeftCanonicalForm W = (u, l) :=
  choose_isLeftCanonicalForm_band_eq hn h _

/-- Its exponent is the infimum of the braid and its number of factors is the canonical
length, so that the supremum is their sum. -/
theorem bandLeftCanonicalForm_fst (hn : 2 ≤ n) (W : BraidGroup n) :
    (bandLeftCanonicalForm W).1 = inf (bandGenerators n) (dualGarside n) W ∧
      (bandLeftCanonicalForm W).1 + (bandLeftCanonicalForm W).2.length =
        sup (bandGenerators n) (dualGarside n) W :=
  ⟨((dualSummitHyp n hn).inf_eq_of_isLeftCanonicalForm
      (isLeftCanonicalForm_bandLeftCanonicalForm W)).symm,
    ((dualSummitHyp n hn).sup_eq_of_isLeftCanonicalForm
      (isLeftCanonicalForm_bandLeftCanonicalForm W)).symm⟩

/-- The band generator of the strands `2` and `0` on three strands, which is not a product of
Artin generators, is its own left-canonical form. -/
theorem bandLeftCanonicalForm_band_two_zero :
    bandLeftCanonicalForm (band (2 : Fin 3) 0) = (0, [band (2 : Fin 3) 0]) :=
  bandLeftCanonicalForm_eq (by norm_num) (isLeftCanonicalForm_of_mem band_two_zero_mem)

/-! ### The product formulas, for every left-canonical form -/

/-- Cycling moves the first factor to the end, conjugated by `δ ^ u`: for every left-canonical
form `W = δ ^ u * (A * A₂ * ⋯ * Aₖ)`, the cycling of `W` is
`δ ^ u * (A₂ * ⋯ * Aₖ) * (δ ^ u * A * (δ ^ u)⁻¹)`. -/
theorem cycling_eq_of_cons {W A : BraidGroup n} {u : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u (A :: l)) :
    BraidGroup.cycling W =
      dualGarside n ^ u * l.prod * (dualGarside n ^ u * A * (dualGarside n ^ u)⁻¹) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact absurd (eq_nil_of_isLeftCanonicalForm_band (by omega) h) (List.cons_ne_nil _ _)
  · simp only [BraidGroup.cycling, bandLeftCanonicalForm_eq hn h, bandShift,
      mulAut_conj_zpow_apply, inv_zpow', neg_neg]

/-- Decycling moves the last factor to the front, right after `δ ^ u` and conjugated by the
inverse of `δ ^ u`: for every left-canonical form `W = δ ^ u * (A₁ * ⋯ * Aₖ₋₁ * A)`, the
decycling of `W` is `δ ^ u * ((δ ^ u)⁻¹ * A * δ ^ u) * (A₁ * ⋯ * Aₖ₋₁)`. -/
theorem decycling_eq_of_concat {W A : BraidGroup n} {u : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u (l ++ [A])) :
    BraidGroup.decycling W =
      dualGarside n ^ u * ((dualGarside n ^ u)⁻¹ * A * dualGarside n ^ u) * l.prod := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact absurd (eq_nil_of_isLeftCanonicalForm_band (by omega) h) (by simp)
  · simp only [BraidGroup.decycling, bandLeftCanonicalForm_eq hn h, bandShift,
      mulAut_conj_zpow_apply, inv_zpow, inv_inv, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat]

/-- A braid whose left-canonical form has no factor is its own cycling and its own
decycling. -/
theorem cycling_eq_self_of_nil {W : BraidGroup n} {u : ℤ}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u []) :
    BraidGroup.cycling W = W ∧ BraidGroup.decycling W = W := by
  have key : (bandLeftCanonicalForm W).2 = [] := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · exact eq_nil_of_isLeftCanonicalForm_band (by omega)
        (isLeftCanonicalForm_bandLeftCanonicalForm W)
    · rw [bandLeftCanonicalForm_eq hn h]
  rcases hp : bandLeftCanonicalForm W with ⟨v, m⟩
  rw [hp] at key
  subst key
  simp [BraidGroup.cycling, BraidGroup.decycling, hp]

/-- The powers of `δ` are fixed by cycling and by decycling. -/
theorem cycling_dualGarside_zpow (n : ℕ) (u : ℤ) :
    BraidGroup.cycling (dualGarside n ^ u) = dualGarside n ^ u ∧
      BraidGroup.decycling (dualGarside n ^ u) = dualGarside n ^ u :=
  cycling_eq_self_of_nil (u := u) ⟨by simp, List.IsChain.nil, by simp⟩

/-! ### Cycling and decycling are conjugations -/

/-- The cycling of `W = δ ^ u * (A * ⋯)` is the conjugate `T⁻¹ * W * T` of `W` by the first
factor twisted by `δ ^ u`, `T = δ ^ u * A * (δ ^ u)⁻¹`. -/
theorem cycling_eq_conj {W A : BraidGroup n} {u : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u (A :: l)) :
    BraidGroup.cycling W = (dualGarside n ^ u * A * (dualGarside n ^ u)⁻¹)⁻¹ * W *
      (dualGarside n ^ u * A * (dualGarside n ^ u)⁻¹) := by
  rw [cycling_eq_of_cons h]
  conv_rhs => rw [h.2.2, List.prod_cons]
  group

/-- The decycling of `W = δ ^ u * (⋯ * A)` is the conjugate `A * W * A⁻¹` of `W` by its last
factor. -/
theorem decycling_eq_conj {W A : BraidGroup n} {u : ℤ} {l : List (BraidGroup n)}
    (h : IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W u (l ++ [A])) :
    BraidGroup.decycling W = A * W * A⁻¹ := by
  rw [decycling_eq_of_concat h]
  conv_rhs => rw [h.2.2, List.prod_append, List.prod_singleton]
  group

/-- The relation `Garside.IsCycling`, for the band generators and `δ`, is the graph of the
cycling. -/
theorem isCycling_iff (W W' : BraidGroup n) :
    IsCycling (bandGenerators n) (dualGarside n) W W' ↔ W' = BraidGroup.cycling W := by
  constructor
  · rintro (⟨u, hW, rfl⟩ | ⟨u, A, l, hW, rfl⟩)
    · exact (cycling_eq_self_of_nil hW).1.symm
    · exact (cycling_eq_conj hW).symm
  · rintro rfl
    have hW := isLeftCanonicalForm_bandLeftCanonicalForm W
    rcases hp : bandLeftCanonicalForm W with ⟨u, l⟩
    rw [hp] at hW
    cases l with
    | nil => exact Or.inl ⟨u, hW, (cycling_eq_self_of_nil hW).1⟩
    | cons A l => exact Or.inr ⟨u, A, l, hW, cycling_eq_conj hW⟩

/-- The relation `Garside.IsDecycling`, for the band generators and `δ`, is the graph of the
decycling. -/
theorem isDecycling_iff (W W' : BraidGroup n) :
    IsDecycling (bandGenerators n) (dualGarside n) W W' ↔ W' = BraidGroup.decycling W := by
  constructor
  · rintro (⟨u, hW, rfl⟩ | ⟨u, l, A, hW, rfl⟩)
    · exact (cycling_eq_self_of_nil hW).2.symm
    · exact (decycling_eq_conj hW).symm
  · rintro rfl
    have hW := isLeftCanonicalForm_bandLeftCanonicalForm W
    rcases hp : bandLeftCanonicalForm W with ⟨u, l⟩
    rw [hp] at hW
    rcases List.eq_nil_or_concat l with rfl | ⟨l', A, rfl⟩
    · exact Or.inl ⟨u, hW, (cycling_eq_self_of_nil hW).2⟩
    · rw [List.concat_eq_append] at hW
      exact Or.inr ⟨u, l', A, hW, decycling_eq_conj hW⟩

/-- The cycling and the decycling of a braid are conjugates of it. -/
theorem isConj_cycling (W : BraidGroup n) :
    IsConj W (BraidGroup.cycling W) ∧ IsConj W (BraidGroup.decycling W) := by
  constructor
  · rcases (isCycling_iff W _).2 rfl with ⟨u, -, h⟩ | ⟨u, A, l, -, h⟩
    · rw [h]
    · rw [h]
      exact isConj_iff.2 ⟨(dualGarside n ^ u * A * (dualGarside n ^ u)⁻¹)⁻¹, by group⟩
  · rcases (isDecycling_iff W _).2 rfl with ⟨u, -, h⟩ | ⟨u, l, A, -, h⟩
    · rw [h]
    · rw [h]
      exact isConj_iff.2 ⟨A, rfl⟩

/-! ### Infimum, supremum and the super summit set -/

/-- Cycling does not lower the infimum of a braid and does not raise its supremum. -/
theorem inf_le_inf_cycling (hn : 2 ≤ n) (W : BraidGroup n) :
    inf (bandGenerators n) (dualGarside n) W ≤
        inf (bandGenerators n) (dualGarside n) (BraidGroup.cycling W) ∧
      sup (bandGenerators n) (dualGarside n) (BraidGroup.cycling W) ≤
        sup (bandGenerators n) (dualGarside n) W := by
  have h := dualSummitHyp n hn
  have hs := h.isCycling_iff_isCyclingStep.1 ((isCycling_iff W _).2 rfl)
  exact ⟨h.inf_le_of_isCyclingStep hs, h.sup_le_of_isCyclingStep hs⟩

/-- Decycling does not lower the infimum of a braid and does not raise its supremum. -/
theorem inf_le_inf_decycling (hn : 2 ≤ n) (W : BraidGroup n) :
    inf (bandGenerators n) (dualGarside n) W ≤
        inf (bandGenerators n) (dualGarside n) (BraidGroup.decycling W) ∧
      sup (bandGenerators n) (dualGarside n) (BraidGroup.decycling W) ≤
        sup (bandGenerators n) (dualGarside n) W := by
  have h := dualSummitHyp n hn
  have hs := h.isDecycling_iff_isDecyclingStep.1 ((isDecycling_iff W _).2 rfl)
  exact ⟨h.inf_le_of_isDecyclingStep hs, h.sup_le_of_isDecyclingStep hs⟩

/-- Iterated cycling becomes periodic, and so does iterated decycling. -/
theorem exists_iterate_cycling_eq (hn : 2 ≤ n) (W : BraidGroup n) :
    (∃ i j : ℕ, i < j ∧ BraidGroup.cycling^[i] W = BraidGroup.cycling^[j] W) ∧
      ∃ i j : ℕ, i < j ∧ BraidGroup.decycling^[i] W = BraidGroup.decycling^[j] W := by
  have h := dualSummitHyp n hn
  exact ⟨h.exists_iterate_cycling_repeat
      (fun V => h.isCycling_iff_isCyclingStep.1 ((isCycling_iff V _).2 rfl)) W,
    h.exists_iterate_decycling_repeat
      (fun V => h.isDecycling_iff_isDecyclingStep.1 ((isDecycling_iff V _).2 rfl)) W⟩

/-- Cycling a braid until it repeats and then decycling until it repeats gives an element of
the super summit set of the braid: some `d^l (c^j W)` lies in it. -/
theorem exists_iterate_mem_superSummitSet (hn : 2 ≤ n) (W : BraidGroup n) :
    ∃ j l : ℕ, BraidGroup.decycling^[l] (BraidGroup.cycling^[j] W) ∈
      superSummitSet (bandGenerators n) (dualGarside n) W := by
  have h := dualSummitHyp n hn
  have hc : ∀ V : BraidGroup n,
      IsCyclingStep (bandGenerators n) (dualGarside n) V (BraidGroup.cycling V) :=
    fun V => h.isCycling_iff_isCyclingStep.1 ((isCycling_iff V _).2 rfl)
  have hd : ∀ V : BraidGroup n,
      IsDecyclingStep (bandGenerators n) (dualGarside n) V (BraidGroup.decycling V) :=
    fun V => h.isDecycling_iff_isDecyclingStep.1 ((isDecycling_iff V _).2 rfl)
  obtain ⟨i, j, hij, hrep⟩ := h.exists_iterate_cycling_repeat hc W
  obtain ⟨k, l, hkl, hrep'⟩ := h.exists_iterate_decycling_repeat hd (BraidGroup.cycling^[j] W)
  exact ⟨j, l, h.iterate_mem_superSummitSet hc hd hij hrep hkl hrep'⟩

/-! ### Three strands -/

/-- A cycling that raises the infimum: the cycling of `σ 0 * σ 1`, of infimum `0`, is
`σ 1 * σ 0 = δ`, of infimum `1`. Its decycling is `δ` as well. -/
theorem cycling_σ_zero_mul_σ_one :
    BraidGroup.cycling ((σ 0 : BraidGroup 3) * σ 1) = dualGarside 3 ∧
      BraidGroup.decycling ((σ 0 : BraidGroup 3) * σ 1) = dualGarside 3 ∧
      inf (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) = 0 ∧
      inf (bandGenerators 3) (dualGarside 3) (dualGarside 3) = 1 := by
  refine ⟨?_, ?_, (dualSummitHyp 3 (by norm_num)).inf_eq_of_isLeftCanonicalForm
    isLeftCanonicalForm_σ_zero_mul_σ_one, ?_⟩
  · rw [cycling_eq_of_cons isLeftCanonicalForm_σ_zero_mul_σ_one, dualGarside_three]
    simp
  · rw [decycling_eq_of_concat (l := [σ 0]) (A := σ 1) isLeftCanonicalForm_σ_zero_mul_σ_one,
      dualGarside_three]
    simp
  · simpa using dual_inf_dualGarside_zpow (n := 3) (by norm_num) 1

/-- With three factors cycling and decycling differ: the cycling of `σ 0 * σ 0 * σ 1` moves
the first factor to the end and gives `σ 0 * σ 1 * σ 0`, the decycling moves the last factor to
the front and gives `σ 1 * σ 0 * σ 0`. -/
theorem cycling_σ_zero_sq_mul_σ_one :
    BraidGroup.cycling ((σ 0 : BraidGroup 3) * σ 0 * σ 1) = σ 0 * σ 1 * σ 0 ∧
      BraidGroup.decycling ((σ 0 : BraidGroup 3) * σ 0 * σ 1) = σ 1 * σ 0 * σ 0 := by
  constructor
  · rw [cycling_eq_of_cons isLeftCanonicalForm_σ_zero_sq_mul_σ_one]
    simp
  · rw [decycling_eq_of_concat (l := [σ 0, σ 0]) (A := σ 1)
      isLeftCanonicalForm_σ_zero_sq_mul_σ_one]
    simp [mul_assoc]

/-- The cycling of `σ 0 * σ 0 * σ 1` is not its decycling. -/
theorem cycling_ne_decycling :
    BraidGroup.cycling ((σ 0 : BraidGroup 3) * σ 0 * σ 1) ≠
      BraidGroup.decycling ((σ 0 : BraidGroup 3) * σ 0 * σ 1) := by
  rw [cycling_σ_zero_sq_mul_σ_one.1, cycling_σ_zero_sq_mul_σ_one.2]
  exact fun h => σ_zero_mul_σ_one_ne (mul_right_cancel h)

/-- With infimum `1` the moved factor is twisted by `δ`: the cycling of `δ * σ 0` is `δ` times
the band generator of the strands `2` and `0`, which is `τ⁻¹ (σ 0)`, and its decycling is
`δ * σ 1`, where `σ 1 = τ (σ 0)`. -/
theorem cycling_dualGarside_mul_σ_zero :
    BraidGroup.cycling (dualGarside 3 * (σ 0 : BraidGroup 3)) = dualGarside 3 * band (2 : Fin 3) 0 ∧
      BraidGroup.decycling (dualGarside 3 * (σ 0 : BraidGroup 3)) = dualGarside 3 * σ 1 := by
  have hW := isLeftCanonicalForm_dualGarside_zpow_mul 1 (σ_mem_bandGenerators (0 : Fin (3 - 1)))
  rw [zpow_one] at hW
  constructor
  · rw [cycling_eq_of_cons hW, zpow_one, dualGarside_conj_σ_zero]
    simp
  · rw [decycling_eq_of_concat (l := []) hW, zpow_one, dualGarside_inv_conj_σ_zero]
    simp

/-- The cycling of `δ * σ 0` is neither `δ * σ 1`, which the twist by the inverse power of `τ`
would give, nor `δ * σ 0` itself, which no twist would give; and its decycling is not
`δ * band 2 0`. -/
theorem cycling_dualGarside_mul_σ_zero_ne :
    BraidGroup.cycling (dualGarside 3 * (σ 0 : BraidGroup 3)) ≠ dualGarside 3 * σ 1 ∧
      BraidGroup.cycling (dualGarside 3 * (σ 0 : BraidGroup 3)) ≠ dualGarside 3 * σ 0 ∧
      BraidGroup.decycling (dualGarside 3 * (σ 0 : BraidGroup 3)) ≠
        dualGarside 3 * band (2 : Fin 3) 0 := by
  rw [cycling_dualGarside_mul_σ_zero.1, cycling_dualGarside_mul_σ_zero.2]
  exact ⟨fun h => band_two_zero_ne_σ.2 (mul_left_cancel h),
    fun h => band_two_zero_ne_σ.1 (mul_left_cancel h),
    fun h => band_two_zero_ne_σ.2 (mul_left_cancel h).symm⟩

/-- Iterated cycling rewrites the braid in left-canonical form at each step: the cycling
`σ 0 * σ 1 * σ 0` of `σ 0 * σ 0 * σ 1` has the form `δ * σ 1`, so the second cycling of
`σ 0 * σ 0 * σ 1` is `δ * σ 0`. -/
theorem iterate_cycling_σ_zero_sq_mul_σ_one :
    BraidGroup.cycling^[2] ((σ 0 : BraidGroup 3) * σ 0 * σ 1) = dualGarside 3 * σ 0 := by
  have hb : (σ 0 : BraidGroup 3) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
    σ_braid (i := (0 : Fin (3 - 1))) (j := (1 : Fin (3 - 1))) rfl
  have hW := isLeftCanonicalForm_dualGarside_zpow_mul 1 (σ_mem_bandGenerators (1 : Fin (3 - 1)))
  rw [zpow_one] at hW
  rw [Function.iterate_succ_apply, Function.iterate_one, cycling_σ_zero_sq_mul_σ_one.1, hb,
    ← dualGarside_three, cycling_eq_of_cons hW, zpow_one, ← dualGarside_inv_conj_σ_zero,
    List.prod_nil, mul_one]
  group

/-- The cycling orbit of `δ * σ 1` has period three: cycling gives `δ * σ 0`, then
`δ * band 2 0`, then `δ * σ 1` again. -/
theorem iterate_cycling_dualGarside_mul_σ_one :
    BraidGroup.cycling (dualGarside 3 * (σ 1 : BraidGroup 3)) = dualGarside 3 * σ 0 ∧
      BraidGroup.cycling^[2] (dualGarside 3 * (σ 1 : BraidGroup 3)) =
        dualGarside 3 * band (2 : Fin 3) 0 ∧
      BraidGroup.cycling^[3] (dualGarside 3 * (σ 1 : BraidGroup 3)) = dualGarside 3 * σ 1 := by
  have h1 := isLeftCanonicalForm_dualGarside_zpow_mul 1 (σ_mem_bandGenerators (1 : Fin (3 - 1)))
  have h2 := isLeftCanonicalForm_dualGarside_zpow_mul 1 band_two_zero_mem
  rw [zpow_one] at h1 h2
  have e1 : BraidGroup.cycling (dualGarside 3 * (σ 1 : BraidGroup 3)) = dualGarside 3 * σ 0 := by
    rw [cycling_eq_of_cons h1, zpow_one, ← dualGarside_inv_conj_σ_zero, List.prod_nil,
      mul_one]
    group
  have e3 : BraidGroup.cycling (dualGarside 3 * band (2 : Fin 3) 0) = dualGarside 3 * σ 1 := by
    rw [cycling_eq_of_cons h2, zpow_one, ← dualGarside_inv_conj_σ_one, List.prod_nil,
      mul_one]
    group
  refine ⟨e1, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, Function.iterate_one, e1,
      cycling_dualGarside_mul_σ_zero.1]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one, e1,
      cycling_dualGarside_mul_σ_zero.1, e3]

end Braid.BandCyclingSanity
