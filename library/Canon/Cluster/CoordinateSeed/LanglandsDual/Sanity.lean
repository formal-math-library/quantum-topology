import Canon.Cluster.CoordinateSeed.LanglandsDual
import Canon.Cluster.CoordinateSeed.Mutation
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Langlands dual seeds

The Langlands dual keeps the frozen subset, replaces the exchange function by its negative
transpose and the multipliers `d i` by `D / d i`. The number `D` is the least positive integer
that makes all these quotients integers, and for integer multipliers it is their least common
multiple. The dual is the chiral dual of the transposed seed, it commutes with mutations, and it
is an involution on the seeds whose multipliers are positive integers with greatest common
divisor `1`, but not on all seeds. Values are computed on seeds of types `B₂` and `G₂`, on seeds
with the multipliers `(2, 3)`, `(2, 4, 1)` and `(3 / 2, 1)`, and on a seed with a pair of frozen
vertices.
-/

namespace Cluster.CoordinateSeed

section General

variable {I : Type*} [Finite I]

/-- The numerator of a multiplier divides the least common multiple of the numerators. -/
theorem num_dvd_multiplierLcm (s : CoordinateSeed I) (i : I) :
    (s.d i).num.natAbs ∣ s.multiplierLcm :=
  Finset.dvd_lcm (f := id) ((Set.Finite.mem_toFinset _).2 ⟨i, rfl⟩)

/-- On a finite type the least common multiple of the numerators is taken over all vertices. -/
theorem multiplierLcm_eq_lcm [Fintype I] (s : CoordinateSeed I) :
    s.multiplierLcm = Finset.univ.lcm fun i => (s.d i).num.natAbs := by
  classical
  unfold multiplierLcm
  rw [Set.Finite.toFinset_range, Finset.lcm_image]
  rfl

/-- A multiplier times its denominator is its numerator, as a natural number. -/
theorem d_mul_den (s : CoordinateSeed I) (i : I) :
    s.d i * (s.d i).den = ((s.d i).num.natAbs : ℚ) := by
  have h : (((s.d i).num.natAbs : ℤ) : ℚ) = (s.d i).num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.2 (s.d_pos i).le)]
  rw [Rat.mul_den_eq_num, ← h, Int.cast_natCast]

/-- The Langlands dual has the frozen subset of the seed. -/
theorem langlandsDual_frozen (s : CoordinateSeed I) : s.langlandsDual.frozen = s.frozen :=
  rfl

/-- The exchange function of the Langlands dual is the negative transpose. -/
theorem langlandsDual_ε (s : CoordinateSeed I) (i j : I) : s.langlandsDual.ε i j = -s.ε j i :=
  rfl

/-- The exchange function of the double Langlands dual is that of the seed. -/
theorem langlandsDual_langlandsDual_ε (s : CoordinateSeed I) :
    s.langlandsDual.langlandsDual.ε = s.ε := by
  funext i j
  simp [langlandsDual]

/-- The products of the multipliers of the Langlands dual and of the seed at the vertices are all
equal: they are the number `D`. -/
theorem langlandsDual_d_mul_d (s : CoordinateSeed I) (i j : I) :
    s.langlandsDual.d i * s.d i = s.langlandsDual.d j * s.d j := by
  have hi := (s.d_pos i).ne'
  have hj := (s.d_pos j).ne'
  simp only [langlandsDual]
  field_simp

/-- The multipliers of the Langlands dual are positive integers. -/
theorem exists_nat_langlandsDual_d (s : CoordinateSeed I) (i : I) :
    ∃ m : ℕ, 0 < m ∧ s.langlandsDual.d i = m := by
  obtain ⟨c, hc⟩ := s.num_dvd_multiplierLcm i
  have hpos := s.multiplierLcm_pos
  have ha : 0 < (s.d i).num.natAbs := Nat.pos_of_ne_zero fun h => by simp [hc, h] at hpos
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => by simp [hc, h] at hpos
  refine ⟨c * (s.d i).den, Nat.mul_pos hcpos (s.d i).den_pos, ?_⟩
  have hcq : (s.multiplierLcm : ℚ) = (s.d i).num.natAbs * c := by exact_mod_cast hc
  show (s.multiplierLcm : ℚ) / s.d i = _
  rw [div_eq_iff (s.d_pos i).ne']
  push_cast
  linear_combination hcq - (c : ℚ) * s.d_mul_den i

/-- The number `D` is the least positive integer `m` for which all the quotients `m / d i` are
integers. -/
theorem langlandsDual_d_mul_d_le (s : CoordinateSeed I) (i : I) (m : ℕ) (hm : 0 < m)
    (h : ∀ j, ∃ c : ℕ, (m : ℚ) / s.d j = c) : s.langlandsDual.d i * s.d i ≤ m := by
  have hi := (s.d_pos i).ne'
  have hD : s.langlandsDual.d i * s.d i = s.multiplierLcm := by
    show (s.multiplierLcm : ℚ) / s.d i * s.d i = _
    field_simp
  rw [hD]
  have hdvd : s.multiplierLcm ∣ m := by
    refine Finset.lcm_dvd fun a ha => ?_
    obtain ⟨j, rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
    obtain ⟨c, hc⟩ := h j
    rw [div_eq_iff (s.d_pos j).ne'] at hc
    have hc' : m * (s.d j).den = c * (s.d j).num.natAbs := by
      have : (m : ℚ) * (s.d j).den = c * (s.d j).num.natAbs := by
        linear_combination (s.d j).den * hc + (c : ℚ) * s.d_mul_den j
      exact_mod_cast this
    have hcop : Nat.Coprime (s.d j).num.natAbs (s.d j).den := (s.d j).reduced
    exact hcop.dvd_of_dvd_mul_right (Dvd.intro_left c hc'.symm)
  exact_mod_cast Nat.le_of_dvd hm hdvd

/-- For positive integer multipliers, the multipliers of the Langlands dual are the quotients
`D / d i` of the least common multiple `D` of the multipliers. -/
theorem langlandsDual_d_of_nat [Fintype I] (s : CoordinateSeed I) (n : I → ℕ)
    (h : ∀ i, s.d i = n i) (i : I) :
    s.langlandsDual.d i = (Finset.univ.lcm n : ℕ) / (n i : ℚ) := by
  show (s.multiplierLcm : ℚ) / s.d i = _
  rw [h i, s.multiplierLcm_eq_lcm]
  congr 3
  funext j
  rw [h j, Rat.num_natCast, Int.natAbs_natCast]

/-- If all multipliers are `1`, the seed is its own Langlands dual. -/
theorem langlandsDual_eq_self (s : CoordinateSeed I) (h : ∀ i, s.d i = 1) :
    s.langlandsDual = s := by
  have := Fintype.ofFinite I
  refine CoordinateSeed.ext rfl ?_ ?_
  · funext i j
    have h1 := s.skew j i
    rw [h i, h j, div_one, div_one] at h1
    rw [langlandsDual_ε, h1, neg_neg]
  · funext i
    rw [s.langlandsDual_d_of_nat (fun _ => 1) (fun j => by rw [h j, Nat.cast_one]) i, h i]
    have : (Finset.univ.lcm fun _ : I => (1 : ℕ)) = 1 :=
      Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => dvd_rfl)
    rw [this, Nat.cast_one, div_one]

/-- On the seeds whose multipliers are positive integers with greatest common divisor `1`, the
Langlands dual is an involution. -/
theorem langlandsDual_langlandsDual [Fintype I] (s : CoordinateSeed I) (n : I → ℕ)
    (h : ∀ i, s.d i = n i) (hg : Finset.univ.gcd n = 1) : s.langlandsDual.langlandsDual = s := by
  set L := Finset.univ.lcm n with hL
  have hn : ∀ i, n i ∣ L := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hnpos : ∀ i, 0 < n i := fun i => by
    have := s.d_pos i
    rw [h i] at this
    exact_mod_cast this
  have hd : ∀ i, s.langlandsDual.d i = ((L / n i : ℕ) : ℚ) := fun i => by
    rw [s.langlandsDual_d_of_nat n h i, Nat.cast_div (hn i) (Nat.cast_ne_zero.2 (hnpos i).ne')]
  have hLL : Finset.univ.lcm (fun i => L / n i) = L := by
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ => Nat.div_dvd_of_dvd (hn i)) ?_
    have h1 : L ∣ Finset.univ.gcd fun i => Finset.univ.lcm (fun i => L / n i) * n i := by
      refine Finset.dvd_gcd fun i _ => ?_
      have h2 : L / n i ∣ Finset.univ.lcm (fun i => L / n i) :=
        Finset.dvd_lcm (Finset.mem_univ i)
      calc L = L / n i * n i := (Nat.div_mul_cancel (hn i)).symm
        _ ∣ _ := Nat.mul_dvd_mul_right h2 _
    rwa [Finset.gcd_mul_left, hg, mul_one, normalize_eq] at h1
  refine CoordinateSeed.ext rfl s.langlandsDual_langlandsDual_ε ?_
  funext i
  have hLpos : (L : ℚ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h0 => ?_
    obtain ⟨j, -, hj⟩ := Finset.lcm_eq_zero_iff.1 (hL ▸ h0)
    exact (hnpos j).ne' hj
  have hni : (n i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hnpos i).ne'
  rw [s.langlandsDual.langlandsDual_d_of_nat (fun i => L / n i) hd i, hLL, h i,
    Nat.cast_div (hn i) hni]
  field_simp

/-- The transposed seed `i^t = (I, I₀, ε^t, d^t)`, with `ε^t i j = ε j i` and `d^t i = D / d i`. -/
noncomputable def transposed (s : CoordinateSeed I) : CoordinateSeed I where
  frozen := s.frozen
  ε i j := s.ε j i
  d i := s.multiplierLcm / s.d i
  integral i j hij := s.integral j i fun h => hij h.symm
  d_pos i := div_pos (Nat.cast_pos.2 s.multiplierLcm_pos) (s.d_pos i)
  skew i j := by
    have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have hD : (s.multiplierLcm : ℚ) ≠ 0 := (Nat.cast_pos.2 s.multiplierLcm_pos).ne'
    have h := s.skew i j
    field_simp at h ⊢
    linear_combination h

/-- The chiral dual seed `i^o = (I, I₀, ε^o, d^o)`, with `ε^o i j = -ε i j` and `d^o i = d i`. -/
def chiralDual (s : CoordinateSeed I) : CoordinateSeed I where
  frozen := s.frozen
  ε i j := -s.ε i j
  d := s.d
  integral i j hij := by
    obtain ⟨n, hn⟩ := s.integral i j hij
    exact ⟨-n, by rw [hn, Int.cast_neg]⟩
  d_pos := s.d_pos
  skew i j := by rw [neg_div, neg_div, s.skew i j]

/-- The Langlands dual is the chiral dual of the transposed seed. -/
theorem langlandsDual_eq_chiralDual_transposed (s : CoordinateSeed I) :
    s.langlandsDual = s.transposed.chiralDual :=
  rfl

/-- The Langlands dual is the transposed seed of the chiral dual. -/
theorem langlandsDual_eq_transposed_chiralDual (s : CoordinateSeed I) :
    s.langlandsDual = s.chiralDual.transposed :=
  rfl

omit [Finite I] in
/-- The mutated exchange function of the negative transpose is the negative transpose of the
mutated exchange function. -/
theorem mutateExchange_neg_transpose [DecidableEq I] (ε : I → I → ℚ) (k i j : I) :
    mutateExchange (fun i j => -ε j i) k i j = -mutateExchange ε k j i := by
  simp only [mutateExchange]
  by_cases hc : i = k ∨ j = k
  · rw [if_pos hc, if_pos hc.symm]
  · rw [if_neg hc, if_neg (show ¬(j = k ∨ i = k) from fun h => hc h.symm)]
    have hiff : 0 < -ε k i * -ε j k ↔ 0 < ε j k * ε k i := by rw [neg_mul_neg, mul_comm]
    by_cases hp : 0 < ε j k * ε k i
    · rw [if_pos (hiff.2 hp), if_pos hp, abs_neg]
      rcases mul_pos_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos ha, abs_of_pos hb]
        ring
      · rw [abs_of_neg ha, abs_of_neg hb]
        ring
    · rw [if_neg fun h => hp (hiff.1 h), if_neg hp]

/-- The Langlands duality is compatible with mutations: the Langlands dual of the mutation in
the direction `k` is the mutation of the Langlands dual in the direction `k`. -/
theorem langlandsDual_mutate [DecidableEq I] (s : CoordinateSeed I) (k : I) (hk : k ∉ s.frozen) :
    (s.mutate k hk).langlandsDual = s.langlandsDual.mutate k hk := by
  refine CoordinateSeed.ext rfl ?_ rfl
  funext i j
  exact (mutateExchange_neg_transpose s.ε k i j).symm

end General

section Examples

/-- The seed of type `B₂` with the multipliers `(2, 1)`. -/
def seedTypeB2 : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε i j := (!![0, 1; -2, 0] i j : ℤ)
  d := ![2, 1]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `G₂` with the multipliers `(1, 3)`. -/
def seedTypeG2 : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε i j := (!![0, 3; -1, 0] i j : ℤ)
  d := ![1, 3]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed with the multipliers `(2, 3)`. -/
def seedTwoThree : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε i j := (!![0, 3; -2, 0] i j : ℤ)
  d := ![2, 3]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- A seed with the multipliers `(2, 4, 1)`, whose least common multiple `4` is not their
product `8`. -/
def seedTwoFourOne : CoordinateSeed (Fin 3) where
  frozen := ∅
  ε i j := (!![0, 2, 0; -1, 0, 0; 0, 0, 0] i j : ℤ)
  d := ![2, 4, 1]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i <;> simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- A seed with the multipliers `(3 / 2, 1)`, which are not all integers. -/
def seedThreeHalves : CoordinateSeed (Fin 2) where
  frozen := ∅
  ε i j := (!![0, 2; -3, 0] i j : ℤ)
  d := ![3 / 2, 1]
  integral i j _ := ⟨_, rfl⟩
  d_pos i := by
    fin_cases i
    · norm_num
    · simp
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- A seed with the frozen vertices `1` and `2` and the half-integer entry `1 / 2` at them. -/
def seedFrozenPair : CoordinateSeed (Fin 3) where
  frozen := {1, 2}
  ε := !![0, -1, 1; 1, 0, 1 / 2; -1, -1 / 2, 0]
  d _ := 1
  integral i j hij := by
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact absurd ⟨by simp, by simp⟩ hij
    · exact ⟨-1, by simp⟩
    · exact absurd ⟨by simp, by simp⟩ hij
    · exact ⟨0, by simp⟩
  d_pos _ := one_pos
  skew i j := by
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The seed with one vertex and the multiplier `2`. -/
def seedOneVertexTwo : CoordinateSeed (Fin 1) where
  frozen := ∅
  ε _ _ := 0
  d _ := 2
  integral _ _ _ := ⟨0, by simp⟩
  d_pos _ := two_pos
  skew _ _ := by simp

/-- The Langlands dual of the seed of type `B₂` has the exchange matrix of type `C₂`. -/
theorem langlandsDual_typeB2_ε (i j : Fin 2) :
    seedTypeB2.langlandsDual.ε i j = (!![0, 2; -1, 0] i j : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [langlandsDual, seedTypeB2]

/-- The Langlands dual of the seed of type `B₂` has the multipliers `(1, 2)`. -/
theorem langlandsDual_typeB2_d : seedTypeB2.langlandsDual.d = ![1, 2] := by
  funext i
  rw [seedTypeB2.langlandsDual_d_of_nat ![2, 1] (fun j => by fin_cases j <;> simp [seedTypeB2]) i]
  have h : (Finset.univ.lcm ![2, 1] : ℕ) = 2 := by decide
  rw [h]
  fin_cases i <;> simp

/-- The seed of type `B₂` is not its own Langlands dual. -/
theorem langlandsDual_typeB2_ne : seedTypeB2.langlandsDual ≠ seedTypeB2 := fun h => by
  have h1 := congrFun (congrArg CoordinateSeed.d h) 0
  rw [langlandsDual_typeB2_d] at h1
  simp [seedTypeB2] at h1

/-- The Langlands dual of the seed of type `G₂` has the transposed exchange matrix, up to sign. -/
theorem langlandsDual_typeG2_ε (i j : Fin 2) :
    seedTypeG2.langlandsDual.ε i j = (!![0, 1; -3, 0] i j : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [langlandsDual, seedTypeG2]

/-- The Langlands dual of the seed of type `G₂` has the multipliers `(3, 1)`. -/
theorem langlandsDual_typeG2_d : seedTypeG2.langlandsDual.d = ![3, 1] := by
  funext i
  rw [seedTypeG2.langlandsDual_d_of_nat ![1, 3] (fun j => by fin_cases j <;> simp [seedTypeG2]) i]
  have h : (Finset.univ.lcm ![1, 3] : ℕ) = 3 := by decide
  rw [h]
  fin_cases i <;> simp

/-- For the multipliers `(2, 3)` the number `D` is `6` and the dual multipliers are `(3, 2)`. -/
theorem langlandsDual_twoThree_d : seedTwoThree.langlandsDual.d = ![3, 2] := by
  funext i
  rw [seedTwoThree.langlandsDual_d_of_nat ![2, 3] (fun j => by fin_cases j <;> simp [seedTwoThree]) i]
  have h : (Finset.univ.lcm ![2, 3] : ℕ) = 6 := by decide
  rw [h]
  fin_cases i <;> simp <;> norm_num

/-- For the multipliers `(2, 4, 1)` the number `D` is `4`, not the product `8`, and the dual
multipliers are `(2, 1, 4)`. -/
theorem langlandsDual_twoFourOne_d : seedTwoFourOne.langlandsDual.d = ![2, 1, 4] := by
  funext i
  rw [seedTwoFourOne.langlandsDual_d_of_nat ![2, 4, 1]
    (fun j => by fin_cases j <;> simp [seedTwoFourOne]) i]
  have h : (Finset.univ.lcm ![2, 4, 1] : ℕ) = 4 := by decide
  rw [h]
  fin_cases i <;> norm_num

/-- For the multipliers `(3 / 2, 1)`, outside the source's integer multipliers, the number `D` is
the least common multiple `3` of the numerators and the dual multipliers are `(2, 3)`. -/
theorem langlandsDual_threeHalves_d : seedThreeHalves.langlandsDual.d = ![2, 3] := by
  have h : seedThreeHalves.multiplierLcm = 3 := by
    rw [multiplierLcm_eq_lcm]
    have h1 : (fun i => (seedThreeHalves.d i).num.natAbs) = ![3, 1] := by
      funext i
      fin_cases i
      · show ((3 / 2 : ℚ)).num.natAbs = 3
        have h2 : ((3 : ℚ) / 2).num = 3 := by
          have := Rat.num_div_eq_of_coprime (a := 3) (b := 2) (by norm_num) (by decide)
          simpa using this
        rw [h2]
        rfl
      · show ((1 : ℚ)).num.natAbs = 1
        simp
    rw [h1]
    decide
  funext i
  show (seedThreeHalves.multiplierLcm : ℚ) / seedThreeHalves.d i = _
  rw [h]
  fin_cases i <;> simp [seedThreeHalves]

/-- The Langlands dual of a seed with frozen vertices has the same frozen vertices. -/
theorem langlandsDual_frozenPair_frozen : seedFrozenPair.langlandsDual.frozen = {1, 2} :=
  rfl

/-- The Langlands dual keeps a half-integer entry at a pair of frozen vertices, up to
transposition and sign. -/
theorem langlandsDual_frozenPair_ε : seedFrozenPair.langlandsDual.ε 1 2 = 1 / 2 := by
  simp [langlandsDual, seedFrozenPair]
  norm_num

/-- The Langlands dual is not an involution on the seed with one vertex and the multiplier `2`,
whose multipliers have the greatest common divisor `2`: the double dual has the multiplier `1`. -/
theorem langlandsDual_langlandsDual_oneVertexTwo_ne :
    seedOneVertexTwo.langlandsDual.langlandsDual ≠ seedOneVertexTwo := fun h => by
  have h0 : seedOneVertexTwo.langlandsDual.d = fun _ => ((1 : ℕ) : ℚ) := by
    funext i
    rw [seedOneVertexTwo.langlandsDual_d_of_nat (fun _ => 2) (fun _ => by simp [seedOneVertexTwo]) i]
    have h : (Finset.univ.lcm fun _ : Fin 1 => (2 : ℕ)) = 2 := by decide
    rw [h]
    norm_num
  have h1 : seedOneVertexTwo.langlandsDual.langlandsDual.d 0 = 1 := by
    rw [seedOneVertexTwo.langlandsDual.langlandsDual_d_of_nat (fun _ => 1)
      (fun j => congrFun h0 j) 0]
    have h : (Finset.univ.lcm fun _ : Fin 1 => (1 : ℕ)) = 1 := by decide
    rw [h]
    norm_num
  rw [h] at h1
  simp [seedOneVertexTwo] at h1

end Examples

end Cluster.CoordinateSeed
