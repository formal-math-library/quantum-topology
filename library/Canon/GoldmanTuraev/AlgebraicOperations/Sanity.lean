/-
Tests for the operations on series of cyclic words.
-/
import Canon.GoldmanTuraev.AlgebraicOperations
import Canon.Lemmas.GoldmanTuraev.Centre.Center
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.GoldmanTuraev.Necklace.Jacobi

/-!
# Tests for the necklace bracket and the divergence cobracket

* Both have degree `-1`.
* Both are given on cyclic words by the formula for any word in them, so the chosen word does
  not matter.
* The bracket is minus the bracket of the double bracket of Kirillov, Kostant and Souriau and the
  cobracket is minus its divergence, by the formulas for words.
* The bracket is antisymmetric and satisfies the Jacobi identity, the powers of a letter and of
  `x₀ = -(x₁ + ⋯ + xₙ)` are central, and the cobracket takes values in antisymmetric tensors.
* The centre is spanned by the classes of series in one letter and of series in their sum, and
  the bracket with a word is the class of the action of a tangential derivation on that word.
* Values: on words in two and three letters.
-/

noncomputable section

namespace GoldmanTuraev.AlgebraicOperationsSanity

open Finset KV

variable {K : Type*} [Field K] {n : ℕ}

/-- A sum over a list of the first naturals is a sum over a finite set. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i :=
  rfl

/-- The bracket of two cyclic words may be read on any of their words. -/
theorem necklaceBracket_word (z w : List (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket (Pi.single (↑z) (1 : K)) (Pi.single (↑w) 1) c = wordBracket z w c :=
  necklaceBracket_single z w c

/-- The cobracket of a cyclic word may be read on any of its words. -/
theorem divCobracket_word (z : List (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    divCobracket (Pi.single (↑z) (1 : K)) cd = wordCobracket z cd :=
  divCobracket_single z cd

/-- An extended bracket has degree `-1`: it has no part of another length. -/
theorem extendBracket_of_length (β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K)
    (u v c : Cycle (Fin n)) (h : u.length + v.length ≠ c.length + 1) :
    extendBracket β (Pi.single u 1) (Pi.single v 1) c = 0 := by
  rw [extendBracket_single, if_neg h]

/-- On words the bracket is the formula for the double bracket, folded to cyclic words: the
sum over the places `j` of `z` and `k` of `w` with the same letter. -/
theorem necklaceBracket_eq_kks (z w : List (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket (Pi.single (↑z) (1 : K)) (Pi.single (↑w) 1) c =
      ∑ j ∈ range z.length, ∑ k ∈ range w.length, if z[j]? = w[k]? then
        (if (↑(w.take k ++ z.drop (j + 1) ++ z.take (j + 1) ++ w.drop (k + 1)) :
              Cycle (Fin n)) = c then 1 else 0) -
          (if (↑(w.take k ++ z.drop j ++ z.take j ++ w.drop (k + 1)) :
              Cycle (Fin n)) = c then (1 : K) else 0)
      else 0 := by
  rw [necklaceBracket_single]
  unfold wordBracket
  simp only [sum_map_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hj hk
  simp only [List.rotate_eq_drop_append_take hj.le, List.rotate_eq_drop_append_take hk.le,
    List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hk, List.cons_append,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, Option.some.injEq]
  by_cases hxy : z[j] = w[k]
  · rw [if_pos hxy, if_pos hxy]
    have h1 : (↑(w.take k ++ z.drop (j + 1) ++ z.take (j + 1) ++ w.drop (k + 1)) : Cycle (Fin n)) =
        ↑((z.drop (j + 1) ++ z.take j) ++ z[j] :: (w.drop (k + 1) ++ w.take k)) := by
      refine Cycle.coe_eq_coe.2 ?_
      rw [List.append_assoc, List.append_assoc]
      refine List.isRotated_append.trans ?_
      simp only [List.take_succ_eq_append_getElem hj, List.append_assoc, List.cons_append,
        List.nil_append]
      rfl
    have h2 : (↑(w.take k ++ (z[j] :: z.drop (j + 1)) ++ z.take j ++ w.drop (k + 1)) :
          Cycle (Fin n)) =
        ↑(z[j] :: ((z.drop (j + 1) ++ z.take j) ++ (w.drop (k + 1) ++ w.take k))) := by
      refine Cycle.coe_eq_coe.2 ?_
      rw [List.append_assoc, List.append_assoc]
      refine List.isRotated_append.trans ?_
      simp only [List.append_assoc, List.cons_append]
      rfl
    rw [h1, h2]
  · rw [if_neg hxy, if_neg hxy]

/-- On a word the cobracket is minus the divergence formula: the sum over the places `j < k` with
the same letter of two wedges, where `a ∧ b` is `a ⊗ b - b ⊗ a`. -/
theorem divCobracket_eq_neg_div (z : List (Fin n)) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    let wedge := fun a b : List (Fin n) =>
      (if ((↑a : Cycle (Fin n)), (↑b : Cycle (Fin n))) = cd then (1 : K) else 0) -
        (if ((↑b : Cycle (Fin n)), (↑a : Cycle (Fin n))) = cd then 1 else 0)
    divCobracket (Pi.single (↑z) (1 : K)) cd =
      ∑ k ∈ range z.length, ∑ j ∈ range k, if z[j]? = z[k]? then
        wedge ((z.take k).drop j) (z.drop (k + 1) ++ z.take j) +
          wedge (z.drop k ++ z.take j) ((z.take k).drop (j + 1))
      else 0 := by
  intro wedge
  rw [divCobracket_single]
  unfold wordCobracket
  set F₁ := fun j k => if z[j]? = z[k]? then
    wedge ((z.take k).drop j) (z.drop (k + 1) ++ z.take j) else 0 with hF₁
  set F₂ := fun j k => if z[j]? = z[k]? then
    wedge (z.drop k ++ z.take j) ((z.take k).drop (j + 1)) else 0 with hF₂
  have rhs : (∑ k ∈ range z.length, ∑ j ∈ range k, if z[j]? = z[k]? then
        wedge ((z.take k).drop j) (z.drop (k + 1) ++ z.take j) +
          wedge (z.drop k ++ z.take j) ((z.take k).drop (j + 1))
      else 0) = ∑ j ∈ range z.length, ((∑ t ∈ range (z.length - 1 - j), F₁ j (j + 1 + t)) +
        ∑ u ∈ range j, F₂ u j) := by
    have hswap : ∑ j ∈ range z.length, ∑ t ∈ range (z.length - 1 - j), F₁ j (j + 1 + t) =
        ∑ k ∈ range z.length, ∑ j ∈ range k, F₁ j k := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨p.1 + 1 + p.2, p.1⟩) (fun p => ⟨p.2, p.1 - p.2 - 1⟩) ?_ ?_ ?_
        ?_ fun _ _ => rfl
      all_goals
        rintro ⟨a, b⟩ h
        simp [Sigma.ext_iff] at h ⊢
        omega
    rw [sum_add_distrib, hswap, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hF₁, hF₂]
    split_ifs <;> simp
  rw [rhs]
  simp only [sum_map_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [List.rotate_eq_drop_append_take hj.le, List.drop_eq_getElem_cons hj,
    List.cons_append]
  have hlen : (z.drop (j + 1) ++ z.take j).length = (z.length - 1 - j) + j := by
    simp
    omega
  rw [hlen]
  refine (Finset.sum_range_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have ht' : t < (z.drop (j + 1)).length := by simp; omega
    have hk : j + 1 + t < z.length := by omega
    simp only [hF₁, List.getElem?_append_left ht', List.getElem?_drop,
      List.getElem?_eq_getElem hj, eq_comm (a := z[j + 1 + t]?),
      List.take_append_of_le_length ht'.le]
    have h1 : z[j] :: (z.drop (j + 1)).take t = (z.take (j + 1 + t)).drop j := by
      rw [List.drop_take, show j + 1 + t - j = t + 1 by omega, List.drop_eq_getElem_cons hj,
        List.take_succ_cons]
    have h2 : (z.drop (j + 1) ++ z.take j).drop (t + 1) =
        z.drop (j + 1 + t + 1) ++ z.take j := by
      rw [List.drop_append_of_le_length (Nat.succ_le_of_lt ht'), List.drop_drop]
      rfl
    rw [h1, h2]
  · refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    have hl : (z.drop (j + 1)).length = z.length - 1 - j := by simp; omega
    have hle : (z.drop (j + 1)).length ≤ z.length - 1 - j + u := by omega
    simp only [hF₂, List.getElem?_append_right hle, hl, Nat.add_sub_cancel_left,
      List.getElem?_take_of_lt hu, List.getElem?_eq_getElem hj]
    have h1 : (z.drop (j + 1) ++ z.take j).take (z.length - 1 - j + u) =
        z.drop (j + 1) ++ z.take u := by
      rw [List.take_append, hl, Nat.add_sub_cancel_left, List.take_take, min_eq_left hu.le,
        List.take_of_length_le hle]
    have h2 : (z.drop (j + 1) ++ z.take j).drop (z.length - 1 - j + u + 1) =
        (z.take j).drop (u + 1) := by
      rw [List.drop_append, hl, List.drop_of_length_le (by omega), List.nil_append,
        show z.length - 1 - j + u + 1 - (z.length - 1 - j) = u + 1 by omega]
    rw [h1, h2, ← List.cons_append, ← List.drop_eq_getElem_cons hj]

/-- The bracket is antisymmetric on words. -/
theorem wordBracket_antisymm (z w : List (Fin n)) (c : Cycle (Fin n)) :
    wordBracket (K := K) w z c = -wordBracket z w c := by
  unfold wordBracket
  simp only [sum_map_range]
  rw [← sum_neg_distrib]
  refine Finset.sum_comm.trans (sum_congr rfl fun j _ => ?_)
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases z.rotate j with - | ⟨x, A⟩ <;> rcases w.rotate k with - | ⟨y, B⟩ <;>
    simp only [neg_zero]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_pos]
    have h1 : (↑(x :: (B ++ A)) : Cycle (Fin n)) = ↑(A ++ x :: B) :=
      Cycle.coe_eq_coe.2 (List.isRotated_append (l := x :: B) (l' := A))
    have h2 : (↑(B ++ x :: A) : Cycle (Fin n)) = ↑(x :: (A ++ B)) :=
      Cycle.coe_eq_coe.2 (List.isRotated_append (l := B) (l' := x :: A))
    rw [h1, h2, neg_sub]
  · rw [if_neg hxy, if_neg (Ne.symm hxy), neg_zero]

/-- The necklace bracket is antisymmetric. -/
theorem necklaceBracket_antisymm (a b : CyclicSeries K (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket b a c = -necklaceBracket a b c := by
  unfold necklaceBracket extendBracket
  rw [← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [show c.length + 2 - 1 - p = c.length + 1 - p by omega,
    show c.length + 1 - (c.length + 1 - p) = p by omega, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun v _ => by dsimp only; rw [wordBracket_antisymm]; ring

/-- The powers of a letter are central. -/
theorem necklaceBracket_power (x : Fin n) (m : ℕ) (b : CyclicSeries K (Fin n)) :
    necklaceBracket (Pi.single (↑(List.replicate m x)) (1 : K)) b = 0 := by
  have hz : ∀ (w : List (Fin n)) (c : Cycle (Fin n)),
      wordBracket (K := K) (List.replicate m x) w c = 0 := fun w c => by
    refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
    rw [List.mem_range, List.length_replicate] at hj
    refine List.sum_eq_zero fun t' ht' => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht'
    rw [List.rotate_replicate]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hj)
    rcases w.rotate k with - | ⟨y, B⟩
    · rfl
    simp only [List.replicate_succ]
    by_cases h1 : x = y
    · rw [if_pos h1]
      have h : (↑(x :: (List.replicate (0 + m) x ++ B)) : Cycle (Fin n)) =
          ↑(List.replicate (0 + m) x ++ x :: B) := by
        rw [List.append_cons, ← List.replicate_succ', List.replicate_succ, List.cons_append]
      rw [h, sub_self]
    · rw [if_neg h1]
  funext c
  unfold necklaceBracket extendBracket
  refine sum_eq_zero fun p _ => sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  by_cases hu : u = ↑(List.replicate m x)
  · subst hu
    obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate (List.replicate m x)
    dsimp only
    rw [hi, List.rotate_replicate, hz, mul_zero]
  · rw [Pi.single_eq_of_ne (M := fun _ => K) hu, zero_mul, zero_mul]

/-- The bracket satisfies the Jacobi identity on all series: bracketing with a series is a
derivation of the bracket. -/
theorem necklaceBracket_lie [CharZero K] (a b c : CyclicSeries K (Fin n)) :
    necklaceBracket a (necklaceBracket b c) =
      necklaceBracket (necklaceBracket a b) c + necklaceBracket b (necklaceBracket a c) :=
  necklaceBracket_jacobi a b c

/-- The powers of `x₀ = -(x₁ + ⋯ + xₙ)` are central on both sides. -/
theorem necklaceBracket_zero_letter_pow [CharZero K] (m : ℕ) (a : CyclicSeries K (Fin n)) :
    necklaceBracket (Ass.cyclicClass ((-∑ i, Ass.gen i : Ass K (Fin n)) ^ m)) a = 0 ∧
      necklaceBracket a (Ass.cyclicClass ((-∑ i, Ass.gen i : Ass K (Fin n)) ^ m)) = 0 :=
  necklaceBracket_neg_sum_gen_pow m a

/-- The centre: the series with zero bracket with all series are the classes of
`∑ i, hᵢ(xᵢ) - h₀(∑ i, xᵢ)` for power series `hᵢ` and `h₀`. -/
theorem necklaceBracket_centre [CharZero K] (j : CyclicSeries K (Fin n)) :
    (∀ a, necklaceBracket a j = 0) ↔
      ∃ (h : Fin n → PowerSeries K) (h₀ : PowerSeries K), j = Ass.cyclicClass
        ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ (∑ i, Ass.gen i)) :=
  ⟨exists_eq_of_forall_necklaceBracket_eq_zero j,
    fun ⟨h, h₀, e⟩ a => e ▸ necklaceBracket_sum_evalSeries_eq_zero h h₀ a⟩

/-- The bracket with a series comes from an action on the algebra of series: on the class of a
word it is the class of the value at that word of the tangential derivation given by the cyclic
gradient of the series, and this derivation kills the sum of the letters. -/
theorem necklaceBracket_derivation (z : List (Fin n)) (j : CyclicSeries K (Fin n)) :
    necklaceBracket (Pi.single (↑z) 1) j =
        Ass.cyclicClass (tupleDer (cyclicGradient j) (z.map Ass.gen).prod) ∧
      ∑ i, (Ass.gen i * cyclicGradient j i - cyclicGradient j i * Ass.gen i) = 0 :=
  ⟨necklaceBracket_single_left z j, sum_commutator_cyclicGradient j⟩

/-- With three letters `|(x + y)²|` is not central, where `|(x + y + z)²|` is: its bracket with
`|x z|` has the coefficient `2` on `|y x z|`, twice that of `{|x y|, |x z|}`. -/
theorem necklaceBracket_two_of_three (c : Cycle (Fin 3)) :
    necklaceBracket (Pi.single (↑([0, 0] : List (Fin 3)) : Cycle (Fin 3)) (1 : ℚ) +
        (2 : ℚ) • Pi.single (↑([0, 1] : List (Fin 3)) : Cycle (Fin 3)) 1 + Pi.single (↑([1, 1] : List (Fin 3)) : Cycle (Fin 3)) 1)
      (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1) c =
      2 * necklaceBracket (Pi.single (↑([0, 1] : List (Fin 3)) : Cycle (Fin 3)) (1 : ℚ))
        (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1) c := by
  have h0 := congrFun (necklaceBracket_power (K := ℚ) (0 : Fin 3) 2
    (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1)) c
  have h1 := congrFun (necklaceBracket_power (K := ℚ) (1 : Fin 3) 2
    (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1)) c
  simp only [List.replicate_succ, List.replicate_zero, Pi.zero_apply] at h0 h1
  simp only [← necklaceBracketLinear_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [h0, h1, zero_add, add_zero]

/-- The cobracket takes values in antisymmetric tensors. -/
theorem divCobracket_swap (a : CyclicSeries K (Fin n)) (c d : Cycle (Fin n)) :
    divCobracket a (d, c) = -divCobracket a (c, d) := by
  unfold divCobracket extendCobracket
  rw [← sum_neg_distrib, show d.length + c.length + 1 = c.length + d.length + 1 by omega]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_neg]
  congr 1
  unfold wordCobracket
  simp only [sum_map_range]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases (cycleWord u).rotate j with - | ⟨x, A⟩
  · simp
  dsimp only
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Prod.mk.injEq]
  split_ifs <;> first | (exfalso; tauto) | ring

/-- `{|x y|, |x z|}` has coefficient `1` on `|y x z|`. -/
theorem necklaceBracket_xy_xz_pos :
    necklaceBracket (Pi.single (↑([0, 1] : List (Fin 3)) : Cycle (Fin 3)) (1 : ℚ))
      (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1) (↑([1, 0, 2] : List (Fin 3)) : Cycle (Fin 3)) = 1 := by
  rw [necklaceBracket_single]
  decide +kernel

/-- `{|x y|, |x z|}` has coefficient `-1` on `|x y z|`. -/
theorem necklaceBracket_xy_xz_neg :
    necklaceBracket (Pi.single (↑([0, 1] : List (Fin 3)) : Cycle (Fin 3)) (1 : ℚ))
      (Pi.single (↑([0, 2] : List (Fin 3)) : Cycle (Fin 3)) 1) (↑([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) = -1 := by
  rw [necklaceBracket_single]
  decide +kernel

/-- `{|x y|, |y z|}` has coefficient `1` on `|x y z|`: every letter is contracted. -/
theorem necklaceBracket_xy_yz :
    necklaceBracket (Pi.single (↑([0, 1] : List (Fin 3)) : Cycle (Fin 3)) (1 : ℚ))
      (Pi.single (↑([1, 2] : List (Fin 3)) : Cycle (Fin 3)) 1) (↑([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3)) = 1 := by
  rw [necklaceBracket_single]
  decide +kernel

/-- `δ |x x| = 2 (|x| ⊗ 1 - 1 ⊗ |x|)`: the coefficient on `|x| ⊗ 1`. -/
theorem divCobracket_xx :
    divCobracket (Pi.single (↑([0, 0] : List (Fin 2)) : Cycle (Fin 2)) (1 : ℚ))
      ((↑([0] : List (Fin 2)) : Cycle (Fin 2)), (↑([] : List (Fin 2)) : Cycle (Fin 2))) = 2 := by
  rw [divCobracket_single]
  decide +kernel

/-- `δ |x x y| = |x y| ∧ 1 + |x| ∧ |y|`: the coefficient on `|x| ⊗ |y|`. -/
theorem divCobracket_xxy :
    divCobracket (Pi.single (↑([0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)) (1 : ℚ))
      ((↑([0] : List (Fin 2)) : Cycle (Fin 2)), (↑([1] : List (Fin 2)) : Cycle (Fin 2))) = 1 := by
  rw [divCobracket_single]
  decide +kernel

/-- `δ |x x y| = |x y| ∧ 1 + |x| ∧ |y|`: the coefficient on `1 ⊗ |x y|`. -/
theorem divCobracket_xxy_one :
    divCobracket (Pi.single (↑([0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)) (1 : ℚ))
      ((↑([] : List (Fin 2)) : Cycle (Fin 2)), (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2))) = -1 := by
  rw [divCobracket_single]
  decide +kernel

/-- The cobracket of a word without a repeated letter is zero. -/
theorem divCobracket_xy (cd : Cycle (Fin 2) × Cycle (Fin 2)) :
    divCobracket (Pi.single (↑([0, 1] : List (Fin 2)) : Cycle (Fin 2)) (1 : K)) cd = 0 := by
  rw [divCobracket_single]
  simp [wordCobracket, List.range_succ]

end GoldmanTuraev.AlgebraicOperationsSanity

end
