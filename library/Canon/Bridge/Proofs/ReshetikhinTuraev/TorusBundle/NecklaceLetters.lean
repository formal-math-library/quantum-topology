import Canon.Bridge.Proofs.Manifold3.TorusBundle.Necklace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Word

/-!
# Letters of the braid of a necklace

Conjugation by the descending word over the first `o` places moves the generators below `o - 1`
one place up.  Conjugating twice brings the closing clasp of a necklace and the strand at `0` to
three neighbouring places, where the clasp of that strand with the first ring is a loop round one
strand next to a clasp with the last ring, and the other clasps are those of a chain.

## Main definitions

* `Canon.BraidLine.claspLetters`: clasps at given places with given signs.
* `Canon.necklaceClaspSign`: the signs of the clasps round a necklace.
* `Canon.BraidLine.necklaceLetters`: the letters of the necklace braid in the order they act.

## Main results

* `Canon.BraidGroup.exists_word_necklaceBraid`
-/

noncomputable section

namespace Canon

/-- The sign of the clasp of the ring `i + 1` of a necklace with the next, `true` being
positive. -/
def necklaceClaspSign (b : Bool) (i : ℕ) : Bool :=
  cond i.bodd (!b) b

@[simp] theorem necklaceClaspSign_two_mul (b : Bool) (j : ℕ) : necklaceClaspSign b (2 * j) = b := by
  simp [necklaceClaspSign]

@[simp] theorem necklaceClaspSign_two_mul_add_one (b : Bool) (j : ℕ) :
    necklaceClaspSign b (2 * j + 1) = !b := by
  simp [necklaceClaspSign]

namespace BraidLine

/-- Clasps at the given places with the given signs, two letters each. -/
def claspLetters (s : ℕ → Bool) (l : List ℕ) : List (ℕ × Bool) :=
  l.flatMap fun i => [(i, s i), (i, s i)]

@[simp] theorem claspLetters_nil (s : ℕ → Bool) : claspLetters s [] = [] := rfl

theorem claspLetters_cons (s : ℕ → Bool) (i : ℕ) (l : List ℕ) :
    claspLetters s (i :: l) = [(i, s i), (i, s i)] ++ claspLetters s l :=
  List.flatMap_cons

theorem claspLetters_append (s : ℕ → Bool) (u v : List ℕ) :
    claspLetters s (u ++ v) = claspLetters s u ++ claspLetters s v :=
  List.flatMap_append

theorem mem_claspLetters {s : ℕ → Bool} {l : List ℕ} {y : ℕ × Bool}
    (hy : y ∈ claspLetters s l) : y.1 ∈ l := by
  simp only [claspLetters, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
  obtain ⟨i, hi, rfl | rfl⟩ := hy <;> exact hi

/-- The places of the clasps between the rings, in the order they act. -/
def necklacePlaces (m : ℕ) : List ℕ :=
  ((List.range (m + 1)).map (2 * ·) ++ (List.range m).map (2 * · + 1)).reverse

theorem necklacePlaces_perm : ∀ m : ℕ, (necklacePlaces m).Perm (List.range (2 * m + 1)) := by
  intro m
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun i => ?_
  · rw [necklacePlaces, List.nodup_reverse, List.nodup_append]
    refine ⟨List.nodup_range.map fun x y h => ?_, List.nodup_range.map fun x y h => ?_, ?_⟩
    · simpa using h
    · simpa using h
    · simp only [List.mem_map, List.mem_range]
      rintro x ⟨u, -, rfl⟩ y ⟨v, -, rfl⟩
      omega
  · simp only [necklacePlaces, List.mem_reverse, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> omega
    · intro hi
      obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' i
      · exact Or.inl ⟨u, by omega, rfl⟩
      · exact Or.inr ⟨u, by omega, rfl⟩

/-- The letters of the braid of a necklace of `2 * (m + 1)` rings in the order they act: the
strand at `0` is carried past all rings, then the first ring past all other rings, where the loop
round it stands next to the closing clasp. -/
def necklaceLetters (m : ℕ) (b d : Bool) : List (ℕ × Bool) :=
  upLetters (2 * m + 2) ++
    (upLetters (2 * m + 1) ++
      ([(2 * m + 1, !d), (2 * m + 1, !d)] ++ [(2 * m, !b), (2 * m, !b)] ++
        [(2 * m + 1, d), (2 * m + 1, d)]) ++
      backLetters (2 * m + 1) ++ claspLetters (necklaceClaspSign b) (necklacePlaces m)) ++
    backLetters (2 * m + 2)

theorem mem_necklaceLetters {m : ℕ} {b d : Bool} {y : ℕ × Bool}
    (hy : y ∈ necklaceLetters m b d) : y.1 < 2 * m + 2 := by
  simp only [necklaceLetters, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (h | ((h | ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | h) | h) | h
  all_goals
    first
    | (have := mem_upLetters h; omega)
    | (have := mem_backLetters h; omega)
    | (have := List.mem_range.1 ((necklacePlaces_perm m).mem_iff.1 (mem_claspLetters h)); omega)
    | simp

end BraidLine

namespace BraidGroup

open BraidLine

variable {n : ℕ}

theorem letterProd_backLetters_succ (o : ℕ) :
    letterProd n (backLetters (o + 1)).reverse =
      letterProd n (backLetters o).reverse * (natGen n o)⁻¹ := by
  simp [backLetters]

/-- The descending word commutes with the generators above it. -/
theorem commute_natGen_backLetters {i o : ℕ} (h : o < i) :
    Commute (natGen n i) (letterProd n (backLetters o).reverse) := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have hc := commute_natGen (n := n) (i := i) (j := a.1)
    (Or.inr (by have := mem_backLetters (List.mem_reverse.1 ha); omega))
  cases a.2
  · exact hc.inv_right
  · exact hc

/-- The descending word moves a generator one place up. -/
theorem backLetters_conj_natGen {i o : ℕ} (h : i + 2 ≤ o) (ho : o < n) :
    MulAut.conj (letterProd n (backLetters o).reverse) (natGen n i) = natGen n (i + 1) := by
  induction o, h using Nat.le_induction with
  | base =>
    rw [letterProd_backLetters_succ, letterProd_backLetters_succ, MulAut.conj_apply]
    set g := letterProd n (backLetters i).reverse
    have hg : Commute (natGen n (i + 1)) g := commute_natGen_backLetters (Nat.lt_succ_self i)
    set x := natGen n i
    set y := natGen n (i + 1)
    have hb : x * y * x = y * x * y := natGen_braid ho
    have key : x⁻¹ * y⁻¹ * x * y * x = y := by
      rw [mul_assoc (x⁻¹ * y⁻¹), mul_assoc (x⁻¹ * y⁻¹), hb]
      group
    calc g * x⁻¹ * y⁻¹ * x * (g * x⁻¹ * y⁻¹)⁻¹ = g * (x⁻¹ * y⁻¹ * x * y * x) * g⁻¹ := by group
      _ = y := by rw [key, ← hg.eq, mul_inv_cancel_right]
  | succ o h ih =>
    rw [letterProd_backLetters_succ, map_mul, MulAut.mul_apply]
    have hc : Commute (natGen n o)⁻¹ (natGen n i) :=
      (commute_natGen (Or.inr (by omega))).inv_left
    rw [MulAut.conj_apply (natGen n o)⁻¹, hc.eq, mul_inv_cancel_right, ih (by omega)]

/-- The descending word moves a band one place up. -/
theorem backLetters_conj_natBand {s t o : ℕ} (hst : s < t) (hto : t < o) (ho : o < n) :
    MulAut.conj (letterProd n (backLetters o).reverse) (natBand n s t) =
      natBand n (s + 1) (t + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hst) with rfl | hlt
    · rw [natBand_succ_self, natBand_succ_self, backLetters_conj_natGen (by omega) ho]
    · rw [natBand_succ hlt, natBand_succ (by omega), map_mul, map_mul, map_inv,
        backLetters_conj_natGen (by omega) ho, ih hlt (by omega)]

/-- Two descending words bring a generator down to the first place. -/
theorem backLetters_conj_conj_natGen : ∀ {o : ℕ}, o + 2 < n →
    MulAut.conj (letterProd n (backLetters (o + 2)).reverse *
      letterProd n (backLetters (o + 1)).reverse) (natGen n (o + 1)) = natGen n 0
  | 0, h => by
    rw [letterProd_backLetters_succ, letterProd_backLetters_succ, MulAut.conj_apply]
    simp only [backLetters, List.reverse_nil, letterProd_nil, one_mul]
    set x := natGen n 0
    set y := natGen n (0 + 1)
    have hb : x * y * x = y * x * y := natGen_braid h
    calc x⁻¹ * y⁻¹ * x⁻¹ * y * (x⁻¹ * y⁻¹ * x⁻¹)⁻¹ = (x * y * x)⁻¹ * (y * x * y) * x := by group
      _ = x := by rw [hb, inv_mul_cancel, one_mul]
  | o + 1, h => by
    have ih := backLetters_conj_conj_natGen (o := o) (by omega)
    rw [letterProd_backLetters_succ (o + 1 + 1)]
    nth_rw 2 [letterProd_backLetters_succ (o + 1)]
    rw [MulAut.conj_apply]
    set g := letterProd n (backLetters (o + 1 + 1)).reverse with hgdef
    set h₁ := letterProd n (backLetters (o + 1)).reverse
    set x := natGen n (o + 1)
    set y := natGen n (o + 1 + 1)
    have hb : x * y * x = y * x * y := natGen_braid h
    have hy : Commute y h₁ := commute_natGen_backLetters (Nat.lt_succ_self _)
    rw [MulAut.conj_apply] at ih
    have key : y⁻¹ * x⁻¹ * y * x * y = x := by
      rw [mul_assoc (y⁻¹ * x⁻¹), mul_assoc (y⁻¹ * x⁻¹), ← hb]
      group
    calc g * y⁻¹ * (h₁ * x⁻¹) * y * (g * y⁻¹ * (h₁ * x⁻¹))⁻¹
        = g * (y⁻¹ * h₁) * (x⁻¹ * y * x) * (y⁻¹ * h₁)⁻¹ * g⁻¹ := by group
      _ = g * h₁ * (y⁻¹ * x⁻¹ * y * x * y) * (g * h₁)⁻¹ := by
          rw [hy.inv_left.eq]
          group
      _ = _ := by rw [key]; exact ih

/-- The letters of clasps stand for the product of the squares of the generators, the last
clasp first. -/
theorem letterProd_claspLetters (s : ℕ → Bool) : ∀ l : List ℕ,
    letterProd n (claspLetters s l).reverse =
      (l.reverse.map fun i => natGen n i ^ cond (s i) (2 : ℤ) (-2)).prod
  | [] => rfl
  | i :: l => by
    rw [claspLetters_cons, List.reverse_append, letterProd_append,
      letterProd_claspLetters s l, List.reverse_cons (a := i) (as := l), List.map_append,
      List.prod_append]
    congr 1
    cases h : s i <;>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        letterProd_cons, letterProd_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, h, cond_true, cond_false, mul_one, zpow_two, zpow_neg, mul_inv_rev]

/-- **The letters of a necklace stand for its braid.** -/
theorem letterProd_necklaceLetters (m : ℕ) (b d : Bool) :
    letterProd (2 * (m + 1) + 1) (necklaceLetters m b d).reverse =
      necklaceBraid (m + 1) (cond b 1 (-1)) (cond d 1 (-1)) := by
  set n := 2 * (m + 1) + 1 with hn
  simp only [necklaceLetters, List.reverse_append, letterProd_append,
    letterProd_upLetters_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, letterProd_cons]
  rw [letterProd_claspLetters]
  set G := letterProd n (backLetters (2 * m + 2)).reverse
  set G' := letterProd n (backLetters (2 * m + 1)).reverse
  have hxx : ∀ (c : Bool) (z : BraidGroup n),
      cond c z z⁻¹ * cond c z z⁻¹ = z ^ (2 * cond c (1 : ℤ) (-1)) := by
    intro c z
    cases c
    · rw [cond_false, cond_false, mul_neg_one, zpow_neg, zpow_two, mul_inv_rev]
    · rw [cond_true, cond_true, mul_one, zpow_two]
  have hx : MulAut.conj (G * G') (natGen n (2 * m + 1)) = natGen n 0 :=
    backLetters_conj_conj_natGen (by omega)
  have hy : MulAut.conj (G * G') (natGen n (2 * m)) = natBand n 1 (2 * (m + 1)) := by
    have h : MulAut.conj G' (natGen n (2 * m)) = natBand n 0 (2 * m + 1) := by
      rw [natBand_zero_eq_conj (by omega), MulAut.conj_apply]
      have hc : Commute (natGen n (2 * m)) (natGen n (2 * m)) := Commute.refl _
      simp only [G', letterProd_backLetters_succ]
      group
    rw [map_mul, MulAut.mul_apply, h, backLetters_conj_natBand (by omega) (by omega) (by omega)]
    rfl
  have hP : MulAut.conj G (((necklacePlaces m).reverse.map fun i =>
      natGen n i ^ cond (necklaceClaspSign b i) (2 : ℤ) (-2)).prod) =
      ((List.range (m + 1)).map fun j =>
          natBand n (2 * j + 1) (2 * j + 2) ^ (2 * cond b (1 : ℤ) (-1))).prod *
        ((List.range m).map fun j =>
          natBand n (2 * j + 2) (2 * j + 3) ^ (-(2 * cond b (1 : ℤ) (-1)))).prod := by
    simp only [necklacePlaces, List.reverse_reverse, List.map_append, List.prod_append, map_mul,
      map_list_prod, List.map_map]
    congr 1 <;> refine congrArg List.prod (List.map_congr_left fun j hj => ?_) <;>
      simp only [Function.comp_apply, map_zpow, necklaceClaspSign_two_mul,
        necklaceClaspSign_two_mul_add_one] <;>
      rw [List.mem_range] at hj <;>
      rw [backLetters_conj_natGen (by omega) (by omega), natBand_succ_self] <;>
      cases b <;> rfl
  rw [necklaceBraid, Nat.add_sub_cancel, ← hP, natBand_succ_self, ← hx, ← hy, ← map_zpow,
    ← map_zpow, ← map_zpow, show -(2 * cond b (1 : ℤ) (-1)) = 2 * cond (!b) (1 : ℤ) (-1) by
      cases b <;> rfl,
    show -(2 * cond d (1 : ℤ) (-1)) = 2 * cond (!d) (1 : ℤ) (-1) by cases d <;> rfl,
    ← hxx, ← hxx, ← hxx]
  simp only [MulAut.conj_apply, n]
  group

/-- A word for the braid of a necklace whose letters, read backwards, are those of the
necklace. -/
theorem exists_word_necklaceBraid (m : ℕ) (b d : Bool) :
    ∃ w : BraidWord (2 * (m + 1) + 1),
      ofWord w = necklaceBraid (m + 1) (cond b 1 (-1)) (cond d 1 (-1)) ∧
      CableFormula.natLetters w.reverse = necklaceLetters m b d := by
  refine ⟨CableFormula.toWord _ (necklaceLetters m b d).reverse, ?_, ?_⟩
  · rw [ofWord_toWord, letterProd_necklaceLetters]
  · rw [show ∀ w : BraidWord (2 * (m + 1) + 1),
        CableFormula.natLetters w.reverse = (CableFormula.natLetters w).reverse from
      fun w => by simp [CableFormula.natLetters, List.map_reverse],
      CableFormula.natLetters_toWord, List.reverse_reverse]
    intro a ha
    have := mem_necklaceLetters (List.mem_reverse.1 ha)
    omega

end BraidGroup

end Canon

end
