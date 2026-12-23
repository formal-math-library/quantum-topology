/-
Words in two letters with the braid relation and the first columns of their matrices.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The stabiliser of the first column

Let `a`, `b` satisfy the braid relation `a b⁻¹ a = b⁻¹ a b⁻¹`.  A word in `a`, `b` whose matrix is
upper triangular is a word in `a` and `(a b⁻¹ a)²`.

## Main results

* `DAHA.TypeA.modularImage_surjective`: words map onto `SL(2, ℤ)`.
* `DAHA.TypeA.eq_of_modularImage_column`: a function of braided words that is invariant under
  both letters of the stabiliser depends only on the first column up to sign.
-/

noncomputable section

namespace DAHA.TypeA

/-- The entries of the upper letter. -/
theorem coe_upperLetter : (upperLetter : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl

/-- The entries of the lower letter. -/
theorem coe_lowerLetter : (lowerLetter : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := rfl

/-- The two matrices of the letters generate `SL(2, ℤ)`. -/
theorem modularImage_surjective : Function.Surjective modularImage := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro M (rfl | rfl)
  · refine ⟨(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [modularImage, coe_upperLetter, coe_lowerLetter, ModularGroup.S, Matrix.mul_apply,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  · refine ⟨FreeGroup.of 0, ?_⟩
    simp [modularImage]
    rfl

variable {G : Type*} [Group G]

/-- A product of blocks `S a^k` in which all the exponents but the last have absolute value at
least `2`. -/
inductive ReducedChain (a S : G) : G → Prop
  /-- A single block. -/
  | single (k : ℤ) : ReducedChain a S (S * a ^ k)
  /-- A block in front of a chain. -/
  | cons (k : ℤ) (W : G) : 2 ≤ |k| → ReducedChain a S W → ReducedChain a S (S * a ^ k * W)

/-- The normal form `S^(2j) a^k` or `S^(2j) a^k W` for a reduced chain `W`. -/
def IsReducedWord (a S h : G) : Prop :=
  ∃ j : ℤ, (∃ k : ℤ, h = (S * S) ^ j * a ^ k) ∨
    ∃ (k : ℤ) (W : G), ReducedChain a S W ∧ h = (S * S) ^ j * a ^ k * W

section Relations

variable {a S : G} (hZ : Commute (S * S) a) (hS : S * a * S = a⁻¹ * S * a⁻¹ * (S * S))
include hZ

/-- The normal forms are stable under powers of `S²` and of `a`. -/
theorem IsReducedWord.mul_left {h : G} (w : IsReducedWord a S h) (i l : ℤ) :
    IsReducedWord a S ((S * S) ^ i * a ^ l * h) := by
  have hc : ∀ j : ℤ, a ^ l * (S * S) ^ j = (S * S) ^ j * a ^ l := fun j =>
    ((hZ.zpow_zpow j l).eq).symm
  obtain ⟨j, ⟨k, rfl⟩ | ⟨k, W, hW, rfl⟩⟩ := w
  · refine ⟨i + j, Or.inl ⟨l + k, ?_⟩⟩
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (a ^ l), hc]
    group
  · refine ⟨i + j, Or.inr ⟨l + k, W, hW, ?_⟩⟩
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (a ^ l), ← mul_assoc (a ^ l), hc]
    group

include hS

/-- A block in front of a chain has a normal form. -/
theorem ReducedChain.isReducedWord_block {W : G} (hW : ReducedChain a S W) (k : ℤ) :
    IsReducedWord a S (S * a ^ k * W) := by
  have hS' : S * a⁻¹ * S = a * S * a := by
    have h : (S * S) * a = a * (S * S) := hZ.eq
    calc S * a⁻¹ * S = S * S * (S * a * S)⁻¹ * (S * S) := by group
      _ = a * S⁻¹ * (a * (S * S)) := by rw [hS]; group
      _ = a * S * a := by rw [← h]; group
  induction hW generalizing k with
  | single k' =>
    rcases le_or_gt 2 |k| with h2 | h2
    · exact ⟨0, Or.inr ⟨0, _, .cons k _ h2 (.single k'), by group⟩⟩
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by rcases abs_lt.1 h2; omega
    · refine ⟨0, Or.inr ⟨1, _, .single (1 + k'), ?_⟩⟩
      calc S * a ^ (-1 : ℤ) * (S * a ^ k') = S * a⁻¹ * S * a ^ k' := by group
        _ = _ := by rw [hS']; group
    · exact ⟨1, Or.inl ⟨k', by group⟩⟩
    · refine ⟨1, Or.inr ⟨-1, _, .single (-1 + k'), ?_⟩⟩
      calc S * a ^ (1 : ℤ) * (S * a ^ k') = S * a * S * a ^ k' := by group
        _ = a⁻¹ * (S * a⁻¹) * (S * S) * a ^ k' := by rw [hS]; group
        _ = _ := by
          have hc : Commute (S * S) (a⁻¹ * (S * a⁻¹)) :=
            hZ.inv_right.mul_right (((Commute.refl S).mul_left (Commute.refl S)).mul_right
              hZ.inv_right)
          rw [← hc.eq]
          group
  | cons k' W h2' hW ih =>
    rcases le_or_gt 2 |k| with h2 | h2
    · exact ⟨0, Or.inr ⟨0, _, .cons k _ h2 (.cons k' W h2' hW), by group⟩⟩
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by rcases abs_lt.1 h2; omega
    · convert (ih (1 + k')).mul_left hZ 0 1 using 1
      calc S * a ^ (-1 : ℤ) * (S * a ^ k' * W) = S * a⁻¹ * S * a ^ k' * W := by group
        _ = _ := by rw [hS']; group
    · exact ⟨1, Or.inr ⟨k', W, hW, by group⟩⟩
    · convert (ih (-1 + k')).mul_left hZ 1 (-1) using 1
      calc S * a ^ (1 : ℤ) * (S * a ^ k' * W) = S * a * S * a ^ k' * W := by group
        _ = a⁻¹ * (S * a⁻¹) * (S * S) * a ^ k' * W := by rw [hS]; group
        _ = _ := by
          have hc : Commute (S * S) (a⁻¹ * (S * a⁻¹)) :=
            hZ.inv_right.mul_right (((Commute.refl S).mul_left (Commute.refl S)).mul_right
              hZ.inv_right)
          rw [← hc.eq]
          group

/-- The normal forms are stable under `S`. -/
theorem IsReducedWord.mul_S {h : G} (w : IsReducedWord a S h) : IsReducedWord a S (S * h) := by
  have hc : ∀ j : ℤ, S * (S * S) ^ j = (S * S) ^ j * S := fun j =>
    (((Commute.refl S).mul_right (Commute.refl S)).zpow_right j).eq
  obtain ⟨j, ⟨k, rfl⟩ | ⟨k, W, hW, rfl⟩⟩ := w
  · refine ⟨j, Or.inr ⟨0, _, .single k, ?_⟩⟩
    rw [← mul_assoc, hc]
    group
  · convert (hW.isReducedWord_block hZ hS k).mul_left hZ j 0 using 1
    rw [← mul_assoc, ← mul_assoc, hc]
    group

end Relations

/-- In a group over `SL(2, ℤ)` in which the braid relation holds, the elements with upper
triangular image are words in `a` and `(a b⁻¹ a)²`. -/
theorem mem_closure_of_column {π : G →* Matrix.SpecialLinearGroup (Fin 2) ℤ} {a b : G}
    (hb : a * b⁻¹ * a = b⁻¹ * a * b⁻¹) (ha : π a = upperLetter) (hb' : π b = lowerLetter)
    {h : G} (hh : h ∈ Subgroup.closure {a, b}) (h0 : (π h).1 1 0 = 0) :
    h ∈ Subgroup.closure {a, (a * b⁻¹ * a) * (a * b⁻¹ * a)} := by
  set S := a * b⁻¹ * a with hSdef
  have hSa : S * a = b⁻¹ * S := by
    calc S * a = b⁻¹ * a * b⁻¹ * a := by rw [hb]
      _ = b⁻¹ * S := by rw [hSdef]; group
  have hSb : S * b⁻¹ = a * S := by
    calc S * b⁻¹ = a * (b⁻¹ * a * b⁻¹) := by rw [hSdef]; group
      _ = a * S := by rw [← hb]
  have hZ : Commute (S * S) a := by
    show S * S * a = a * (S * S)
    rw [mul_assoc, hSa, ← mul_assoc, hSb, mul_assoc]
  have hS : S * a * S = a⁻¹ * S * a⁻¹ * (S * S) := by
    rw [hSa, hSdef]; group
  have key : IsReducedWord a S h := by
    clear h0
    induction hh using Subgroup.closure_induction_left with
    | one => exact ⟨0, Or.inl ⟨0, by group⟩⟩
    | mul_left x hx y _ ih =>
      rcases hx with rfl | rfl
      · simpa using ih.mul_left hZ 0 1
      · convert (((ih.mul_left hZ 0 1).mul_S hZ hS).mul_left hZ (-1) 1) using 1
        rw [show a ^ (1 : ℤ) = a from zpow_one a, zpow_zero, one_mul, zpow_neg_one]
        calc x * y = a * (S⁻¹ * (a * y)) := by rw [hSdef]; group
          _ = a * ((S * S)⁻¹ * (S * (a * y))) := by group
          _ = (S * S)⁻¹ * a * (S * (a * y)) := by rw [hZ.inv_left.eq]; group
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl
      · simpa using ih.mul_left hZ 0 (-1)
      · convert (((ih.mul_left hZ 0 (-1)).mul_S hZ hS).mul_left hZ 0 (-1)) using 1
        rw [hSdef]
        group
  have hcol : ∀ W : G,
      (π (S * W)).1 0 0 = (π W).1 1 0 ∧ (π (S * W)).1 1 0 = -(π W).1 0 0 := fun W => by
    simp [hSdef, map_mul, map_inv, ha, hb', coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
      Matrix.adjugate_fin_two, Fin.sum_univ_two]
  have hpow : ∀ k : ℤ, (π (a ^ k) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := fun k => by
    rw [map_zpow, ha]
    exact ModularGroup.coe_T_zpow k
  have hu : ∀ (k : ℤ) (W : G), (π (a ^ k * W)).1 0 0 = (π W).1 0 0 + k * (π W).1 1 0 ∧
      (π (a ^ k * W)).1 1 0 = (π W).1 1 0 := fun k W => by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hchain : ∀ W, ReducedChain a S W → |(π W).1 0 0| < |(π W).1 1 0| := by
    intro W hW
    induction hW with
    | single k =>
      obtain ⟨h1, h2⟩ := hcol (a ^ k)
      rw [h1, h2, hpow]
      simp
    | cons k W hk hW ih =>
      obtain ⟨h1, h2⟩ := hcol (a ^ k * W)
      rw [mul_assoc, h1, h2, (hu k W).1, (hu k W).2, abs_neg]
      have h3 := abs_sub_abs_le_abs_add (k * (π W).1 1 0) ((π W).1 0 0)
      rw [abs_mul, add_comm] at h3
      nlinarith [abs_nonneg ((π W).1 1 0)]
  have hZc : ∀ j : ℤ, ∀ W, (π ((S * S) ^ j * W)).1 1 0 = 0 → (π W).1 1 0 = 0 := by
    intro j W hW
    have h1 : π (S * S) = -1 := by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [hSdef, map_mul, map_inv, ha, hb', coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
          Matrix.adjugate_fin_two, Fin.sum_univ_two]
    rw [map_mul, map_zpow, h1] at hW
    rcases Int.even_or_odd j with hj | hj
    · simpa [hj.neg_one_zpow] using hW
    · simpa [hj.neg_one_zpow] using hW
  obtain ⟨j, ⟨k, rfl⟩ | ⟨k, W, hW, rfl⟩⟩ := key
  · exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [mul_assoc] at h0
    have h1 := hZc j _ h0
    rw [(hu k W).2] at h1
    have h2 := hchain W hW
    rw [h1, abs_zero] at h2
    exact absurd h2 (not_lt.2 (abs_nonneg _))

/-- A function of the image of a word in a group with the braid relation that is invariant under
right multiplication by the first letter and by the square of `a b⁻¹ a` depends only on the first
column of the matrix, up to sign. -/
theorem eq_of_modularImage_column {X : Type*} (F : FreeGroup (Fin 2) →* G)
    (hb : F (.of 0) * (F (.of 1))⁻¹ * F (.of 0) = (F (.of 1))⁻¹ * F (.of 0) * (F (.of 1))⁻¹)
    (V : FreeGroup (Fin 2) → X) (hF : ∀ g h, F g = F h → V g = V h)
    (h0 : ∀ g, V (g * .of 0) = V g)
    (hσ : ∀ g, V (g * ((.of 0 * (.of 1)⁻¹ * .of 0) * (.of 0 * (.of 1)⁻¹ * .of 0))) = V g)
    {g h : FreeGroup (Fin 2)}
    (hc : (modularImage g).1 0 0 * (modularImage h).1 1 0 =
      (modularImage g).1 1 0 * (modularImage h).1 0 0) :
    V g = V h := by
  have h10 : (modularImage (g⁻¹ * h)).1 1 0 = 0 := by
    simp [map_mul, map_inv, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    linear_combination hc
  set F' : FreeGroup (Fin 2) →* G × Matrix.SpecialLinearGroup (Fin 2) ℤ := F.prod modularImage
  have hb' : F' (.of 0) * (F' (.of 1))⁻¹ * F' (.of 0) =
      (F' (.of 1))⁻¹ * F' (.of 0) * (F' (.of 1))⁻¹ := by
    refine Prod.ext hb ?_
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [F', modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
        Matrix.adjugate_fin_two, Fin.sum_univ_two]
  have hgen : F' (g⁻¹ * h) ∈ Subgroup.closure {F' (.of 0), F' (.of 1)} := by
    induction g⁻¹ * h using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of l => fin_cases l <;> exact Subgroup.subset_closure (by simp)
    | inv_of l ih => rw [map_inv]; exact inv_mem ih
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  have hm := mem_closure_of_column (π := MonoidHom.snd G _) hb' (by simp [F', modularImage])
    (by simp [F', modularImage]) hgen h10
  have hm' : F' (g⁻¹ * h) ∈ (Subgroup.closure
      {FreeGroup.of 0, (.of 0 * (.of 1)⁻¹ * .of 0) * (.of 0 * (.of 1)⁻¹ * .of 0)}).map F' := by
    rw [MonoidHom.map_closure, Set.image_pair]
    simpa only [map_mul, map_inv] using hm
  obtain ⟨w, hw, hwe⟩ := Subgroup.mem_map.1 hm'
  have hinv : ∀ x, V (x * w) = V x := by
    clear hwe
    induction hw using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [h0, hσ]
    | one => simp
    | mul y z _ _ hy hz => intro x; rw [← mul_assoc, hz, hy]
    | inv y _ hy => intro x; rw [← hy (x * y⁻¹), inv_mul_cancel_right]
  rw [← hinv g]
  refine hF _ _ ?_
  rw [map_mul, show F w = F (g⁻¹ * h) from congrArg Prod.fst hwe, map_mul, map_inv,
    mul_inv_cancel_left]

end DAHA.TypeA
