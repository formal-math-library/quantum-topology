/-
The braid group on three strands acts faithfully on the group of the torus with one hole.
-/
import Canon.Published3.Surface.TorusTwist
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The braid group on three strands and the torus with one hole

Let `a` and `b` generate a group and satisfy `a b a = b a b`.  Up to a power of `(a b a)²`, which is
central, each element is a product of factors `a⁻¹` and `b` between few others, and such products
are told apart by their matrices.

## Main results

* `AdditionalLemmas.Lego.exists_zpow_of_matrix_eq_one`: an element with trivial image in the two by two
  integer matrices, where `a` and `b` go to elementary matrices, is a power of `(a b a)⁴`.
* `AdditionalLemmas.Lego.injective_of_torusTwists`: the group acts faithfully on the free group of rank
  two when `a` and `b` act by the twists of the torus with one hole.
* `AdditionalLemmas.Lego.mem_normalClosure_of_torusTwists`: the same for words in `a` and `b`.
-/

namespace AdditionalLemmas.Lego

open Published3

section NormalForm

variable {G : Type*} [Group G] {a b s t : G}

/-- Words in two elements with `s² = t³`. -/
private theorem exists_normalForm_aux (h : s ^ 2 = t ^ 3) {g : G}
    (hg : g ∈ Subgroup.closure {t⁻¹ * s, s * t⁻¹}) :
    ∃ (k : ℤ) (i j : ℕ), i < 3 ∧ j < 2 ∧ ∃ p ∈ Submonoid.closure {s⁻¹ * t, s * t⁻¹},
      g = (s ^ 2) ^ k * t ^ i * p * s ^ j := by
  have zs : Commute (s ^ 2) s := (Commute.refl s).pow_left 2
  have zt : Commute (s ^ 2) t := h ▸ (Commute.refl t).pow_left 3
  let N : G → Prop := fun g => ∃ (k : ℤ) (i j : ℕ), i < 3 ∧ j < 2 ∧
    ∃ p ∈ Submonoid.closure {s⁻¹ * t, s * t⁻¹}, g = (s ^ 2) ^ k * t ^ i * p * s ^ j
  have hZ : ∀ (n : ℤ) {y}, N y → N ((s ^ 2) ^ n * y) := by
    rintro n _ ⟨k, i, j, hi, hj, p, hp, rfl⟩
    exact ⟨n + k, i, j, hi, hj, p, hp, by rw [zpow_add]; simp only [mul_assoc]⟩
  have hT : ∀ {y}, N y → N (t * y) := by
    rintro _ ⟨k, i, j, hi, hj, p, hp, rfl⟩
    have e : t * ((s ^ 2) ^ k * t ^ i * p * s ^ j) = (s ^ 2) ^ k * t ^ (i + 1) * p * s ^ j := by
      rw [pow_succ' t i]
      simp only [← mul_assoc, (zt.zpow_left k).eq]
    obtain hi | rfl : i + 1 < 3 ∨ i = 2 := by omega
    · exact ⟨k, i + 1, j, hi, hj, p, hp, e⟩
    · refine ⟨k + 1, 0, j, by norm_num, hj, p, hp, ?_⟩
      rw [e, ← h, zpow_add_one, pow_zero, mul_one]
  have hS : ∀ {y}, N y → N (s * y) := by
    rintro _ ⟨k, i, j, hi, hj, p, hp, rfl⟩
    have e : s * ((s ^ 2) ^ k * t ^ i * p * s ^ j) = (s ^ 2) ^ k * (s * t ^ i * p * s ^ j) := by
      simp only [← mul_assoc, (zs.zpow_left k).eq]
    rw [e]
    refine hZ k ?_
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · induction hp using Submonoid.closure_induction_left with
      | one =>
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact ⟨0, 0, 1, by norm_num, by norm_num, 1, one_mem _, by simp⟩
        · exact ⟨1, 0, 0, by norm_num, by norm_num, 1, one_mem _, by simp [pow_two]⟩
      | mul_left x hx p hp =>
        rcases hx with rfl | rfl
        · exact ⟨0, 1, j, by norm_num, hj, p, hp, by simp [mul_assoc]⟩
        · refine ⟨0, 2, j, by norm_num, hj, p, hp, ?_⟩
          have : t ^ 2 = s ^ 2 * t⁻¹ := by rw [h]; group
          rw [this]
          simp [pow_two, mul_assoc]
    · refine ⟨1, 0, j, by norm_num, hj, _, mul_mem (Submonoid.subset_closure (.inl rfl)) hp, ?_⟩
      simp [pow_two, mul_assoc]
    · refine ⟨1, 0, j, by norm_num, hj, _, mul_mem (Submonoid.subset_closure (.inr rfl)) hp, ?_⟩
      have : t ^ 2 = t⁻¹ * s ^ 2 := by rw [h]; group
      have e : s * t ^ 2 = s ^ 2 * (s * t⁻¹) := by
        rw [this, ← mul_assoc, ← (zs.mul_right zt.inv_right).eq]
      simp only [e, zpow_one, pow_zero, mul_one, mul_assoc]
  refine Subgroup.closure_induction_left (p := fun g _ => N g)
    ⟨0, 0, 0, by norm_num, by norm_num, 1, one_mem _, by simp⟩ ?_ ?_ hg
  · rintro x (rfl | rfl) y - hy
    · have := hZ (-1) (hT (hT (hS hy)))
      have e : t⁻¹ = (s ^ 2) ^ (-1 : ℤ) * (t * t) := by rw [h]; group
      rw [e]
      simpa only [mul_assoc] using this
    · have := hZ (-1) (hS (hT (hT hy)))
      have e : s * t⁻¹ = (s ^ 2) ^ (-1 : ℤ) * (s * (t * t)) := by
        rw [← mul_assoc, (zs.zpow_left (-1)).eq, mul_assoc, h]; group
      rw [e]
      simpa only [mul_assoc] using this
  · rintro x (rfl | rfl) y - hy
    · have := hZ (-1) (hS (hT hy))
      have e : (t⁻¹ * s)⁻¹ = (s ^ 2) ^ (-1 : ℤ) * (s * t) := by group
      rw [e]
      simpa only [mul_assoc] using this
    · have := hZ (-1) (hT (hS hy))
      have e : (s * t⁻¹)⁻¹ = (s ^ 2) ^ (-1 : ℤ) * (t * s) := by
        rw [← mul_assoc, (zt.zpow_left (-1)).eq]; group
      rw [e]
      simpa only [mul_assoc] using this

/-- In a group with `a b a = b a b` every word in `a` and `b` is a power of `(a b a)²` times
`(a b)ⁱ p (a b a)ʲ` with `i < 3`, `j < 2` and a product `p` of factors `a⁻¹` and `b`. -/
theorem exists_normalForm (h : a * b * a = b * a * b) {g : G}
    (hg : g ∈ Subgroup.closure {a, b}) :
    ∃ (k : ℤ) (i j : ℕ), i < 3 ∧ j < 2 ∧ ∃ p ∈ Submonoid.closure {a⁻¹, b},
      g = ((a * b * a) ^ 2) ^ k * (a * b) ^ i * p * (a * b * a) ^ j := by
  have e : (a * b * a) ^ 2 = (a * b) ^ 3 := by
    rw [pow_two]
    nth_rw 2 [h]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have ea : (a * b)⁻¹ * (a * b * a) = a := inv_mul_cancel_left _ _
  have eb : a * b * a * (a * b)⁻¹ = b := by rw [h]; group
  have ea' : (a * b * a)⁻¹ * (a * b) = a⁻¹ := by group
  have := exists_normalForm_aux e (g := g) (by rwa [ea, eb])
  rwa [ea', eb] at this

open Matrix in
/-- The image of a product of factors `a⁻¹` and `b` in the two by two integer matrices. -/
theorem matrix_of_mem_closure {ρ : G →* Matrix (Fin 2) (Fin 2) ℤ} (ha : ρ a⁻¹ = !![1, -1; 0, 1])
    (hb : ρ b = !![1, 0; -1, 1]) {p : G} (hp : p ∈ Submonoid.closure {a⁻¹, b}) :
    1 ≤ ρ p 0 0 ∧ 1 ≤ ρ p 1 1 ∧ ρ p 0 1 ≤ 0 ∧ ρ p 1 0 ≤ 0 ∧ (p = 1 ∨ ρ p 0 1 + ρ p 1 0 < 0) := by
  induction hp using Submonoid.closure_induction_left with
  | one => simp
  | mul_left x hx p hp ih =>
    obtain ⟨h1, h2, h3, h4, -⟩ := ih
    rcases hx with hx | hx <;> rw [hx, map_mul] <;> simp only [ha, hb, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, .inr (by linarith)⟩

/-- **The kernel of the braid group on three strands in the modular group**: if `a` and `b`
generate the group, satisfy `a b a = b a b` and go to the elementary matrices, then an element with
trivial matrix is a power of `(a b a)⁴ = (a b)⁶`. -/
theorem exists_zpow_of_matrix_eq_one (h : a * b * a = b * a * b) {g : G}
    (hg : g ∈ Subgroup.closure {a, b}) {ρ : G →* Matrix (Fin 2) (Fin 2) ℤ}
    (ha : ρ a = !![1, 1; 0, 1]) (hb : ρ b = !![1, 0; -1, 1]) (h1 : ρ g = 1) :
    ∃ k : ℤ, g = ((a * b * a) ^ 4) ^ k := by
  have ha' : ρ a⁻¹ = !![1, -1; 0, 1] := by
    have e : ρ a⁻¹ * ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e' : ρ a * !![1, -1; 0, 1] = 1 := by
      rw [ha]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← mul_one (ρ a⁻¹), ← e', ← mul_assoc, e, one_mul]
  obtain ⟨k, i, j, hi, hj, p, hp, rfl⟩ := exists_normalForm h hg
  have ht : ρ (a * b) = !![0, 1; -1, 1] := by
    rw [map_mul, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hs : ρ (a * b * a) = !![0, 1; -1, 0] := by
    rw [map_mul, ht, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hz : ρ ((a * b * a) ^ 2) = -1 := by
    rw [map_pow, hs, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hz2 : (a * b * a) ^ 4 ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, show (a * b * a) ^ 4 = (a * b * a) ^ 2 * (a * b * a) ^ 2 by group,
      map_mul, hz, neg_mul_neg, one_mul]
  obtain ⟨g1, g2, g3, g4, g5⟩ := matrix_of_mem_closure ha' hb hp
  -- up to a sign the matrix of the rest is the identity
  have hQ : (∃ m : ℤ, ((a * b * a) ^ 2) ^ k = ((a * b * a) ^ 4) ^ m) ∧
      ρ ((a * b) ^ i * p * (a * b * a) ^ j) = 1 ∨
        ρ ((a * b) ^ i * p * (a * b * a) ^ j) = -1 := by
    rw [mul_assoc (_ ^ k), mul_assoc (_ ^ k), map_mul] at h1
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have e : ((a * b * a) ^ 2) ^ (2 * m) = ((a * b * a) ^ 4) ^ m := by group
      rw [e, MonoidHom.mem_ker.1 (zpow_mem hz2 m), one_mul] at h1
      exact .inl ⟨⟨m, e⟩, h1⟩
    · have e : ((a * b * a) ^ 2) ^ (2 * m + 1) = ((a * b * a) ^ 4) ^ m * (a * b * a) ^ 2 := by group
      rw [e, map_mul, MonoidHom.mem_ker.1 (zpow_mem hz2 m), one_mul, hz, neg_one_mul] at h1
      exact .inr (neg_eq_iff_eq_neg.1 h1)
  have hd : ρ ((a * b) ^ i * p * (a * b * a) ^ j) 0 1 = 0 ∧
      ρ ((a * b) ^ i * p * (a * b * a) ^ j) 1 0 = 0 := by
    obtain ⟨-, e⟩ | e := hQ <;> rw [e] <;> simp
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by
    rw [map_mul, map_mul, map_pow, map_pow, ht, hs] at hd
    obtain ⟨rfl | rfl | rfl, rfl | rfl⟩ : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1) := by omega
    · exact ⟨rfl, rfl⟩
    all_goals
      simp only [pow_zero, pow_one, pow_two, one_mul, mul_one] at hd
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd
      omega
  rw [pow_zero, pow_zero, one_mul, mul_one] at hd hQ
  obtain rfl | h := g5
  · obtain ⟨⟨m, e⟩, -⟩ | e := hQ
    · exact ⟨m, by simp [e]⟩
    · rw [e] at g1
      simp at g1
  · omega

end NormalForm

section Twists

open FreeGroup (of)

/-- The sums of the exponents of the two generators. -/
def exponents (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun j => .ofAdd (if i = j then 1 else 0)

/-- The matrix of an automorphism of the free group on the sums of exponents. -/
def exponentMatrix : MulAut (FreeGroup (Fin 2)) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun f := .of fun i j => (exponents i (f (of j))).toAdd
  map_one' := by
    ext i j
    simp [exponents, Matrix.one_apply]
  map_mul' f g := by
    have key : ∀ i (w : FreeGroup (Fin 2)), (exponents i (f w)).toAdd =
        ∑ j, (exponents i (f (of j))).toAdd * (exponents j w).toAdd := by
      intro i w
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of j => fin_cases j <;> simp [exponents]
      | inv_of j h => simp_all
      | mul v w hv hw => simp [hv, hw, mul_add, Finset.sum_add_distrib]
    ext i j
    simp [Matrix.mul_apply, key i (g (of j))]

/-- Automorphisms of the free group that agree on the generators are equal. -/
private theorem mulAut_ext {f g : MulAut (FreeGroup (Fin 2))} (h0 : f (of 0) = g (of 0))
    (h1 : f (of 1) = g (of 1)) : f = g :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i => by fin_cases i; exacts [h0, h1])

private theorem torusTwistA_of : torusTwistA (of 0) = of 0 ∧ torusTwistA (of 1) = of 1 * of 0 := by
  constructor <;> simp [torusTwistA]

private theorem torusTwistB_of :
    torusTwistB (of 0) = of 0 * (of 1)⁻¹ ∧ torusTwistB (of 1) = of 1 := by
  constructor <;> simp [torusTwistB]

/-- The braid relation of the twists. -/
theorem torusTwist_braid :
    torusTwistA * torusTwistB * torusTwistA = torusTwistB * torusTwistA * torusTwistB := by
  refine mulAut_ext ?_ ?_ <;>
  · simp only [MulAut.mul_apply, map_mul, map_inv, torusTwistA_of, torusTwistB_of]
    group

/-- The fourth power of the product of three twists is the twist about the boundary, which acts by
conjugation. -/
theorem torusTwist_pow_four : (torusTwistA * torusTwistB * torusTwistA) ^ 4 =
    MulAut.conj (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹)⁻¹ := by
  have h0 : (torusTwistA * torusTwistB * torusTwistA) (of 0) = (of 1)⁻¹ := by
    simp only [MulAut.mul_apply, map_mul, map_inv, torusTwistA_of, torusTwistB_of]
    group
  have h1 : (torusTwistA * torusTwistB * torusTwistA) (of 1) = of 1 * of 0 * (of 1)⁻¹ := by
    simp only [MulAut.mul_apply, map_mul, map_inv, torusTwistA_of, torusTwistB_of]
    group
  generalize torusTwistA * torusTwistB * torusTwistA = s at h0 h1
  refine mulAut_ext ?_ ?_ <;> rw [MulAut.conj_apply] <;>
  · simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, map_mul, map_inv, h0, h1]
    group

/-- The commutator of the generators has infinite order modulo the centre. -/
theorem eq_zero_of_conj_zpow {k : ℤ}
    (h : MulAut.conj (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ : FreeGroup (Fin 2)) ^ k = 1) : k = 0 := by
  -- let the generators double and shift the rational numbers
  let ψ : FreeGroup (Fin 2) →* Equiv.Perm ℚ :=
    FreeGroup.lift ![Equiv.mulLeft₀ 2 two_ne_zero, Equiv.addRight 1]
  have hψ (k : ℤ) : ψ ((of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) ^ k) = Equiv.addRight (k : ℚ) := by
    have h1 : ψ (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) = Equiv.addRight 1 := by
      ext q
      simp [ψ]
      ring
    rw [map_zpow, h1]
    induction k with
    | zero => ext q; simp
    | succ n ih => rw [zpow_add_one, ih]; ext q; simp; ring
    | pred n ih => rw [zpow_sub_one, ih]; ext q; simp; ring
  have h' : (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ : FreeGroup (Fin 2)) ^ k * of 0 =
      of 0 * (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) ^ k := by
    have := DFunLike.congr_fun ((map_zpow _ _ k).trans h) (of 0)
    rwa [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
  have e := congrArg (fun v => ψ v 0) h'
  simp only [map_mul, hψ] at e
  have e' : (k : ℚ) = 2 * k := by simpa [ψ] using e
  exact_mod_cast (by linarith : (k : ℚ) = 0)

variable {G : Type*} [Group G] {a b : G}

/-- **The braid group on three strands acts faithfully on the group of the torus with one hole.**
If `a` and `b` generate a group, satisfy `a b a = b a b` and act on the free group of rank two by
the twists about two curves that meet once, then only the identity acts trivially. -/
theorem injective_of_torusTwists (h : a * b * a = b * a * b) (hG : Subgroup.closure {a, b} = ⊤)
    {φ : G →* MulAut (FreeGroup (Fin 2))} (ha : φ a = torusTwistA) (hb : φ b = torusTwistB) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun g hg => ?_
  have hM : exponentMatrix torusTwistA = !![1, 1; 0, 1] ∧
      exponentMatrix torusTwistB = !![1, 0; -1, 1] := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [exponentMatrix, exponents, torusTwistA_of, torusTwistB_of]
  obtain ⟨k, rfl⟩ := exists_zpow_of_matrix_eq_one h (g := g) (hG ▸ Subgroup.mem_top g)
    (ρ := exponentMatrix.comp φ) (by simp [ha, hM]) (by simp [hb, hM]) (by simp [hg])
  rw [map_zpow, map_pow, map_mul, map_mul, ha, hb, torusTwist_pow_four, map_inv, inv_zpow,
    inv_eq_one] at hg
  rw [eq_zero_of_conj_zpow hg, zpow_zero]

/-- A word in two letters which acts trivially on the free group of rank two, when the letters act
by the twists of the torus with one hole, is a consequence of the braid relation. -/
theorem mem_normalClosure_of_torusTwists {w : FreeGroup (Fin 2)}
    (hw : FreeGroup.lift ![torusTwistA, torusTwistB] w = 1) :
    w ∈ Subgroup.normalClosure {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹} := by
  set R : Set (FreeGroup (Fin 2)) := {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹} with hR
  have hr : ∀ r ∈ R, FreeGroup.lift ![torusTwistA, torusTwistB] r = 1 := by
    rintro _ rfl
    rw [map_mul, map_inv, mul_inv_eq_one]
    simpa using torusTwist_braid
  have hb : (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 : PresentedGroup R) =
      PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := R) rfl
  refine PresentedGroup.mk_eq_one_iff.1 (injective_of_torusTwists hb ?_
    (φ := PresentedGroup.toGroup hr) (PresentedGroup.toGroup.of hr) (PresentedGroup.toGroup.of hr)
    ?_)
  · rw [← PresentedGroup.closure_range_of]
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  · rw [map_one]
    exact hw

end Twists

end AdditionalLemmas.Lego
