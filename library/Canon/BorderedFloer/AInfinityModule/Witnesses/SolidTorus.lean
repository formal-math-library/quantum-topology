/-
The type A module of a solid torus.
-/
import Canon.BorderedFloer.GroundedAlgebra.Sanity
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity
import Mathlib.Tactic.Ring

/-!
# The solid torus

The module of the solid torus over the algebra of the torus has one generator and an operation for
every number of loops of length two between the second chord and the first.

## Main definitions

* `BorderedFloer.AInfinityModuleTest.solidTorus`: the module.
-/

namespace BorderedFloer.AInfinityModuleTest

open GroundedAlgebraTest FurtherNotions
open _root_.BorderedFloer.TorusAlgebra (e₀ e₁ r₁ r₂ r₃ r₁₂ r₂₃ r₁₂₃)

/-- Sum over the splittings of a list, recursively. -/
def conv (f g : List TorusAlgebra → ZMod 2) : List TorusAlgebra → ZMod 2
  | [] => f [] * g []
  | a :: as => f [] * g (a :: as) + conv (fun t => f (a :: t)) g as

/-- Sum over the products of neighbours in a list, recursively. -/
def merge (f : List TorusAlgebra → ZMod 2) : List TorusAlgebra → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: r => f (a * b :: r) + merge (fun t => f (a :: t)) (b :: r)

/-- The recursive sum is the sum over the splittings. -/
theorem conv_eq (g : List TorusAlgebra → ZMod 2) : ∀ (as : List TorusAlgebra) (f),
    ∑ j ∈ Finset.range (as.length + 1), f (as.take j) * g (as.drop j) = conv f g as
  | [], f => by simp [conv]
  | a :: as, f => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
    rw [conv_eq g as fun t => f (a :: t), conv, add_comm]

/-- The recursive sum is the sum over the products of neighbours. -/
theorem merge_eq : ∀ (as : List TorusAlgebra) (f : List TorusAlgebra → ZMod 2),
    (∑ l : Fin (as.length - 1), f (as.take (l : ℕ) ++
      (as[(l : ℕ)]'(by omega) * as[(l : ℕ) + 1]'(by omega)) :: as.drop ((l : ℕ) + 2))) = merge f as
  | [], f => by simp [merge]
  | [a], f => by simp [merge]
  | a :: b :: r, f => by
    rw [merge, ← merge_eq (b :: r) fun t => f (a :: t)]
    exact Fin.sum_univ_succ (n := r.length) _

/-- A constant in the first value of a family adds its multiple to the splittings. -/
theorem conv_affine (g : List TorusAlgebra → ZMod 2) :
    ∀ (as : List TorusAlgebra) (c u : ZMod 2) (f),
      conv (fun t => c * f t + if t = [] then u else 0) g as = c * conv f g as + u * g as
  | [], c, u, f => by simp [conv]; ring
  | a :: as, c, u, f => by
    have h := conv_affine g as c 0 fun t => f (a :: t)
    simp only [conv, reduceCtorEq, if_false, ite_self, add_zero, zero_mul] at h ⊢
    rw [h]
    simp
    ring

/-- A value without inputs does not enter the products of neighbours. -/
theorem merge_affine : ∀ (as : List TorusAlgebra) (c u : ZMod 2) (f),
    merge (fun t => c * f t + if t = [] then u else 0) as = c * merge f as
  | [], c, u, f => by simp [merge]
  | [a], c, u, f => by simp [merge]
  | a :: b :: r, c, u, f => by
    have h := merge_affine (b :: r) c 0 fun t => f (a :: t)
    simp only [merge, reduceCtorEq, if_false, ite_self, add_zero] at h ⊢
    rw [h]
    ring

/-- Any number of loops of length two and then the first chord. -/
def chordWord : List TorusAlgebra → ZMod 2
  | [] => 0
  | b :: t => r₁₂ b * chordWord t + if t = [] then (r₁ b) else 0

/-- The operations on the one generator of the solid torus. -/
def solidWord : List TorusAlgebra → ZMod 2
  | [] => 0
  | a :: t => r₂ a * chordWord t + if t = [] then (e₁ a) else 0

/-- The induction behind the relations of the solid torus. -/
theorem chordWord_relation : ∀ (b : TorusAlgebra) (t : List TorusAlgebra),
    conv chordWord solidWord (b :: t) + merge chordWord (b :: t) + e₀ b * chordWord t = 0
  | b, [] => by simp [conv, merge, chordWord, solidWord]
  | b, c :: r => by
    have ih := chordWord_relation c r
    have hc : conv chordWord solidWord (b :: c :: r) =
        (r₁₂ b) * conv chordWord solidWord (c :: r) + r₁ b * solidWord (c :: r) := by
      rw [conv]
      simp only [chordWord, zero_mul, zero_add]
      exact conv_affine solidWord (c :: r) _ _ chordWord
    have hm : merge chordWord (b :: c :: r) =
        chordWord (b * c :: r) + r₁₂ b * merge chordWord (c :: r) := by
      rw [merge]
      exact congrArg _ (merge_affine (c :: r) _ _ chordWord)
    have e12 : r₁₂ (b * c) = e₀ b * r₁₂ c + r₁₂ b * e₀ c + r₁ b * r₂ c := by
      simp [TorusAlgebra.mul_def]
    have e1 : r₁ (b * c) = e₀ b * r₁ c + r₁ b * e₁ c := by simp [TorusAlgebra.mul_def]
    rw [hc, hm]
    generalize conv chordWord solidWord (c :: r) = X at ih ⊢
    generalize merge chordWord (c :: r) = Y at ih ⊢
    simp only [chordWord, solidWord, e12, e1] at ih ⊢
    generalize chordWord r = Q at ih ⊢
    have hX : X = Y + e₀ c * Q := by
      have h := eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans ih)
      rwa [ZMod.neg_eq_self_mod_two] at h
    subst hX
    by_cases hr : r = [] <;> simp only [hr, reduceIte] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero]

/-- The relations of the solid torus. -/
theorem solidWord_relation : ∀ as : List TorusAlgebra,
    conv solidWord solidWord as + merge solidWord as = 0
  | [] => by simp [conv, merge, solidWord]
  | [a] => by simp [conv, merge, solidWord]
  | a :: c :: r => by
    have ih := chordWord_relation c r
    have hc : conv solidWord solidWord (a :: c :: r) =
        (r₂ a) * conv chordWord solidWord (c :: r) + e₁ a * solidWord (c :: r) := by
      rw [conv]
      simp only [solidWord, zero_mul, zero_add]
      exact conv_affine solidWord (c :: r) _ _ chordWord
    have hm : merge solidWord (a :: c :: r) =
        solidWord (a * c :: r) + r₂ a * merge chordWord (c :: r) := by
      rw [merge]
      exact congrArg _ (merge_affine (c :: r) _ _ chordWord)
    have e2 : r₂ (a * c) = e₁ a * r₂ c + r₂ a * e₀ c := by simp [TorusAlgebra.mul_def]
    have e1 : e₁ (a * c) = e₁ a * e₁ c := by simp [TorusAlgebra.mul_def]
    rw [hc, hm]
    generalize conv chordWord solidWord (c :: r) = X at ih ⊢
    generalize merge chordWord (c :: r) = Y at ih ⊢
    simp only [solidWord, e2, e1]
    generalize chordWord r = Q at ih ⊢
    have hX : X = Y + e₀ c * Q := by
      have h := eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans ih)
      rwa [ZMod.neg_eq_self_mod_two] at h
    subst hX
    by_cases hr : r = [] <;> simp only [hr, reduceIte] <;> ring_nf <;>
      simp [CharTwo.two_eq_zero]

/-- The words are additive in each input. -/
theorem word_add : ∀ (pre : List TorusAlgebra) (a b : TorusAlgebra) (post : List TorusAlgebra),
    chordWord (pre ++ (a + b) :: post) =
        chordWord (pre ++ a :: post) + chordWord (pre ++ b :: post) ∧
      solidWord (pre ++ (a + b) :: post) =
        solidWord (pre ++ a :: post) + solidWord (pre ++ b :: post)
  | [], a, b, post => by
    simp only [List.nil_append, chordWord, solidWord, TorusAlgebra.add_def]
    constructor <;> by_cases h : post = [] <;> simp [h] <;> ring
  | p :: pre, a, b, post => by
    have ih := (word_add pre a b post).1
    simp only [List.cons_append, chordWord, solidWord, ih]
    constructor <;> simp <;> ring

/-- An idempotent moves between neighbouring inputs of the words. -/
theorem word_middle : ∀ (pre : List TorusAlgebra) (a : TorusAlgebra) (i : ZMod 2)
    (b : TorusAlgebra) (post : List TorusAlgebra),
    chordWord (pre ++ a * TorusAlgebra.ι i :: b :: post) =
        chordWord (pre ++ a :: TorusAlgebra.ι i * b :: post) ∧
      solidWord (pre ++ a * TorusAlgebra.ι i :: b :: post) =
        solidWord (pre ++ a :: TorusAlgebra.ι i * b :: post)
  | [], a, i, b, post => by
    obtain rfl | rfl := zmodTwo i <;>
      simp [chordWord, solidWord, TorusAlgebra.mul_def, TorusAlgebra.ι]
  | p :: pre, a, i, b, post => by
    have ih := (word_middle pre a i b post).1
    simp only [List.cons_append, chordWord, solidWord, ih]
    constructor <;> simp

/-- An idempotent after the last input of the words is the second one. -/
theorem word_tail : ∀ (pre : List TorusAlgebra) (a : TorusAlgebra) (i : ZMod 2),
    chordWord (pre ++ [a * TorusAlgebra.ι i]) = (if i = 1 then chordWord (pre ++ [a]) else 0) ∧
      solidWord (pre ++ [a * TorusAlgebra.ι i]) = if i = 1 then solidWord (pre ++ [a]) else 0
  | [], a, i => by
    obtain rfl | rfl := zmodTwo i <;>
      simp [chordWord, solidWord, TorusAlgebra.mul_def, TorusAlgebra.ι]
  | p :: pre, a, i => by
    have ih := (word_tail pre a i).1
    simp only [List.cons_append, chordWord, solidWord, ih]
    constructor <;> split_ifs <;> simp_all

/-- The words vanish on a zero input. -/
theorem word_zero : ∀ as : List TorusAlgebra, (0 : TorusAlgebra) ∈ as →
    chordWord as = 0 ∧ solidWord as = 0
  | [], h => absurd h (by simp)
  | a :: t, h => by
    rcases List.mem_cons.1 h with e | h'
    · subst e; simp [chordWord, solidWord, TorusAlgebra.zero_def]
    · have ih := (word_zero t h').1
      have ht : t ≠ [] := List.ne_nil_of_mem h'
      simp [chordWord, solidWord, ih, ht]

/-- The words with two inputs or more vanish on the unit. -/
theorem word_one : ∀ as : List TorusAlgebra, (1 : TorusAlgebra) ∈ as →
    chordWord as = 0 ∧ (2 ≤ as.length → solidWord as = 0)
  | [], h => absurd h (by simp)
  | a :: t, h => by
    rcases List.mem_cons.1 h with e | h'
    · subst e
      refine ⟨by simp [chordWord, TorusAlgebra.one_def], fun ht => ?_⟩
      have : t ≠ [] := by rintro rfl; simp at ht
      simp [solidWord, TorusAlgebra.one_def, this]
    · have ih := (word_one t h').1
      have ht : t ≠ [] := List.ne_nil_of_mem h'
      simp [chordWord, solidWord, ih, ht]

/-- The operations of the solid torus on its generator. -/
noncomputable def solidOp (as : List TorusAlgebra) (x : Unit) : Unit →₀ ZMod 2 :=
  Finsupp.single x (solidWord as)

/-- The coefficient of the generator in an operation. -/
theorem solidOp_apply (as : List TorusAlgebra) (x y : Unit) : solidOp as x y = solidWord as :=
  Finsupp.single_eq_same

/-- The sum over the splittings for the solid torus. -/
theorem splitSum_solidOp (as : List TorusAlgebra) (x : Unit) :
    splitSum solidOp solidOp as x = Finsupp.single x (conv solidWord solidWord as) := by
  rw [← conv_eq, splitSum, Finsupp.single_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by simp [solidOp]

/-- The module of the solid torus: one generator in the second idempotent, with an operation for
every number of loops of length two between the second chord and the first. -/
noncomputable def solidTorus : AInfinityModule torusDGA where
  Gen := Unit
  idem _ := 1
  op := solidOp
  balanced :=
    { add := fun pre a b post => funext fun x => by
        simp [solidOp, (word_add pre a b post).2]
      middle := fun pre a i b post => funext fun x =>
        congrArg _ (word_middle pre a i b post).2
      head := fun i a post x y => by
        obtain rfl | rfl := zmodTwo i <;>
          simp [solidOp, solidWord, TorusAlgebra.mul_def, TorusAlgebra.ι, torusDGA]
      tail := fun pre a i x y => by
        rw [solidOp_apply, solidOp_apply]
        exact (word_tail pre a i).2.trans (if_congr eq_comm rfl rfl)
      nil := fun _ _ _ => rfl }
  op_one x := by simp [solidOp, solidWord, TorusAlgebra.one_def]
  op_one_mem as h h1 := funext fun x => by simp [solidOp, (word_one as h1).2 h]
  relation as := by
    have h₀ (l : Fin as.length) : solidOp (as.set (l : ℕ) (torusDGA.d as[(l : ℕ)])) = 0 :=
      funext fun x => by
        have h := (word_zero (as.set (l : ℕ) (torusDGA.d as[(l : ℕ)]))
          (List.mem_iff_getElem.2 ⟨l, by simp, by simp [torusDGA]⟩)).2
        simp [solidOp, h]
    refine funext fun x => Finsupp.ext fun y => ?_
    rw [algebraTerms, Finset.sum_eq_zero fun l _ => h₀ l, zero_add, Pi.add_apply,
      splitSum_solidOp, Finset.sum_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [solidOp_apply]
    rw [merge_eq as solidWord, Subsingleton.elim y x, Finsupp.single_eq_same]
    exact solidWord_relation as

/-- The coefficients of the operations of the solid torus. -/
theorem solidTorus_op (as : List TorusAlgebra) (x y : solidTorus.Gen) :
    solidTorus.op as x y = solidWord as :=
  solidOp_apply as x y

end BorderedFloer.AInfinityModuleTest
