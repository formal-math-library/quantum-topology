/-
A-infinity modules over the dual numbers.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.BarEquivalence
import Canon.BorderedFloer.GroundedAlgebra.Sanity
import Mathlib.Algebra.DualNumber

/-!
# A∞ modules over the dual numbers

A strictly unital A∞ module over `F₂[X]/(X²)` is the same as a sequence of maps, the operations with
`n` inputs `X`, such that the composites of the `i`-th and the `j`-th with `i + j = n` add up to
zero for every `n`.

## Main definitions

* `BorderedFloer.AInfinityModuleTest.dualDGA`: the algebra `F₂[X]/(X²)`.
* `BorderedFloer.AInfinityModuleTest.dualModule`: the module of a sequence of maps.
-/

namespace BorderedFloer.AInfinityModuleTest

open GroundedAlgebraTest FurtherNotions

/-- The algebra `F₂[X]/(X²)` without differential, over the field with two elements. -/
def dualDGA : GroundedDGA (DualNumber (ZMod 2)) Unit where
  d := 0
  d_d _ := rfl
  d_mul _ _ := by simp
  ι _ := 1
  ι_mul_ι _ _ := by simp
  sum_ι := by simp
  d_ι _ := rfl
  ι_ne_zero _ := one_ne_zero

variable {G : Type}

/-- The maps `c n` on `n` inputs, times the coefficients of `X` in the inputs. -/
noncomputable def dualTop (c : ℕ → G → G →₀ ZMod 2) (as : List (DualNumber (ZMod 2))) :
    G → G →₀ ZMod 2 :=
  (as.map TrivSqZeroExt.snd).prod • c as.length

/-- The action of the constant part of a single input. -/
noncomputable def dualUnit : List (DualNumber (ZMod 2)) → G → G →₀ ZMod 2 :=
  withOneInput fun a => TrivSqZeroExt.fst a • rowOne

variable (c : ℕ → G → G →₀ ZMod 2)

/-- An input in front multiplies by its coefficient. -/
theorem dualTop_cons (a : DualNumber (ZMod 2)) :
    (fun as => dualTop c (a :: as)) =
      fun as => TrivSqZeroExt.snd a • dualTop (fun n => c (n + 1)) as :=
  funext fun as => by simp [dualTop, mul_smul]

/-- Multiples come out of a product of maps. -/
theorem smul_rowMul (r s : ZMod 2) (f g : G → G →₀ ZMod 2) :
    rowMul (r • f) (s • g) = (r * s) • rowMul f g := by
  obtain rfl | rfl := zmodTwo r <;> obtain rfl | rfl := zmodTwo s <;> simp

/-- Multiples come out of the sum over the splittings. -/
theorem smul_splitSum (r : ZMod 2) (f g : List (DualNumber (ZMod 2)) → G → G →₀ ZMod 2)
    (as : List (DualNumber (ZMod 2))) :
    splitSum (fun l => r • f l) g as = r • splitSum f g as := by
  obtain rfl | rfl := zmodTwo r
  · simp [splitSum_eq_sum]
  · simp

/-- Multiples come out of the terms of the algebra. -/
theorem smul_algebraTerms (r : ZMod 2) (f : List (DualNumber (ZMod 2)) → G → G →₀ ZMod 2)
    (as : List (DualNumber (ZMod 2))) :
    algebraTerms dualDGA (fun l => r • f l) as = r • algebraTerms dualDGA f as := by
  obtain rfl | rfl := zmodTwo r
  · simp [algebraTerms]
  · simp

/-- The constant part of the first input multiplies what follows. -/
theorem dualUnit_splitSum (a : DualNumber (ZMod 2))
    (f : List (DualNumber (ZMod 2)) → G → G →₀ ZMod 2) (as : List (DualNumber (ZMod 2))) :
    splitSum (fun l => dualUnit (a :: l)) f as = TrivSqZeroExt.fst a • f as := by
  rw [splitSum_eq_nil_mul _ _ fun l h => ?_]
  · simpa [dualUnit, withOneInput] using smul_rowMul (TrivSqZeroExt.fst a) 1 rowOne (f as)
  · obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h
    rfl

/-- The products of neighbouring inputs are those with a constant first or last input. -/
theorem algebraTerms_dualTop (as : List (DualNumber (ZMod 2))) :
    algebraTerms dualDGA (dualTop c) as =
      splitSum dualUnit (dualTop c) as + splitSum (dualTop c) dualUnit as := by
  induction as generalizing c with
  | nil => simp [algebraTerms_nil, splitSum_nil, dualUnit, withOneInput]
  | cons a t ih =>
    have hu : (dualUnit [] : G → G →₀ ZMod 2) = 0 := rfl
    rw [splitSum_cons, splitSum_cons, dualUnit_splitSum, dualTop_cons, smul_splitSum, hu,
      zero_rowMul, zero_add]
    cases t with
    | nil =>
      have e := smul_rowMul 1 (TrivSqZeroExt.fst a) (c 0) rowOne
      rw [one_smul, one_mul, rowMul_rowOne] at e
      rw [algebraTerms_singleton, splitSum_nil, hu, rowMul_zero, smul_zero, add_zero]
      simp [dualTop, dualDGA, dualUnit, withOneInput, e, AInfinityModule.matrix_add_self]
    | cons b t =>
      have key (r s r' s' : ZMod 2) (T S : G → G →₀ ZMod 2) :
          (r * s' + r' * s) • T + s • (r' • T + S) = r • s' • T + s • S := by
        rw [add_smul, mul_smul, mul_comm, mul_smul, smul_add, add_assoc, ← add_assoc (s • r' • T),
          AInfinityModule.matrix_add_self, zero_add]
      have h₀ : dualTop c (dualDGA.d a :: b :: t) = 0 := by simp [dualTop, dualDGA]
      have h₂ : (dualUnit (a :: b :: t) : G → G →₀ ZMod 2) = 0 := rfl
      have hm : TrivSqZeroExt.snd (a * b) = TrivSqZeroExt.fst a * TrivSqZeroExt.snd b +
          TrivSqZeroExt.fst b * TrivSqZeroExt.snd a := by simp [mul_comm]
      rw [algebraTerms_cons, h₀, dualTop_cons, smul_algebraTerms, ih, splitSum_cons dualUnit, hu,
        zero_rowMul, zero_add, zero_add, h₂, rowMul_zero, zero_add, dualUnit_splitSum,
        congrFun (dualTop_cons c (a * b)) t, congrFun (dualTop_cons c b) t, hm]
      exact key (TrivSqZeroExt.fst a) (TrivSqZeroExt.snd a) (TrivSqZeroExt.fst b)
        (TrivSqZeroExt.snd b) _ _

/-- The products of the parts without constants. -/
theorem splitSum_dualTop (as : List (DualNumber (ZMod 2))) :
    splitSum (dualTop c) (dualTop c) as = (as.map TrivSqZeroExt.snd).prod •
      ∑ j ∈ Finset.range (as.length + 1), rowMul (c j) (c (as.length - j)) := by
  rw [splitSum_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dualTop, dualTop, smul_rowMul, ← List.prod_append, ← List.map_append, List.take_append_drop,
    List.length_take, List.length_drop, min_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

/-- Two constant inputs. -/
theorem splitSum_dualUnit (as : List (DualNumber (ZMod 2))) :
    splitSum dualUnit dualUnit as = algebraTerms dualDGA (dualUnit (G := G)) as := by
  rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [splitSum_nil, algebraTerms_nil, dualUnit, withOneInput]
  · rw [splitSum_cons, dualUnit_splitSum, algebraTerms_singleton]
    simp [dualDGA, dualUnit, withOneInput]
  · have hu : (dualUnit [] : G → G →₀ ZMod 2) = 0 := rfl
    have h₀ : dualUnit (dualDGA.d a :: b :: t) = (0 : G → G →₀ ZMod 2) := rfl
    rw [splitSum_cons, dualUnit_splitSum, hu, zero_rowMul, zero_add, algebraTerms_cons, h₀,
      zero_add, algebraTerms_eq_zero _ fun l hl => ?_, add_zero]
    · cases t with
      | nil => simp [dualUnit, withOneInput, mul_smul]
      | cons e t => exact smul_zero _
    · obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hl
      rfl

/-- The maps on the coefficients of `X` are balanced. -/
theorem isBalanced_dualTop : IsBalanced dualDGA (fun _ => ()) (fun _ => ()) (dualTop c) :=
  ⟨fun _ _ _ _ => by simp [dualTop, mul_add, add_mul, add_smul], fun _ _ _ _ _ => by simp [dualDGA],
    fun _ _ _ _ _ => by simp [dualDGA], fun _ _ _ _ _ => by simp [dualDGA], fun _ _ _ => rfl⟩

/-- They vanish on lists that contain one. -/
theorem vanishesOnOne_dualTop : VanishesOnOne (dualTop c) := fun as h => by
  rw [dualTop, List.prod_eq_zero (List.mem_map.2 ⟨1, h, TrivSqZeroExt.snd_one⟩), zero_smul]

variable {c}

/-- The module of a sequence of maps. -/
noncomputable def dualModule
    (hc : ∀ n, ∑ j ∈ Finset.range (n + 1), rowMul (c j) (c (n - j)) = 0) :
    AInfinityModule dualDGA where
  Gen := G
  idem _ := ()
  op := dualTop c + dualUnit
  balanced := by
    refine IsBalanced.add_family dualDGA (isBalanced_dualTop c) ⟨fun pre a b post => ?_,
      fun pre a i b post => ?_, fun i a post x y => ?_, fun pre a i x y => ?_, fun _ _ _ => rfl⟩
    · rcases pre with _ | ⟨p, pre⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
        simp [dualUnit, withOneInput, add_smul]
    · simp [dualDGA]
    · simp [dualDGA]
    · simp [dualDGA]
  op_one x := by simp [dualTop, dualUnit, withOneInput, rowOne]
  op_one_mem as h h1 := by
    rw [Pi.add_apply, vanishesOnOne_dualTop c as h1, zero_add]
    rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at h
    · simp at h
    · rfl
  relation as := by
    have h : splitSum (dualTop c) (dualTop c) as = 0 := by
      rw [splitSum_dualTop, hc, smul_zero]
    have key (u v w : G → G →₀ ZMod 2) : 0 + u + (v + w) + (v + u + w) = 0 := by
      rw [show 0 + u + (v + w) + (v + u + w) = u + v + w + (u + v + w) by abel,
        AInfinityModule.matrix_add_self]
    rw [splitSum_add_left, splitSum_add_right, splitSum_add_right, algebraTerms_add, h,
      algebraTerms_dualTop, ← splitSum_dualUnit, key]

/-- The operations on inputs `X` are the given maps. -/
theorem dualModule_op (hc : ∀ n, ∑ j ∈ Finset.range (n + 1), rowMul (c j) (c (n - j)) = 0) (n : ℕ) :
    (dualModule hc).op (List.replicate n DualNumber.eps) = c n := by
  have hu : dualUnit (List.replicate n DualNumber.eps) = (0 : G → G →₀ ZMod 2) := by
    rcases n with _ | _ | n
    · rfl
    · simp [dualUnit, withOneInput]
    · rfl
  change dualTop c _ + dualUnit _ = _
  rw [hu, add_zero, dualTop]
  simp

/-- Over an algebra spanned by one and an element `X`, an additive family that vanishes on the lists
with one and on those of inputs `X` vanishes, on all lists or on those of a given length on. -/
theorem eq_zero_of_replicate {A G' : Type*} [Ring A] [Algebra (ZMod 2) A] {X : A}
    (hX : ∀ a : A, ∃ r s : ZMod 2, a = r • 1 + s • X) {k : ℕ} {f : List A → G → G' →₀ ZMod 2}
    (hf : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (h₁ : ∀ as : List A, k ≤ as.length → 1 ∈ as → f as = 0)
    (h : ∀ n, k ≤ n → f (List.replicate n X) = 0) (as : List A) (has : k ≤ as.length) :
    f as = 0 := by
  suffices key : ∀ n, k ≤ n + as.length → f (List.replicate n X ++ as) = 0 by
    simpa using key 0 (by simpa using has)
  clear has
  induction as with
  | nil => simpa using h
  | cons a t ih =>
    intro n hn
    obtain ⟨r, s, rfl⟩ := hX a
    have hr : f (List.replicate n X ++ (r • 1) :: t) = 0 := by
      obtain rfl | rfl := zmodTwo r
      · rw [zero_smul, map_zero_input hf]
      · rw [one_smul]
        exact h₁ _ (by simpa using hn) (by simp)
    have hs : f (List.replicate n X ++ (s • X) :: t) = 0 := by
      obtain rfl | rfl := zmodTwo s
      · rw [zero_smul, map_zero_input hf]
      · rw [one_smul]
        have := ih (n + 1) (by simp at hn; omega)
        rwa [List.replicate_succ', List.append_assoc] at this
    rw [hf, hr, hs, add_zero]

end BorderedFloer.AInfinityModuleTest
