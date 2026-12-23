/-
The entries of the Coxeter matrix are the orders of the products of two simple reflections.
-/
import Canon.Lemmas.RootSystem.Matsumoto
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Mathlib.GroupTheory.OrderOfElement

/-!
# The orders of products of two simple reflections

The Coxeter matrix of a Cartan datum is computed from the products `a i j * a j i`, with the entry
`0` for infinity.

## Main results

* `Checks.CoxeterOrders.orderOf_eq_coxeterMatrix`: the entry `m i j` is the order of `s_i s_j` in
  the Weyl group.
* `Checks.CoxeterOrders.coxeterMatrix_mem`: in finite type only `2`, `3`, `4`, `6` occur off the
  diagonal.
-/

open Finsupp QuantumGroup QuantumGroup.CartanDatum

namespace Checks.CoxeterOrders

variable {I : Type*} {C : CartanDatum I} {i j : I}

/-- One step of the powers of `s_i s_j` on `α_i`, for `p = a i j * a j i`. -/
def step (p : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((p - 1) * v.1 - p * v.2, v.1 - v.2)

/-- The powers of `s_i s_j` on the simple root `α_i`. -/
theorem iterate_single (k : ℕ) :
    (C.wordProd [i, j])^[k] (single i 1) =
      single i ((step (C.cartan i j * C.cartan j i))^[k] (1, 0)).1 +
        single j (-C.cartan j i * ((step (C.cartan i j * C.cartan j i))^[k] (1, 0)).2) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    set v := (step (C.cartan i j * C.cartan j i))^[k] (1, 0)
    refine Finsupp.ext fun l => ?_
    simp only [wordProd_cons, wordProd_nil, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, map_add,
      map_sub, rootLatticeReflection_single, C.cartan_diag, step, Finsupp.add_apply,
      Finsupp.sub_apply, single_apply]
    split_ifs <;> ring

/-- For `a i j * a j i ≥ 4` no power of `s_i s_j` is trivial. -/
theorem iterate_single_ne (hij : i ≠ j) (hp : 4 ≤ C.cartan i j * C.cartan j i) {k : ℕ}
    (hk : k ≠ 0) : (C.wordProd [i, j])^[k] (single i 1) ≠ single i 1 := by
  set p := C.cartan i j * C.cartan j i with hpdef
  have key (k : ℕ) : (k : ℤ) ≤ ((step p)^[k] (1, 0)).2 ∧
      2 * ((step p)^[k] (1, 0)).2 < ((step p)^[k] (1, 0)).1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := ih
      simp only [step]
      push_cast
      constructor <;> nlinarith
  intro h
  rw [iterate_single, ← hpdef] at h
  have h1 := DFunLike.congr_fun h j
  rw [Finsupp.add_apply, single_eq_of_ne hij.symm, single_eq_same, single_eq_of_ne hij.symm,
    zero_add, neg_mul, neg_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [hpdef, h1] at hp
    omega
  · have := (key k).1
    omega

variable [DecidableEq I]

/-- The braid relation of `s_i` and `s_j`, for the composite `g` of the two reflections. -/
theorem iterate_coxeterMatrix (hij : i ≠ j) (hp : C.cartan i j * C.cartan j i < 4)
    (g : (I →₀ ℤ) → I →₀ ℤ)
    (hg : ∀ μ, g μ = C.rootLatticeReflection i (C.rootLatticeReflection j μ)) (μ : I →₀ ℤ) :
    g^[C.coxeterMatrix i j] μ = μ := by
  have hi := C.rootLatticeReflection_rootLatticeReflection i
  have hj := C.rootLatticeReflection_rootLatticeReflection j
  rcases C.coxeterMatrix_cases hij hp with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [hm] <;>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hg]
  · have h0 : C.cartan i j = 0 := (mul_eq_zero.mp h).elim id C.cartan_eq_zero_symm
    rw [C.rootLatticeReflection_braid_two h0 μ, hj, hi]
  · rw [← C.rootLatticeReflection_braid_three hij h μ, hi, hj, hi]
  · rw [C.rootLatticeReflection_braid_four hij h μ, hj, hi, hj, hi]
  · rw [C.rootLatticeReflection_braid_six hij h μ, hj, hi, hj, hi, hj, hi]

/-- No smaller power of `s_i s_j` is trivial. -/
theorem iterate_single_ne_of_lt (hij : i ≠ j) (hp : C.cartan i j * C.cartan j i < 4) {k : ℕ}
    (hk : k < C.coxeterMatrix i j) (hk0 : 0 < k) :
    (C.wordProd [i, j])^[k] (single i 1) ≠ single i 1 := by
  intro h1
  rw [iterate_single] at h1
  have h2 := DFunLike.congr_fun h1 i
  have h3 := DFunLike.congr_fun h1 j
  rw [Finsupp.add_apply, single_eq_same, single_eq_of_ne hij, add_zero, single_eq_same] at h2
  rw [Finsupp.add_apply, single_eq_same, single_eq_of_ne hij.symm, zero_add,
    single_eq_of_ne hij.symm] at h3
  have hm := C.coxeterMatrix_cases hij hp
  generalize C.coxeterMatrix i j = m at hk hm
  generalize C.cartan i j = a at *
  generalize C.cartan j i = b at *
  rcases hm with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] at h2 h3 <;>
    interval_cases k <;> simp [step] at h2 h3
  all_goals rw [h3, mul_zero] at h; omega

/-- **The entry `m i j` of the Coxeter matrix is the order of `s_i s_j`**, which is infinite when
the entry is `0`. -/
theorem orderOf_eq_coxeterMatrix (g : AddMonoid.End (I →₀ ℤ))
    (hg : ∀ μ, g μ = C.rootLatticeReflection i (C.rootLatticeReflection j μ)) :
    orderOf g = C.coxeterMatrix i j := by
  have hpow (k : ℕ) (μ : I →₀ ℤ) : (g ^ k) μ = g^[k] μ :=
    congrFun (AddMonoid.End.coe_pow _ g k) μ
  rcases eq_or_ne i j with rfl | hij
  · rw [C.coxeterMatrix.diagonal, orderOf_eq_one_iff]
    exact AddMonoidHom.ext fun μ =>
      (hg μ).trans (C.rootLatticeReflection_rootLatticeReflection i μ)
  have hw : (g : (I →₀ ℤ) → I →₀ ℤ) = C.wordProd [i, j] := funext hg
  by_cases hp : C.cartan i j * C.cartan j i < 4
  · have h0 : 0 < C.coxeterMatrix i j := by
      rcases C.coxeterMatrix_cases hij hp with h | h | h | h <;> omega
    rw [orderOf_eq_iff h0]
    refine ⟨AddMonoidHom.ext fun μ => (hpow _ μ).trans (iterate_coxeterMatrix hij hp g hg μ),
      fun k hk hk0 h => iterate_single_ne_of_lt hij hp hk hk0 ?_⟩
    rw [← hw, ← hpow, h]
    rfl
  · have h0 : C.coxeterMatrix i j = 0 := by
      simp only [coxeterMatrix, Matrix.of_apply, if_neg hij]
      split_ifs <;> omega
    rw [h0, orderOf_eq_zero_iff']
    intro k hk h
    refine iterate_single_ne hij (not_lt.1 hp) hk.ne' ?_
    rw [← hw, ← hpow, h]
    rfl

/-- In finite type the entries of the Coxeter matrix off the diagonal are `2`, `3`, `4` or `6`. -/
theorem coxeterMatrix_mem [Fintype I] (hC : C.IsFiniteType) (hij : i ≠ j) :
    C.coxeterMatrix i j ∈ ({2, 3, 4, 6} : Set ℕ) := by
  rcases C.coxeterMatrix_cases hij (hC.cartan_mul_cartan_lt_four hij) with h | h | h | h <;>
    simp [h.2]

end Checks.CoxeterOrders
