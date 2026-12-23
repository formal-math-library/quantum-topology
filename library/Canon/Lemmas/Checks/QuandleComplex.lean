/-
The quandle cohomology groups, and the cocycles of degree two and three as their cocycles.
-/
import Canon.Algebra.Quandle.Cocycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The quandle cohomology groups

Carter, Jelsovsky, Kamada, Langford and Saito define the quandle cohomology groups by a chain
complex: `n`-chains are combinations of `n`-tuples, and the boundary of a tuple leaves out each
entry in turn, once as it is and once after the entry has acted on the entries before it.  Cochains
are normalised: they vanish on tuples with two equal neighbours.

This file builds that complex in every degree and compares the conditions of the library, which
are stated for functions of two and of three variables, with it.

## Main results

* `boundary_comp_boundary`, `boundary_mem_degenerate`: the complex, and its degenerate subcomplex.
* `isTwoCocycle_iff`, `isThreeCocycle_iff`: the cocycles of degree two and three are those of the
  complex.
* `areCohomologous_iff`: two `2`-cocycles are cohomologous exactly when they have the same class
  in the second quandle cohomology group.
-/

open Quandles

namespace Checks.QuandleComplex

/-! ### The chain complex -/

section Shelf

variable {X : Type*} [Shelf X] {n : ℕ}

/-- The tuple `x` without its entry `x i`, which has acted on all the entries before it. -/
def actNth (i : Fin (n + 1)) (x : Fin (n + 1) → X) (j : Fin n) : X :=
  if j.castSucc < i then x i ◃ x j.castSucc else x j.succ

/-- The entries of a tuple one of whose entries is left out. -/
theorem removeNth_eq {X : Type*} (i : Fin (n + 1)) (x : Fin (n + 1) → X) (j : Fin n) :
    i.removeNth x j = if j.castSucc < i then x j.castSucc else x j.succ :=
  apply_ite x _ _ _

/-- The part of the boundary that belongs to one entry. -/
def face (i : Fin (n + 1)) :
    FreeAbelianGroup (Fin (n + 1) → X) →+ FreeAbelianGroup (Fin n → X) :=
  FreeAbelianGroup.lift fun x =>
    FreeAbelianGroup.of (i.removeNth x) - FreeAbelianGroup.of (actNth i x)

/-- Two entries are left out in either order. -/
theorem faces_comm {i j : Fin (n + 1)} (h : i ≤ j) (x : Fin (n + 2) → X) :
    i.removeNth (j.succ.removeNth x) = j.removeNth (i.castSucc.removeNth x) ∧
      actNth i (j.succ.removeNth x) = j.removeNth (actNth i.castSucc x) ∧
      i.removeNth (actNth j.succ x) = actNth j (i.castSucc.removeNth x) ∧
      actNth i (actNth j.succ x) = actNth j (actNth i.castSucc x) := by
  rw [Fin.le_def] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;>
    simp only [removeNth_eq, actNth, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;>
    first
      | rfl
      | omega
      | exact Shelf.self_distrib.symm

/-- The parts of the boundary satisfy the relations of a complex. -/
theorem face_comp_face {i j : Fin (n + 1)} (h : i ≤ j) :
    (face (X := X) i).comp (face j.succ) = (face j).comp (face i.castSucc) := by
  ext x
  obtain ⟨h1, h2, h3, h4⟩ := faces_comm h x
  simp only [AddMonoidHom.comp_apply, face, FreeAbelianGroup.lift_apply_of, map_sub, h1, h2, h3, h4]
  abel

/-- The boundary of an `n + 1`-tuple: each entry from the second one on is left out, once as it
is and once after it has acted on the entries before it. -/
def boundary (X : Type*) [Shelf X] (n : ℕ) :
    FreeAbelianGroup (Fin (n + 1) → X) →+ FreeAbelianGroup (Fin n → X) :=
  FreeAbelianGroup.lift fun x => ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) •
    (FreeAbelianGroup.of (i.succ.removeNth x) - FreeAbelianGroup.of (actNth i.succ x))

/-- The first entry acts on nothing, so it adds nothing to the boundary. -/
theorem boundary_eq_sum (c : FreeAbelianGroup (Fin (n + 1) → X)) :
    boundary X n c = -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • face i c := by
  suffices h : boundary X n = -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • face i by
    rw [h]
    simp
  ext x
  have h0 : actNth 0 x = Fin.tail x := by
    funext j
    simp [actNth, Fin.tail]
  simp [boundary, face, Fin.sum_univ_succ, h0, pow_succ, Finset.sum_neg_distrib]

/-- An alternating double sum over two entries, each of which may be left out first, is zero. -/
theorem alternating_sum_eq_zero {A : Type*} [AddCommGroup A]
    (a : Fin (n + 1) → Fin (n + 2) → A)
    (h : ∀ i j : Fin (n + 1), i ≤ j → a i j.succ = a j i.castSucc) :
    ∑ j : Fin (n + 2), ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)) • a i j = 0 := by
  have key : ∀ i j : Fin (n + 1), i ≤ j →
      (-1 : ℤ) ^ ((j.succ : ℕ) + (i : ℕ)) • a i j.succ +
        (-1 : ℤ) ^ ((i.castSucc : ℕ) + (j : ℕ)) • a j i.castSucc = 0 := fun i j hij => by
    rw [h i j hij, ← add_smul, Fin.val_succ, Fin.val_castSucc, add_right_comm, pow_succ,
      add_comm (i : ℕ), mul_neg_one, neg_add_cancel, zero_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => if hp : p.1.castSucc < p.2 then
    (p.2.pred (Fin.ne_zero_of_lt hp), p.1.castSucc) else
    (p.2.castLT ((Fin.le_def.1 (not_lt.1 hp)).trans_lt p.1.2), p.1.succ)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    by_cases hp : i.castSucc < j
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hp)
      dsimp only
      rw [dif_pos hp]
      exact key i k (Fin.castSucc_lt_succ_iff.1 hp)
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2
        (ne_of_lt ((not_lt.1 hp).trans_lt (Fin.castSucc_lt_last i)))
      dsimp only
      rw [dif_neg hp, add_comm]
      exact key k i (Fin.castSucc_le_castSucc_iff.1 (not_lt.1 hp))
  · rintro ⟨i, j⟩ - - e
    by_cases hp : i.castSucc < j
    · rw [dif_pos hp, Prod.mk.injEq] at e
      exact hp.ne e.2
    · rw [dif_neg hp, Prod.mk.injEq] at e
      exact hp (e.2 ▸ Fin.castSucc_lt_succ)
  · exact fun _ _ => Finset.mem_univ _
  · rintro ⟨i, j⟩ -
    by_cases hp : i.castSucc < j
    · have : ¬ (j.pred (Fin.ne_zero_of_lt hp)).castSucc < i.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at hp ⊢
        omega
      simp only [dif_pos hp, dif_neg this, Fin.castLT_castSucc, Fin.succ_pred]
    · have : j < i.succ := (not_lt.1 hp).trans_lt Fin.castSucc_lt_succ
      simp only [dif_neg hp, Fin.castSucc_castLT, dif_pos this, Fin.pred_succ]

/-- The boundary of a boundary is zero. -/
theorem boundary_comp_boundary : (boundary X n).comp (boundary X (n + 1)) = 0 := by
  ext x
  simp only [AddMonoidHom.comp_apply, boundary_eq_sum, map_neg, map_sum, map_zsmul,
    AddMonoidHom.zero_apply, neg_neg, Finset.sum_neg_distrib, smul_neg, Finset.smul_sum, smul_smul,
    ← pow_add]
  exact alternating_sum_eq_zero (fun i j => face i (face j (FreeAbelianGroup.of x)))
    fun i j hij => DFunLike.congr_fun (face_comp_face hij) _

end Shelf

/-! ### The quandle cohomology groups -/

section Quandle

variable {X : Type*} [Quandle X] {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The chains generated by the tuples with two equal neighbours. -/
def degenerate (X : Type*) (n : ℕ) : AddSubgroup (FreeAbelianGroup (Fin n → X)) :=
  AddSubgroup.closure
    {c | ∃ x : Fin n → X, (∃ i j : Fin n, (j : ℕ) = i + 1 ∧ x i = x j) ∧
      c = FreeAbelianGroup.of x}

omit [Quandle X] in
/-- A tuple with two equal neighbours is a degenerate chain. -/
theorem of_mem_degenerate {x : Fin n → X} {i j : Fin n} (hij : (j : ℕ) = i + 1) (h : x i = x j) :
    FreeAbelianGroup.of x ∈ degenerate X n :=
  AddSubgroup.subset_closure ⟨x, ⟨i, j, hij, h⟩, rfl⟩

/-- The degenerate chains form a subcomplex. -/
theorem boundary_mem_degenerate {c : FreeAbelianGroup (Fin (n + 1) → X)}
    (hc : c ∈ degenerate X (n + 1)) : boundary X n c ∈ degenerate X n := by
  suffices h : degenerate X (n + 1) ≤ (degenerate X n).comap (boundary X n) from h hc
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, ⟨i, j, hij, hx⟩, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_comap, boundary_eq_sum]
  have hne : j ≠ i := fun e => by simp [e] at hij
  have hpair : face i (FreeAbelianGroup.of x) = face j (FreeAbelianGroup.of x) := by
    have hk : ∀ k : Fin n, (k : ℕ) = i → k.castSucc = i ∧ k.succ = j := fun k h =>
      ⟨Fin.ext h, Fin.ext (by simp [h, hij])⟩
    rw [face, face, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
    congr 2 <;> funext k <;> simp only [removeNth_eq, actNth, Fin.lt_def, Fin.val_castSucc, hij] <;>
      split_ifs with h1 h2 h2
    · rfl
    · omega
    · rw [(hk k (by omega)).1, (hk k (by omega)).2, hx]
    · rfl
    · rw [hx]
    · omega
    · rw [(hk k (by omega)).1, (hk k (by omega)).2, ← hx, Quandle.fix]
    · rfl
  have hrest : ∀ k, k ≠ i → k ≠ j → face k (FreeAbelianGroup.of x) ∈ degenerate X n := by
    intro k hi hj
    rw [Ne, Fin.ext_iff] at hi hj
    rw [face, FreeAbelianGroup.lift_apply_of]
    rcases lt_or_ge (k : ℕ) i with h | h
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt (Fin.lt_def.2 h))
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt (a := k) (b := j) (by
        rw [Fin.lt_def]; omega))
      simp only [Fin.val_succ] at h hij hj
      refine sub_mem (of_mem_degenerate (i := i') (j := j') (by omega) ?_)
        (of_mem_degenerate (i := i') (j := j') (by omega) ?_) <;>
        simp only [removeNth_eq, actNth, Fin.lt_def, Fin.val_castSucc] <;>
        rw [if_neg (by omega), if_neg (by omega), hx]
    · have hjk : (j : ℕ) < k := by omega
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (a := i) (b := k) (by
        rw [Fin.lt_def]; omega))
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (Fin.lt_def.2 hjk))
      simp only [Fin.val_castSucc] at h hij hjk
      refine sub_mem (of_mem_degenerate (i := i') (j := j') (by omega) ?_)
        (of_mem_degenerate (i := i') (j := j') (by omega) ?_) <;>
        simp only [removeNth_eq, actNth, Fin.lt_def, Fin.val_castSucc] <;>
        rw [if_pos (by omega), if_pos (by omega), hx]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩), ← add_assoc,
    ← hpair, ← add_smul, hij, pow_succ, mul_neg_one, add_neg_cancel, zero_smul, zero_add]
  refine neg_mem (sum_mem fun k hk => zsmul_mem (hrest k ?_ ?_) _)
  · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
  · exact (Finset.mem_erase.1 hk).1

/-- The quandle `n`-cocycles: homomorphisms that vanish on the degenerate chains and on the
boundaries. -/
def cocycles (X : Type*) [Quandle X] (A : Type*) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (FreeAbelianGroup (Fin n → X) →+ A) where
  carrier := {f | (∀ c ∈ degenerate X n, f c = 0) ∧ f.comp (boundary X n) = 0}
  zero_mem' := ⟨fun _ _ => rfl, rfl⟩
  add_mem' {f g} hf hg := ⟨fun c hc => by simp [hf.1 c hc, hg.1 c hc], by
    rw [AddMonoidHom.add_comp, hf.2, hg.2, add_zero]⟩
  neg_mem' {f} hf := ⟨fun c hc => by simp [hf.1 c hc], by
    rw [AddMonoidHom.neg_comp, hf.2, neg_zero]⟩

/-- The quandle `n + 1`-coboundaries: the coboundaries of the homomorphisms on `n`-chains that
vanish on the degenerate ones. -/
def coboundaries (X : Type*) [Quandle X] (A : Type*) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (FreeAbelianGroup (Fin (n + 1) → X) →+ A) where
  carrier := {g | ∃ f : FreeAbelianGroup (Fin n → X) →+ A,
    (∀ c ∈ degenerate X n, f c = 0) ∧ f.comp (boundary X n) = g}
  zero_mem' := ⟨0, fun _ _ => rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun c hc => by simp [hf c hc, hg c hc], rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun c hc => by simp [hf c hc], rfl⟩

/-- Coboundaries are cocycles. -/
theorem coboundaries_le_cocycles : coboundaries X A n ≤ cocycles X A (n + 1) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨fun c hc => hf _ (boundary_mem_degenerate hc), by
    rw [AddMonoidHom.comp_assoc, boundary_comp_boundary, AddMonoidHom.comp_zero]⟩

/-- The quandle cohomology group of degree `n + 1`. -/
abbrev Cohomology (X : Type*) [Quandle X] (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  cocycles X A (n + 1) ⧸ (coboundaries X A n).addSubgroupOf (cocycles X A (n + 1))

omit [Quandle X] in
/-- A homomorphism vanishes on the degenerate chains when it does on the tuples with two equal
neighbours. -/
theorem vanishes_iff (f : FreeAbelianGroup (Fin n → X) →+ A) :
    (∀ c ∈ degenerate X n, f c = 0) ↔ ∀ (x : Fin n → X) (i j : Fin n), (j : ℕ) = i + 1 →
      x i = x j → f (FreeAbelianGroup.of x) = 0 := by
  refine ⟨fun h x i j hij hx => h _ (of_mem_degenerate hij hx), fun h c hc => ?_⟩
  suffices hle : degenerate X n ≤ f.ker from hle hc
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, ⟨i, j, hij, hx⟩, rfl⟩
  exact h x i j hij hx

end Quandle

/-! ### The cocycles of the library -/

section Comparison

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- A function of two variables as a homomorphism on `2`-chains. -/
def twoCochain (φ : X → X → G) : FreeAbelianGroup (Fin 2 → X) →+ Additive G :=
  FreeAbelianGroup.lift fun x => Additive.ofMul (φ (x 0) (x 1))

/-- A function of three variables as a homomorphism on `3`-chains. -/
def threeCochain (θ : X → X → X → G) : FreeAbelianGroup (Fin 3 → X) →+ Additive G :=
  FreeAbelianGroup.lift fun x => Additive.ofMul (θ (x 0) (x 1) (x 2))

/-- The coboundary of a function of two variables. -/
theorem twoCochain_boundary (φ : X → X → G) (x : Fin 3 → X) :
    twoCochain φ (boundary X 2 (FreeAbelianGroup.of x)) =
      Additive.ofMul (φ (x 0) (x 2)) - Additive.ofMul (φ (x 1 ◃ x 0) (x 2)) +
        (Additive.ofMul (φ (x 2 ◃ x 0) (x 2 ◃ x 1)) - Additive.ofMul (φ (x 0) (x 1))) := by
  simp [twoCochain, boundary, Fin.sum_univ_two, removeNth_eq, actNth]

/-- The `2`-cocycles of the library are the quandle `2`-cocycles of the complex. -/
theorem isTwoCocycle_iff (φ : X → X → G) :
    Quandle.IsTwoCocycle φ ↔ twoCochain φ ∈ cocycles X (Additive G) 2 := by
  refine and_congr ?_ ?_
  · rw [vanishes_iff]
    refine ⟨fun h x i j hij hx => ?_, fun h x => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
        constructor <;> ext <;> simp <;> omega
      simp [twoCochain, ← hx, h]
    · simpa [twoCochain] using h ![x, x] 0 1 rfl rfl
  · refine ⟨fun h => ?_, fun h x y z => ?_⟩
    · refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
      rw [AddMonoidHom.comp_apply, twoCochain_boundary, sub_add_sub_comm, ← ofMul_mul, ← ofMul_mul,
        h, mul_comm, sub_self, AddMonoidHom.zero_apply]
    · have := DFunLike.congr_fun h (FreeAbelianGroup.of ![x, y, z])
      rw [AddMonoidHom.comp_apply, twoCochain_boundary, sub_add_sub_comm, ← ofMul_mul,
        ← ofMul_mul, AddMonoidHom.zero_apply, sub_eq_zero] at this
      simpa [mul_comm] using! Additive.ofMul.injective this

/-- The coboundary of a function of three variables. -/
theorem threeCochain_boundary (θ : X → X → X → G) (x : Fin 4 → X) :
    threeCochain θ (boundary X 3 (FreeAbelianGroup.of x)) =
      Additive.ofMul (θ (x 0) (x 2) (x 3)) - Additive.ofMul (θ (x 1 ◃ x 0) (x 2) (x 3)) +
        (Additive.ofMul (θ (x 2 ◃ x 0) (x 2 ◃ x 1) (x 3)) - Additive.ofMul (θ (x 0) (x 1) (x 3))) +
        (Additive.ofMul (θ (x 0) (x 1) (x 2)) -
          Additive.ofMul (θ (x 3 ◃ x 0) (x 3 ◃ x 1) (x 3 ◃ x 2))) := by
  simp [threeCochain, boundary, Fin.sum_univ_three, removeNth_eq, actNth]

/-- The `3`-cocycles of the library are the quandle `3`-cocycles of the complex. -/
theorem isThreeCocycle_iff (θ : X → X → X → G) :
    Quandle.IsThreeCocycle θ ↔ threeCochain θ ∈ cocycles X (Additive G) 3 := by
  refine and_congr ?_ ?_
  · rw [vanishes_iff]
    refine ⟨fun h x i j hij hx => ?_, fun h a b => ⟨?_, ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
        simp only [Fin.ext_iff]
        omega
      · simp [threeCochain, ← hx, (h _ _).1]
      · simp [threeCochain, ← hx, (h _ _).2]
    · simpa [threeCochain] using h ![a, a, b] 0 1 rfl rfl
    · simpa [threeCochain] using h ![a, b, b] 1 2 rfl rfl
  · refine ⟨fun h => ?_, fun h p q r s => ?_⟩
    · refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
      have := congrArg Additive.ofMul (h (x 0) (x 1) (x 2) (x 3))
      simp only [ofMul_mul] at this
      rw [AddMonoidHom.comp_apply, threeCochain_boundary, AddMonoidHom.zero_apply,
        ← sub_eq_zero.2 this]
      abel
    · have := DFunLike.congr_fun h (FreeAbelianGroup.of ![p, q, r, s])
      rw [AddMonoidHom.comp_apply, threeCochain_boundary, AddMonoidHom.zero_apply] at this
      apply Additive.ofMul.injective
      rw [← sub_eq_zero, ← this]
      simp only [ofMul_mul, Matrix.cons_val]
      abel

/-- The class of a `2`-cocycle in the second quandle cohomology group. -/
def twoClass {φ : X → X → G} (h : Quandle.IsTwoCocycle φ) : Cohomology X (Additive G) 1 :=
  QuotientAddGroup.mk ⟨twoCochain φ, (isTwoCocycle_iff φ).1 h⟩

/-- Every element of the second quandle cohomology group is the class of a `2`-cocycle. -/
theorem exists_twoClass (c : Cohomology X (Additive G) 1) :
    ∃ (φ : X → X → G) (h : Quandle.IsTwoCocycle φ), twoClass h = c := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  have e : twoCochain (fun x y => (f (FreeAbelianGroup.of ![x, y])).toMul) = f := by
    refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
    rw [twoCochain, FreeAbelianGroup.lift_apply_of, ofMul_toMul]
    congr 2
    funext i
    fin_cases i <;> rfl
  refine ⟨fun x y => (f (FreeAbelianGroup.of ![x, y])).toMul,
    (isTwoCocycle_iff _).2 (by rwa [e]), ?_⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext e)

/-- The coboundary of a function of one variable. -/
theorem comp_boundary_one (f : FreeAbelianGroup (Fin 1 → X) →+ Additive G) (x : Fin 2 → X) :
    f (boundary X 1 (FreeAbelianGroup.of x)) =
      f (FreeAbelianGroup.of ![x 0]) - f (FreeAbelianGroup.of ![x 1 ◃ x 0]) := by
  have h : Fin.removeNth 1 x = ![x 0] ∧ actNth 1 x = ![x 1 ◃ x 0] := by
    constructor <;> funext i <;> fin_cases i <;> rfl
  simp [boundary, h.1, h.2]

/-- Two `2`-cocycles are cohomologous exactly when they have the same class in the second quandle
cohomology group. -/
theorem areCohomologous_iff {φ φ' : X → X → G} (h : Quandle.IsTwoCocycle φ)
    (h' : Quandle.IsTwoCocycle φ') :
    Quandle.AreCohomologous φ φ' ↔ twoClass h = twoClass h' := by
  rw [twoClass, twoClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine ⟨fun ⟨ψ, hψ⟩ => ⟨FreeAbelianGroup.lift fun x => -Additive.ofMul (ψ (x 0)), ?_, ?_⟩,
    fun ⟨f, _, hf⟩ => ⟨fun x => (-f (FreeAbelianGroup.of ![x])).toMul, fun x y => ?_⟩⟩
  · refine (vanishes_iff _).2 fun x i j hij => ?_
    omega
  · refine FreeAbelianGroup.lift_ext _ _ fun x => ?_
    rw [AddMonoidHom.comp_apply, comp_boundary_one]
    simp only [twoCochain, FreeAbelianGroup.lift_apply_of, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      AddMonoidHom.add_apply, AddMonoidHom.neg_apply, hψ, ofMul_mul, ofMul_inv, Matrix.cons_val]
    abel
  · have := DFunLike.congr_fun hf (FreeAbelianGroup.of ![x, y])
    rw [AddMonoidHom.comp_apply, comp_boundary_one] at this
    simp only [twoCochain, FreeAbelianGroup.lift_apply_of, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      AddMonoidHom.add_apply, AddMonoidHom.neg_apply, Matrix.cons_val] at this
    apply Additive.ofMul.injective
    rw [ofMul_mul, ofMul_mul, ofMul_inv, ofMul_toMul, ofMul_toMul, neg_neg, add_assoc,
      neg_add_eq_sub, this, add_neg_cancel_left]

end Comparison

end Checks.QuandleComplex
