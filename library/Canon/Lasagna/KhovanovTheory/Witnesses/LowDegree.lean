/-
Functions of low degree on vector spaces over the field with two elements.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Functions of low degree

A function on a vector space over the field with two elements is a polynomial of degree less than
`n` if its `n`-fold differences vanish.  Degrees add under products, and the sums of a function over
the fibres of a linear map `V → W` raise the degree by `dim W - dim V` at most.

## Main definitions and results

* `Lasagna.lowDegree V n`: the functions of degree less than `n`.
* `Lasagna.prod_mem_lowDegree`: products.
* `Lasagna.sum_fibre_mem_lowDegree`: sums over fibres.
-/

open Module

noncomputable section

namespace Lasagna

/-- The functions of degree less than `n`: their `n`-fold differences vanish. -/
def lowDegree (V : Type) [AddCommGroup V] : ℕ → Submodule (ZMod 2) (V → ZMod 2)
  | 0 => ⊥
  | n + 1 => ⨅ v : V, (lowDegree V n).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x => x + v) - LinearMap.id)

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] {f g : V → ZMod 2} {m n : ℕ}

theorem mem_lowDegree_zero : f ∈ lowDegree V 0 ↔ f = 0 := Iff.rfl

theorem mem_lowDegree_succ :
    f ∈ lowDegree V (n + 1) ↔ ∀ v, (fun x => f (x + v) - f x) ∈ lowDegree V n := by
  rw [lowDegree, Submodule.mem_iInf]
  rfl

theorem lowDegree_mono : Monotone (lowDegree V) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun f hf => mem_lowDegree_succ.2 fun v => ih (mem_lowDegree_succ.1 hf v)

/-- Additive maps keep the degree. -/
theorem comp_mem_lowDegree (φ : W →+ V) (hf : f ∈ lowDegree V n) : f ∘ φ ∈ lowDegree W n := by
  induction n generalizing f with
  | zero => rw [mem_lowDegree_zero.1 hf]; exact zero_mem _
  | succ n ih =>
    refine mem_lowDegree_succ.2 fun w => ?_
    have h := ih (mem_lowDegree_succ.1 hf (φ w))
    convert h using 1
    funext x
    simp

/-- Translations keep the degree. -/
theorem translate_mem_lowDegree (v : V) (hf : f ∈ lowDegree V n) :
    (fun x => f (x + v)) ∈ lowDegree V n := by
  cases n with
  | zero => rw [mem_lowDegree_zero.1 hf]; exact zero_mem _
  | succ n =>
    convert add_mem (lowDegree_mono n.le_succ (mem_lowDegree_succ.1 hf v)) hf using 1
    funext x
    simp

/-- The functions of degree less than one are the constants. -/
theorem mem_lowDegree_one : f ∈ lowDegree V 1 ↔ ∀ x, f x = f 0 := by
  rw [mem_lowDegree_succ]
  constructor
  · intro h x
    have := congrFun (mem_lowDegree_zero.1 (h x)) 0
    simpa [sub_eq_zero] using this
  · intro h v
    refine mem_lowDegree_zero.2 (funext fun x => ?_)
    simp [h (x + v), h x]

/-- **Degrees add under products.** -/
theorem mul_mem_lowDegree (hf : f ∈ lowDegree V (m + 1)) (hg : g ∈ lowDegree V (n + 1)) :
    f * g ∈ lowDegree V (m + n + 1) := by
  induction h : m + n generalizing m n f g with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    rw [zero_add] at hf hg ⊢
    rw [mem_lowDegree_one] at hf hg ⊢
    intro x
    rw [Pi.mul_apply, Pi.mul_apply, hf x, hg x]
  | succ k ih =>
    refine mem_lowDegree_succ.2 fun v => ?_
    have e : (fun x => (f * g) (x + v) - (f * g) x) =
        (fun x => f (x + v) - f x) * (fun x => g (x + v)) + f * fun x => g (x + v) - g x := by
      funext x
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    rw [e]
    refine add_mem ?_ ?_
    · cases m with
      | zero =>
        rw [mem_lowDegree_zero.1 (mem_lowDegree_succ.1 hf v), zero_mul]
        exact zero_mem _
      | succ m => exact ih (mem_lowDegree_succ.1 hf v) (translate_mem_lowDegree v hg) (by omega)
    · cases n with
      | zero =>
        rw [mem_lowDegree_zero.1 (mem_lowDegree_succ.1 hg v), mul_zero]
        exact zero_mem _
      | succ n => exact ih hf (mem_lowDegree_succ.1 hg v) (by omega)

/-- Degrees add under products of finitely many functions. -/
theorem prod_mem_lowDegree {ι : Type} (s : Finset ι) {f : ι → V → ZMod 2} {m : ι → ℕ}
    (hf : ∀ i ∈ s, f i ∈ lowDegree V (m i + 1)) :
    ∏ i ∈ s, f i ∈ lowDegree V (∑ i ∈ s, m i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_lowDegree_one.2 fun _ => rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_lowDegree (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V] [Finite W]

open Classical in
/-- The sum of a function of low degree over a large fibre is zero. -/
theorem sum_fibre_eq_zero (φ : V →ₗ[ZMod 2] W) (hf : f ∈ lowDegree V m)
    (h : m + finrank (ZMod 2) W ≤ finrank (ZMod 2) V) (c : W) : ∑ x with φ x = c, f x = 0 := by
  induction m generalizing W f with
  | zero => simp [mem_lowDegree_zero.1 hf]
  | succ m ih =>
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by omega))
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (ZMod 2) v).1 hv0)
    replace hl : l v = 1 := by
      revert hl
      generalize l v = a
      revert a
      decide
    have key := ih (φ.prod l) (mem_lowDegree_succ.1 hf v) (by
      rw [finrank_prod, finrank_self]
      omega) (c, 0)
    have hne : ∀ x, l x ≠ 0 ↔ l (x + v) = 0 := fun x => by
      rw [map_add, hl]
      generalize l x = a
      revert a
      decide
    have hsum : ∑ x with φ x = c ∧ l x ≠ 0, f x = ∑ x with φ x = c ∧ l x = 0, f (x + v) :=
      Finset.sum_nbij' (· + v) (· + v)
        (fun x hx => by
          have hx' := (Finset.mem_filter.1 hx).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [map_add, LinearMap.mem_ker.1 hv, add_zero]; exact hx'.1, (hne x).1 hx'.2⟩)
        (fun x hx => by
          have hx' := (Finset.mem_filter.1 hx).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            rw [map_add, LinearMap.mem_ker.1 hv, add_zero]; exact hx'.1, (hne _).2 ?_⟩
          rw [add_assoc, ZModModule.add_self, add_zero]
          exact hx'.2)
        (fun x _ => by rw [add_assoc, ZModModule.add_self, add_zero])
        (fun x _ => by rw [add_assoc, ZModModule.add_self, add_zero])
        (fun x _ => by rw [add_assoc, ZModModule.add_self, add_zero])
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => l x = 0), Finset.filter_filter,
      Finset.filter_filter, hsum, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr ?_ fun x _ => ?_) key
    · ext x
      simp [Prod.ext_iff]
    · rw [CharTwo.sub_eq_add, add_comm]

open Classical in
/-- **Sums over the fibres of a linear map** raise the degree by the difference of the dimensions
at most. -/
theorem sum_fibre_mem_lowDegree {r : ℕ} (φ : V →ₗ[ZMod 2] W) (hf : f ∈ lowDegree V m)
    (h : m + finrank (ZMod 2) W ≤ finrank (ZMod 2) V + r) :
    (fun c => ∑ x with φ x = c, f x) ∈ lowDegree W r := by
  induction r generalizing V with
  | zero => exact mem_lowDegree_zero.2 (funext fun c => sum_fibre_eq_zero φ hf h c)
  | succ r ih =>
    refine mem_lowDegree_succ.2 fun w => ?_
    have key := ih (V := V × ZMod 2) (φ.coprod (LinearMap.toSpanSingleton (ZMod 2) W w))
      (comp_mem_lowDegree (AddMonoidHom.fst V (ZMod 2)) hf) (by
        rw [finrank_prod, finrank_self]
        omega)
    convert key using 1
    funext c
    rw [CharTwo.sub_eq_add, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∑ y : ZMod 2, (if φ.coprod (LinearMap.toSpanSingleton (ZMod 2) W w) (x, y) = c then
        (f ∘ AddMonoidHom.fst V (ZMod 2)) (x, y) else 0) =
        (if φ x = c then f x else 0) + if φ x + w = c then f x else 0 := by
      refine (Fin.sum_univ_two _).trans (congrArg₂ (· + ·) (if_congr ?_ rfl rfl)
        (if_congr ?_ rfl rfl))
      · show φ x + (0 : ZMod 2) • w = c ↔ _
        rw [zero_smul, add_zero]
      · show φ x + (1 : ZMod 2) • w = c ↔ _
        rw [one_smul]
    rw [h2, add_comm]
    refine congrArg _ (if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl)
    · rw [e, add_assoc, ZModModule.add_self, add_zero]
    · rw [← e, add_assoc, ZModModule.add_self, add_zero]

end Lasagna

end
