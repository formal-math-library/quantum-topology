/-
The strings of a lattice of the negative part that is stable under Kashiwara's operators.
-/
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.Loop.Sl2Lattice

/-!
# Strings in the lattice of a crystal basis of the negative part

Every element of Lusztig's algebra `f` is in exactly one way a finite sum `∑ n, θ_i^(n) u_n` with
`e'_i (u_n) = 0`.  A subgroup of `f` that is stable under Kashiwara's operators `ẽ_i`, `f̃_i`
contains, with an element `x`, the elements `u_n` of `x` and the terms `θ_i^(n) u_n`
(`QuantumGroup.LusztigAlgebraB.exists_string_of_stable`).  Hence the lattice of a crystal basis of
`f` is spanned by the strings of its own elements killed by `e'_i`
(`QuantumGroup.LusztigAlgebraB.IsCrystalBasis.eq_span_string`).
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- Let `S` be a subgroup of `f` stable under `ẽ_i` and `f̃_i`.  An element `x` of `S` is a
finite sum `∑ n, θ_i^(n) u_n` in which every `u_n` lies in `S` and is killed by `e'_i`; every
term `θ_i^(n) u_n` lies in `S` as well. -/
theorem exists_string_of_stable (i : I) (S : AddSubgroup (LusztigAlgebraB C))
    (he : ∀ x ∈ S, kashiwaraE C i x ∈ S) (hf : ∀ x ∈ S, kashiwaraF C i x ∈ S)
    {x : LusztigAlgebraB C} (hx : x ∈ S) :
    ∃ (N : ℕ) (u : ℕ → LusztigAlgebraB C),
      x = ∑ n ∈ Finset.range N,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∧
      ∀ n, u n ∈ S ∧ der C i (u n) = 0 ∧
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∈ S := by
  classical
  have hbij := stringSum_bijective C i
  obtain ⟨l, rfl⟩ := hbij.2 x
  have key : ∀ n j : ℕ, j ≤ n →
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) ((n : ℤ) - j)
        ((l n : LinearMap.ker (der C i)) : LusztigAlgebraB C) ∈ S := by
    intro n j hjn
    refine Crystal.component_mem_of_stable _ (fun _ => LinearMap.ker (der C i))
      (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) hbij antitone_const (fun _ => S) 0
      (fun _ _ y hy => he y hy) (fun _ y hy => hf y hy) l ?_ (Nat.zero_le n) hjn
    rw [pow_zero, Module.End.one_apply]
    exact hx
  have hl0 : ∀ j, l.support.sup id + 1 ≤ j → l j = 0 := by
    intro j hj
    by_contra hcon
    have h1 : j ∈ l.support := DFinsupp.mem_support_iff.mpr hcon
    have h2 : id j ≤ l.support.sup id := Finset.le_sup h1
    simp only [id] at h2
    omega
  refine ⟨l.support.sup id + 1, fun n => ((l n : LinearMap.ker (der C i)) : LusztigAlgebraB C),
    ?_, fun n => ?_⟩
  · refine (Crystal.stringSum_eq_sum_range _ _ _ 0 l _ hl0).trans
      (Finset.sum_congr rfl fun n _ => ?_)
    rw [add_zero, Crystal.dividedPowerInt_mulLeft, LinearMap.mulLeft_apply]
  · have h1 := key n n le_rfl
    rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at h1
    have h2 := key n 0 (Nat.zero_le n)
    rw [Nat.cast_zero, sub_zero, Crystal.dividedPowerInt_mulLeft, LinearMap.mulLeft_apply] at h2
    exact ⟨h1, LinearMap.mem_ker.mp (l n).2, h2⟩

namespace IsCrystalBasis

variable {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
variable {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- **The strings of the lattice of a crystal basis of the negative part.**  Let `(L, B)` be a
crystal basis of `f`.  An element `x` of `L` is a finite sum `∑ n, θ_i^(n) u_n` in which every
`u_n` lies in `L` and is killed by `e'_i`; every term `θ_i^(n) u_n` lies in `L`. -/
theorem exists_string (h : IsCrystalBasis C L B) (i : I) {x : LusztigAlgebraB C} (hx : x ∈ L) :
    ∃ (N : ℕ) (u : ℕ → LusztigAlgebraB C),
      x = ∑ n ∈ Finset.range N,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∧
      ∀ n, u n ∈ L ∧ der C i (u n) = 0 ∧
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∈ L :=
  exists_string_of_stable i L.toAddSubgroup (h.stable_e i) (h.stable_f i) hx

/-- **The lattice of a crystal basis of the negative part is the sum of its strings.**  Let
`(L, B)` be a crystal basis of `f`.  For every `i`, the lattice `L` is the `A₀`-span of the
elements `θ_i^(n) u`, `n ≥ 0`, where `u` lies in `L` and is killed by `e'_i`. -/
theorem eq_span_string (h : IsCrystalBasis C L B) (i : I) :
    L = Submodule.span Crystal.regularAtZero
      {y : LusztigAlgebraB C | ∃ (n : ℕ) (u : LusztigAlgebraB C), u ∈ L ∧ der C i u = 0 ∧
        y = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * u} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    obtain ⟨N, u, rfl, hu⟩ := h.exists_string i hx
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.subset_span ⟨n, u n, (hu n).1, (hu n).2.1, rfl⟩
  · rintro y ⟨n, u, huL, hu, rfl⟩
    rw [← kashiwaraF_pow_apply_of_der_eq_zero C i n hu]
    have hpow : ∀ j : ℕ, ∀ z ∈ L, (kashiwaraF C i ^ j) z ∈ L := by
      intro j
      induction j with
      | zero => intro z hz; simpa using hz
      | succ j ih =>
        intro z hz
        rw [pow_succ', Module.End.mul_apply]
        exact h.stable_f i _ (ih z hz)
    exact hpow n u huL

end IsCrystalBasis

end LusztigAlgebraB

end QuantumGroup
