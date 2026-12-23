/-
The strings of a lattice that is stable under Kashiwara's operators.
-/
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.Crystal.Loop.Sl2Lattice
import Canon.Lemmas.QuantumGroup.RatFuncInv

/-!
# Strings in the lattice of a crystal basis

Every vector of an integrable module `V` of a quantum group is in exactly one way a finite sum
`∑ m, F_i^(m) u_m` with `u_m` a head of `i`-strings of length at least `m`.  A subgroup of `V`
that is stable under Kashiwara's operators `ẽ_i`, `f̃_i` contains, with a weight vector `x`, the
heads `u_m` of `x` and the terms `F_i^(m) u_m` (`QuantumGroup.Uq.exists_string_of_stable`).
Hence the lattice of a crystal basis is spanned by the strings of its own vectors of highest
weight (`QuantumGroup.IsCrystalBasis.eq_span_string`).
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

namespace Uq

variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- On an integrable module, let `S` be a subgroup stable under `ẽ_i` and `f̃_i`.  A vector `x` of
`S` of weight `wt` is a finite sum `∑ m, F_i^(m) u_m` in which every `u_m` lies in `S`, is killed
by `E_i` and has the weight `wt + m α_i`, whose value on `root i` is `d i * l` with `l ≥ m` unless
`u_m = 0`; every term `F_i^(m) u_m` lies in `S` as well. -/
theorem exists_string_of_stable (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (S : AddSubgroup V) (he : ∀ x ∈ S, kashiwaraE q R V i x ∈ S)
    (hf : ∀ x ∈ S, kashiwaraF q R V i x ∈ S) {wt : Λ →+ ℤ} {x : V} (hxS : x ∈ S)
    (hx : x ∈ weightSpace q R V wt) :
    ∃ (N : ℕ) (u : ℕ → V), x = ∑ m ∈ Finset.range N, dividedF q R V i m (u m) ∧
      ∀ m, u m ∈ S ∧ u m ∈ weightSpace q R V (wt + m • R.pairing i) ∧ E k q R i • u m = 0 ∧
        (u m ≠ 0 → ∃ l : ℕ, m ≤ l ∧ (wt + m • R.pairing i) (R.root i) = (C.d i : ℤ) * l) ∧
        dividedF q R V i m (u m) ∈ S := by
  classical
  have hqi : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1 := zpow_ne_one_of_not_root hq i
  have hbij := stringSum_bijective i hqi hV hnE hnF
  obtain ⟨l, rfl⟩ := hbij.2 x
  let Lj : ℕ → AddSubgroup V := fun j =>
    S ⊓ (weightSpace q R V (wt + j • R.pairing i)).toAddSubgroup
  have key : ∀ n j : ℕ, j ≤ n →
      Crystal.dividedPowerInt (q ^ C.d i) (toEnd q R V (F k q R i)) ((n : ℤ) - j)
        ((l n : stringHead q R V i n) : V) ∈ Lj j := by
    intro n j hjn
    refine Crystal.component_mem_of_stable (q ^ C.d i) (stringHead q R V i)
      (toEnd q R V (F k q R i)) hbij (Crystal.antitone_stringHead _ _ _) Lj 0 ?_ ?_ l ?_
      (Nat.zero_le n) hjn
    · rintro j - y ⟨hyS, hyW⟩
      refine ⟨he y hyS, ?_⟩
      have h1 := kashiwaraE_mem_weightSpace i hqi hV hnE hnF hyW
      rwa [add_assoc, ← succ_nsmul] at h1
    · rintro j y ⟨hyS, hyW⟩
      refine ⟨hf y hyS, ?_⟩
      have h1 := kashiwaraF_mem_weightSpace i hqi hV hnE hnF hyW
      rwa [succ_nsmul, ← add_assoc, add_sub_cancel_right] at h1
    · rw [pow_zero, Module.End.one_apply]
      refine ⟨hxS, ?_⟩
      change _ ∈ weightSpace q R V (wt + 0 • R.pairing i)
      rwa [zero_smul, add_zero]
  have hl0 : ∀ j, l.support.sup id + 1 ≤ j → l j = 0 := by
    intro j hj
    by_contra hcon
    have h1 : j ∈ l.support := DFinsupp.mem_support_iff.mpr hcon
    have h2 : id j ≤ l.support.sup id := Finset.le_sup h1
    simp only [id] at h2
    omega
  refine ⟨l.support.sup id + 1, fun m => ((l m : stringHead q R V i m) : V), ?_, fun m => ?_⟩
  · refine (Crystal.stringSum_eq_sum_range _ _ _ 0 l _ hl0).trans
      (Finset.sum_congr rfl fun m _ => ?_)
    rw [add_zero]
    rfl
  · have h1 := key m m le_rfl
    rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at h1
    have h2 := key m 0 (Nat.zero_le m)
    rw [Nat.cast_zero, sub_zero] at h2
    have hE : E k q R i • ((l m : stringHead q R V i m) : V) = 0 :=
      Crystal.raise_eq_zero_of_mem_stringHead (l m).2
    refine ⟨h1.1, h1.2, hE, fun h0 => ?_, h2.1⟩
    obtain ⟨c, hc⟩ := dvd_weight_root hq i hnE hnF h1.2 h0
    have hK : toEnd q R V (K k q R (R.root i)) ((l m : stringHead q R V i m) : V) =
        (((q ^ C.d i) ^ c : kˣ) : k) • ((l m : stringHead q R V i m) : V) := by
      rw [toEnd_apply, h1.2 (R.root i), hc, zpow_mul, zpow_natCast]
    have hmc : (m : ℤ) ≤ c := by
      by_contra hcon
      exact h0 (Crystal.eq_zero_of_mem_stringHead_of_weight_lt hqi (l m).2 hK (not_le.mp hcon))
    exact ⟨c.toNat, by omega, by rw [hc, Int.toNat_of_nonneg (by omega)]⟩

end Uq

/-- The parameter `q` of `ℚ(q)` is not a root of unity: its powers with non-zero integer exponent
are not `1`. -/
theorem mk0_X_zpow_ne_one (m : ℤ) (hm : m ≠ 0) :
    Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m ≠ 1 := fun h =>
  ratFunc_X_zpow_ne_one hm (by simpa using congrArg Units.val h)

namespace IsCrystalBasis

open scoped Pointwise

variable {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] [Module ℚ M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable {L : Submodule Crystal.regularAtZero M}
variable {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- **The strings of the lattice of a crystal basis.**  Let `(L, B)` be a crystal basis of an
integrable module.  A vector `x` of `L` of weight `wt` is a finite sum `∑ m, F_i^(m) u_m` in
which every `u_m` lies in `L`, is killed by `E_i` and has the weight `wt + m α_i`, whose value on
`root i` is `d i * l` with `l ≥ m` unless `u_m = 0`; every term `F_i^(m) u_m` lies in `L`. -/
theorem exists_string (h : IsCrystalBasis R M L B) (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {x : M} (hxL : x ∈ L)
    (hx : x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt) :
    ∃ (N : ℕ) (u : ℕ → M),
      x = ∑ m ∈ Finset.range N,
        Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i m (u m) ∧
      ∀ m, u m ∈ L ∧
        u m ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M
          (wt + m • R.pairing i) ∧
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • u m = 0 ∧
        (u m ≠ 0 → ∃ l : ℕ, m ≤ l ∧ (wt + m • R.pairing i) (R.root i) = (C.d i : ℤ) * l) ∧
        Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i m (u m) ∈ L :=
  Uq.exists_string_of_stable mk0_X_zpow_ne_one i hM hnE hnF L.toAddSubgroup (h.stable_e i)
    (h.stable_f i) hxL hx

/-- **The lattice of a crystal basis is the sum of its strings.**  Let `(L, B)` be a crystal
basis of an integrable module.  For every `i`, the lattice `L` is the `A₀`-span of the vectors
`F_i^(m) u`, where `u` is a weight vector lying in `L` that is killed by `E_i`, of a weight whose
value on `root i` is `d i * l`, and `0 ≤ m ≤ l`. -/
theorem eq_span_string (h : IsCrystalBasis R M L B) (i : I)
    (hM : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
    (hnE : ∀ v : M, ∃ N : ℕ,
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • v = 0)
    (hnF : ∀ v : M, ∃ N : ℕ,
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ N • v = 0) :
    L = Submodule.span Crystal.regularAtZero
      {y : M | ∃ (m l : ℕ) (wt : Λ →+ ℤ) (u : M), m ≤ l ∧ wt (R.root i) = (C.d i : ℤ) * l ∧
        u ∈ L ∧ u ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt ∧
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • u = 0 ∧
        y = Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i m u} := by
  have hqi := Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [h.weight_sum] at hx
    refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span Crystal.regularAtZero
      {y : M | ∃ (m l : ℕ) (wt : Λ →+ ℤ) (u : M), m ≤ l ∧ wt (R.root i) = (C.d i : ℤ) * l ∧
        u ∈ L ∧ u ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt ∧
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i • u = 0 ∧
        y = Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i m u}) hx
      ?_ (Submodule.zero_mem _) fun a b ha hb => Submodule.add_mem _ ha hb
    rintro wt y ⟨hyL, hyW⟩
    obtain ⟨N, u, rfl, hu⟩ := h.exists_string i hM hnE hnF hyL hyW
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := hu m
    rcases eq_or_ne (u m) 0 with h0 | h0
    · rw [h0, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨l, hml, hl⟩ := h4 h0
      exact Submodule.subset_span ⟨m, l, _, u m, hml, hl, h1, h2, h3, rfl⟩
  · rintro y ⟨m, l, wt, u, hml, hl, huL, huW, hE, rfl⟩
    have hK : Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
        (R.root i) • u =
        ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ l • u := by
      rw [huW (R.root i), hl, zpow_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [← Uq.kashiwaraF_pow_apply i hqi hM hnE hnF hE hK m]
    have hpow : ∀ j : ℕ, ∀ z ∈ L,
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i ^ j) z ∈ L := by
      intro j
      induction j with
      | zero => intro z hz; simpa using hz
      | succ j ih =>
        intro z hz
        rw [pow_succ', Module.End.mul_apply]
        exact h.stable_f i _ (ih z hz)
    exact hpow m u huL

end IsCrystalBasis

end QuantumGroup
