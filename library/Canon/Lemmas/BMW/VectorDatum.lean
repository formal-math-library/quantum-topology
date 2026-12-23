import Canon.Lemmas.BMW.Family
import Canon.YangBaxter.VectorRep

/-!
# The braiding data of the vector representations in closed form

The braiding data of the orthogonal and symplectic series are built in `Canon.Lemmas.BMW.Family`
by one-step extensions, which add a first and a last index.  This file reads the extended index
type as `Fin (n + 2)` and shows that the data so obtained on `Fin N` are given by the closed
formulas of `Canon.YangBaxter.VectorRep`: the braiding is `YangBaxter.vectorBraiding`, the cup and
the cap are given by the weights `YangBaxter.vectorWeight`, and the charge by the numbers
`YangBaxter.vectorRho`.  Hence the closed formulas satisfy all the relations of a braiding datum,
among them the Yang–Baxter equation.
-/

open Finset

namespace BMW

open Ext3 YangBaxter

/-- The bijection of the extended index type `lo | mid i | hi` over `Fin n` with `Fin (n + 2)`
that puts `lo` first and `hi` last. -/
def Ext3.equivFin (n : ℕ) : Ext3 (Fin n) ≃ Fin (n + 2) where
  toFun
    | lo => 0
    | mid i => ⟨i.val + 1, by omega⟩
    | hi => Fin.last (n + 1)
  invFun j :=
    if h0 : j.val = 0 then lo else if h : j.val ≤ n then mid ⟨j.val - 1, by omega⟩ else hi
  left_inv x := by
    rcases x with _ | i | _
    · simp
    · simp
    · simp
  right_inv j := by
    by_cases h0 : j.val = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h : j.val ≤ n
      · simp [h0, h, Fin.ext_iff]
        omega
      · simp [h0, h, Fin.ext_iff]
        omega

/-- The index `lo` goes to the first index. -/
theorem Ext3.equivFin_lo (n : ℕ) : Ext3.equivFin n lo = 0 := rfl

/-- The middle index `mid i` goes to the index `i + 1`. -/
theorem Ext3.equivFin_mid (n : ℕ) (i : Fin n) :
    Ext3.equivFin n (mid i) = ⟨i.val + 1, by omega⟩ := rfl

/-- The index `hi` goes to the last index. -/
theorem Ext3.equivFin_hi (n : ℕ) : Ext3.equivFin n hi = Fin.last (n + 1) := rfl

/-- The opposite index in the extended index type. -/
def Ext3.rev {n : ℕ} : Ext3 (Fin n) → Ext3 (Fin n)
  | lo => hi
  | mid i => mid (Fin.rev i)
  | hi => lo

/-- The bijection with `Fin (n + 2)` carries the opposite index to the opposite index. -/
theorem Ext3.rev_equivFin {n : ℕ} (x : Ext3 (Fin n)) :
    Fin.rev (Ext3.equivFin n x) = Ext3.equivFin n (Ext3.rev x) := by
  rcases x with _ | i | _
  · simp [Ext3.equivFin_lo, Ext3.equivFin_hi, Ext3.rev]
  · simp only [Ext3.equivFin_mid, Ext3.rev, Fin.ext_iff, Fin.val_rev]
    omega
  · simp [Ext3.equivFin_lo, Ext3.equivFin_hi, Ext3.rev]

end BMW

namespace BMW

open Ext3 YangBaxter

variable {K : Type*} [Field K]

section order

variable {n : ℕ}

/-- The first index lies before every middle index. -/
theorem Ext3.lo_lt_mid (i : Fin n) : Ext3.equivFin n lo < Ext3.equivFin n (mid i) := by
  rw [Ext3.equivFin_lo, Ext3.equivFin_mid, Fin.lt_def]
  simp

/-- The first index lies before the last one. -/
theorem Ext3.lo_lt_hi : Ext3.equivFin n lo < Ext3.equivFin n hi := by
  rw [Ext3.equivFin_lo, Ext3.equivFin_hi, Fin.lt_def]
  simp

/-- Every middle index lies before the last index. -/
theorem Ext3.mid_lt_hi (i : Fin n) : Ext3.equivFin n (mid i) < Ext3.equivFin n hi := by
  rw [Ext3.equivFin_mid, Ext3.equivFin_hi, Fin.lt_def, Fin.val_last]
  exact Nat.succ_lt_succ i.isLt

/-- The middle indices keep their order. -/
theorem Ext3.mid_lt_mid (i j : Fin n) :
    Ext3.equivFin n (mid i) < Ext3.equivFin n (mid j) ↔ i < j := by
  rw [Ext3.equivFin_mid, Ext3.equivFin_mid, Fin.lt_def, Fin.lt_def]
  exact Nat.succ_lt_succ_iff

/-- No index lies before the first one. -/
theorem Ext3.not_lt_lo (x : Ext3 (Fin n)) : ¬ Ext3.equivFin n x < Ext3.equivFin n lo := by
  rw [Ext3.equivFin_lo, Fin.lt_def]
  exact Nat.not_lt_zero _

/-- No index lies after the last one. -/
theorem Ext3.not_hi_lt (x : Ext3 (Fin n)) : ¬ Ext3.equivFin n hi < Ext3.equivFin n x := by
  have := (Ext3.equivFin n x).isLt
  rw [Ext3.equivFin_hi, Fin.lt_def, Fin.val_last]
  omega

end order

section weight

variable (ε : ℤˣ) (n : ℕ) (q : K)

/-- The numbers `2 (ρ, wt)` of the middle indices are those of the smaller index type. -/
theorem vectorRho_mid (i : Fin n) :
    vectorRho ε (n + 2) (Ext3.equivFin n (mid i)) = vectorRho ε n i := by
  simp only [vectorRho, Ext3.equivFin_mid]
  push_cast
  have h : ((n : ℤ) + 2 - 1 - 2 * ((i : ℤ) + 1)) = (n : ℤ) - 1 - 2 * (i : ℤ) := by ring
  rw [h]

/-- The number `2 (ρ, wt)` of the first index. -/
theorem vectorRho_lo : vectorRho ε (n + 2) (Ext3.equivFin n lo) = (n : ℤ) + 1 - ε := by
  simp only [vectorRho, Ext3.equivFin_lo]
  have h : (((n + 2 : ℕ) : ℤ) - 1 - 2 * (((0 : Fin (n + 2)) : ℕ) : ℤ)) = (n : ℤ) + 1 := by
    push_cast
    simp
    ring
  rw [h, sign_eq_one_iff.mpr (by positivity)]
  simp

/-- The number `2 (ρ, wt)` of the last index. -/
theorem vectorRho_hi : vectorRho ε (n + 2) (Ext3.equivFin n hi) = -((n : ℤ) + 1 - ε) := by
  simp only [vectorRho, Ext3.equivFin_hi]
  have h : (((n + 2 : ℕ) : ℤ) - 1 - 2 * ((Fin.last (n + 1) : ℕ) : ℤ)) = -((n : ℤ) + 1) := by
    push_cast
    simp
    ring
  rw [h, sign_eq_neg_one_iff.mpr (by
    have : (0 : ℤ) < (n : ℤ) + 1 := by positivity
    omega)]
  simp
  ring

/-- The weights `γ` of the middle indices are those of the smaller index type. -/
theorem vectorWeight_mid (i : Fin n) :
    vectorWeight ε (n + 2) q (Ext3.equivFin n (mid i)) = vectorWeight ε n q i := by
  simp only [vectorWeight, vectorRho_mid]
  have h : (2 * ((Ext3.equivFin n (mid i) : Fin (n + 2)) : ℕ) + 1 ≤ n + 2) ↔
      (2 * (i : ℕ) + 1 ≤ n) := by
    simp only [Ext3.equivFin_mid]
    omega
  simp only [h]

/-- The weight `γ` of the first index is `1`. -/
theorem vectorWeight_lo : vectorWeight ε (n + 2) q (Ext3.equivFin n lo) = 1 := by
  simp [vectorWeight, Ext3.equivFin_lo]

/-- The weight `γ` of the last index. -/
theorem vectorWeight_hi :
    vectorWeight ε (n + 2) q (Ext3.equivFin n hi) = ((ε : ℤ) : K) * q ^ (-((n : ℤ) + 1 - ε)) := by
  have h : ¬ (2 * ((Ext3.equivFin n hi : Fin (n + 2)) : ℕ) + 1 ≤ n + 2) := by
    rw [Ext3.equivFin_hi, Fin.val_last]
    omega
  rw [vectorWeight, if_neg h, vectorRho_hi]

end weight

end BMW

namespace BMW

open Ext3 YangBaxter

variable {K : Type*} [Field K]

/-- The braiding datum `d` on `Fin n` is the datum of the vector representation of the
orthogonal (`ε = 1`) or symplectic (`ε = -1`) quantum group with parameter `q`: its braiding is
`YangBaxter.vectorBraiding ε n q`, its cup and cap are given by the weights
`YangBaxter.vectorWeight ε n q`, its charge is `ε q ^ (-2 (ρ, wt))` and its twist parameter is
`ε q ^ (n - ε)`. -/
structure IsVector (ε : ℤˣ) (n : ℕ) (q : K) (d : Datum K K (Fin n)) : Prop where
  /-- The quantum parameter. -/
  q_eq : d.q = q
  /-- The twist parameter. -/
  a_eq : d.a = ((ε : ℤ) : K) * q ^ ((n : ℤ) - ε)
  /-- The braiding. -/
  X_eq : ∀ c e a b, d.X c e a b = vectorBraiding ε n q (c, e) (a, b)
  /-- The cup. -/
  C_eq : ∀ i j, d.C i j = if i = Fin.rev j then vectorWeight ε n q j else 0
  /-- The cap. -/
  D_eq : ∀ i j, d.D i j = if j = Fin.rev i then (vectorWeight ε n q i)⁻¹ else 0
  /-- The charge. -/
  μ_eq : ∀ i, d.μ i = ((ε : ℤ) : K) * q ^ (-vectorRho ε n i)

/-- The square of a sign is `1` in every field. -/
theorem intCast_units_mul_self (ε : ℤˣ) : (((ε : ℤ) : K)) * ((ε : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

/-- A sign is its own inverse in every field. -/
theorem intCast_units_inv (ε : ℤˣ) : (((ε : ℤ) : K))⁻¹ = ((ε : ℤ) : K) := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

/-- The inverse of `a q` for the datum of a vector representation. -/
theorem IsVector.inv_a_mul_q {ε : ℤˣ} {n : ℕ} {q : K} {d : Datum K K (Fin n)}
    (h : IsVector ε n q d) : (d.a * d.q)⁻¹ = ((ε : ℤ) : K) * q ^ (-((n : ℤ) + 1 - ε)) := by
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  have hε := intCast_units_mul_self (K := K) ε
  have hε0 : ((ε : ℤ) : K) ≠ 0 := fun h0 => by simp [h0] at hε
  rw [h.a_eq, h.q_eq, mul_assoc, ← zpow_add_one₀ hq, mul_inv, ← zpow_neg]
  have h1 : (((ε : ℤ) : K))⁻¹ = ((ε : ℤ) : K) := by
    field_simp
    linear_combination -hε
  rw [h1]
  congr 2
  ring

/-- The product `a q` for the datum of a vector representation. -/
theorem IsVector.a_mul_q {ε : ℤˣ} {n : ℕ} {q : K} {d : Datum K K (Fin n)}
    (h : IsVector ε n q d) : d.a * d.q = ((ε : ℤ) : K) * q ^ ((n : ℤ) + 1 - ε) := by
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  rw [h.a_eq, h.q_eq, mul_assoc, ← zpow_add_one₀ hq]
  congr 2
  ring

/-- The one-step extension of the datum of the vector representation on `Fin n`, read on
`Fin (n + 2)`, is the datum of the vector representation on `Fin (n + 2)`: the closed formulas
for the braiding, the cup, the cap and the charge satisfy the recursion of the extension. -/
theorem IsVector.extend {ε : ℤˣ} {n : ℕ} {q : K} {d : Datum K K (Fin n)}
    (h : IsVector ε n q d) : IsVector ε (n + 2) q (d.extend.reindex (Ext3.equivFin n)) := by
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  have hinv := h.inv_a_mul_q
  have hinv' : q⁻¹ * d.a⁻¹ = ((ε : ℤ) : K) * q ^ ((ε : ℤ) - ((n : ℤ) + 1)) := by
    rw [← mul_inv, mul_comm, ← h.q_eq, hinv, h.q_eq]
    congr 2
    ring
  have haq := h.a_mul_q
  have haq' : d.a * q = ((ε : ℤ) : K) * q ^ ((n : ℤ) + 1 - ε) := by rw [← haq, h.q_eq]
  have hD : d.a * q = (q ^ ((ε : ℤ) - ((n : ℤ) + 1)))⁻¹ * (((ε : ℤ) : K))⁻¹ := by
    rw [haq', ← zpow_neg, intCast_units_inv, mul_comm]
    congr 2
    ring
  refine ⟨h.q_eq, ?_, ?_, ?_, ?_, ?_⟩
  · change d.a * d.q ^ 2 = _
    rw [h.a_eq, h.q_eq, mul_assoc, ← zpow_natCast q 2, ← zpow_add₀ hq]
    congr 2
    push_cast
    ring
  · intro c e a b
    obtain ⟨c, rfl⟩ := (Ext3.equivFin n).surjective c
    obtain ⟨e, rfl⟩ := (Ext3.equivFin n).surjective e
    obtain ⟨a, rfl⟩ := (Ext3.equivFin n).surjective a
    obtain ⟨b, rfl⟩ := (Ext3.equivFin n).surjective b
    change extX d ((Ext3.equivFin n).symm _) ((Ext3.equivFin n).symm _)
      ((Ext3.equivFin n).symm _) ((Ext3.equivFin n).symm _) = _
    simp only [Equiv.symm_apply_apply]
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a with _ | a | _ <;>
      rcases b with _ | b | _ <;>
      simp [extX, vectorBraiding, h.X_eq, h.C_eq, h.D_eq, h.q_eq, Ext3.rev_equivFin, Ext3.rev,
        Ext3.lo_lt_mid, Ext3.lo_lt_hi, Ext3.mid_lt_hi, Ext3.mid_lt_mid, Ext3.not_lt_lo,
        Ext3.not_hi_lt, vectorWeight_mid, vectorWeight_lo, vectorWeight_hi] <;>
      (try rw [hinv']) <;> (try split_ifs) <;> ring
  · intro i j
    obtain ⟨i, rfl⟩ := (Ext3.equivFin n).surjective i
    obtain ⟨j, rfl⟩ := (Ext3.equivFin n).surjective j
    change extC d ((Ext3.equivFin n).symm _) ((Ext3.equivFin n).symm _) = _
    simp only [Equiv.symm_apply_apply]
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extC, h.C_eq, h.q_eq, Ext3.rev_equivFin, Ext3.rev, vectorWeight_mid, vectorWeight_lo,
        vectorWeight_hi]
    exact hinv'
  · intro i j
    obtain ⟨i, rfl⟩ := (Ext3.equivFin n).surjective i
    obtain ⟨j, rfl⟩ := (Ext3.equivFin n).surjective j
    change extD d ((Ext3.equivFin n).symm _) ((Ext3.equivFin n).symm _) = _
    simp only [Equiv.symm_apply_apply]
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extD, h.D_eq, h.q_eq, Ext3.rev_equivFin, Ext3.rev, vectorWeight_mid, vectorWeight_lo,
        vectorWeight_hi]
    exact hD
  · intro i
    obtain ⟨i, rfl⟩ := (Ext3.equivFin n).surjective i
    change extμ d ((Ext3.equivFin n).symm _) = _
    simp only [Equiv.symm_apply_apply]
    rcases i with _ | i | _ <;>
      simp [extμ, h.μ_eq, h.q_eq, vectorRho_mid, vectorRho_lo, vectorRho_hi] <;>
      first | exact hinv' | exact haq'

end BMW

namespace BMW

open Ext3 YangBaxter

variable (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)

/-- The braiding datum of the vector representation of the quantum group of `so_N`, built from
the data on `Fin 0` and on `Fin 1` by one-step extensions. -/
def orthDatum : ∀ N : ℕ, Datum K K (Fin N)
  | 0 => (Datum.emptyOrth K K q hq hz).reindex (Equiv.equivOfIsEmpty Empty (Fin 0))
  | 1 => (Datum.unit K K q hq hz).reindex (Equiv.ofUnique Unit (Fin 1))
  | N + 2 => ((orthDatum N).extend).reindex (Ext3.equivFin N)

/-- The braiding datum of the vector representation of the quantum group of `sp_{2n}`, built
from the datum on `Fin 0` by one-step extensions. -/
def sympDatum : ∀ n : ℕ, Datum K K (Fin (2 * n))
  | 0 => (Datum.emptySymp K K q hq hz).reindex (Equiv.equivOfIsEmpty Empty (Fin 0))
  | n + 1 => ((sympDatum n).extend).reindex (Ext3.equivFin (2 * n))

/-- The braiding, cup, cap and charge of `orthDatum` are given by the closed formulas of the
vector representation of the orthogonal quantum group. -/
theorem orthDatum_isVector : ∀ N : ℕ, IsVector 1 N q (orthDatum K q hq hz N)
  | 0 => by
    refine ⟨rfl, ?_, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩
    change q⁻¹ = _
    simp [zpow_neg]
  | 1 => by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 : K) = _
      simp
    · intro c e a b
      change (1 : K) = _
      have hc : c = 0 := Subsingleton.elim _ _
      have he : e = 0 := Subsingleton.elim _ _
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst hc he ha hb
      simp [vectorBraiding, Fin.rev]
    · intro i j
      change (1 : K) = _
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp [vectorWeight, Fin.rev]
    · intro i j
      change (1 : K) = _
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simp [vectorWeight, Fin.rev]
    · intro i
      change (1 : K) = _
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp [vectorRho]
  | N + 2 => (orthDatum_isVector N).extend

/-- The braiding, cup, cap and charge of `sympDatum` are given by the closed formulas of the
vector representation of the symplectic quantum group. -/
theorem sympDatum_isVector : ∀ n : ℕ, IsVector (-1) (2 * n) q (sympDatum K q hq hz n)
  | 0 => by
    refine ⟨rfl, ?_, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩
    change -q = _
    simp
  | n + 1 => (sympDatum_isVector n).extend

end BMW
