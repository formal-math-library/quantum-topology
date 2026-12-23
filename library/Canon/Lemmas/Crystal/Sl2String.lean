/-
The decomposition of an integrable module of quantum `sl₂` into strings.
-/
import Canon.Crystal.StringShift
import Canon.Lemmas.Crystal.StringShift
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic.Abel

/-!
# Strings in integrable modules of quantum `sl₂`

Let `E`, `F`, `T` be linear operators on a vector space `V` over a field `K`, and let `v` be a
unit of `K` that is not a root of unity.  Call `x` a vector of weight `m` (an integer) when
`T x = v ^ m • x`.  Suppose that

* `E` raises weights by `2` and `F` lowers them by `2`;
* `E (F x) - F (E x) = [m]_v • x` for `x` of weight `m`;
* `E` and `F` are locally nilpotent and `V` is spanned by its weight vectors.

Then every vector of `V` is in exactly one way a finite sum `∑ j, F^(j) u_j` of divided powers
applied to vectors `u_j` in the span of the vectors killed by `E` of weight `m ≥ j`
(`Crystal.stringSum_bijective`).  This is the decomposition into strings from which the
operators `ẽ`, `f̃` of Kashiwara are defined on an integrable module.
-/

namespace Crystal

open QuantumGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- If `v` is not a root of unity, then `v - v⁻¹` does not vanish. -/
theorem sub_inv_ne_zero_of_not_root (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) :
    (v : K) - (v : K)⁻¹ ≠ 0 := by
  intro h
  apply hv 2 (by norm_num)
  have h1 : (v : K) = (v : K)⁻¹ := sub_eq_zero.mp h
  have h2 : (v : K) * (v : K) = 1 := by
    nth_rewrite 2 [h1]
    exact mul_inv_cancel₀ v.ne_zero
  ext
  rw [zpow_ofNat, pow_two]
  simpa using h2

/-- If `v` is not a root of unity, the quantum integers `[m]_v`, `m ≠ 0`, do not vanish. -/
theorem qInt_ne_zero_of_not_root (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) {m : ℤ} (hm : m ≠ 0) :
    qInt v m ≠ 0 := by
  intro h
  rw [qInt_eq_zero_iff v (sub_inv_ne_zero_of_not_root hv)] at h
  exact hv (2 * m) (by omega) h

/-- If `v` is not a root of unity, the quantum factorials `[n]_v!` do not vanish. -/
theorem qFactorial_ne_zero_of_not_root (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (n : ℕ) :
    qFactorial v n ≠ 0 := by
  unfold qFactorial
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact qInt_ne_zero_of_not_root hv (by omega)

/-- Applying `F` `j` times to a vector of weight `m` gives a vector of weight `m - 2 j`. -/
theorem weight_pow_lower
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    {m : ℤ} {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (j : ℕ) :
    T ((F ^ j) x) = ((v ^ (m - 2 * j) : Kˣ) : K) • (F ^ j) x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h := hTF _ _ ih
    rw [pow_succ', Module.End.mul_apply]
    rw [show m - 2 * ((j + 1 : ℕ) : ℤ) = m - 2 * j - 2 by push_cast; ring]
    exact h

/-- The commutation rule of `E` with a power of `F` on a vector `x` of weight `m`:
`E F^(j+1) x = F^(j+1) E x + [j+1] [m-j] F^j x`. -/
theorem raise_pow_lower_succ
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {m : ℤ} {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (j : ℕ) :
    E ((F ^ (j + 1)) x) =
      (F ^ (j + 1)) (E x) + (qInt v ((j : ℤ) + 1) * qInt v (m - j)) • (F ^ j) x := by
  induction j with
  | zero =>
    have h := hEF m x hx
    simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add, sub_zero,
      qInt_one, one_mul]
    rw [← h]; abel
  | succ j ih =>
    have h := hEF _ _ (weight_pow_lower hTF hx (j + 1))
    have e1 : (F ^ (j + 1 + 1)) x = F ((F ^ (j + 1)) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have e2 : (F ^ (j + 1 + 1)) (E x) = F ((F ^ (j + 1)) (E x)) := by
      rw [pow_succ', Module.End.mul_apply]
    have e3 : (F ^ (j + 1)) x = F ((F ^ j) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have hc := qInt_mul_qInt_sub_cyclic v ((j : ℤ) + 2) (m - j) 1
    rw [show m - (j : ℤ) - 1 = m - ((j : ℤ) + 1) by ring,
      show (1 : ℤ) - ((j : ℤ) + 2) = -((j : ℤ) + 1) by ring,
      show (j : ℤ) + 2 - (m - j) = -(m - 2 * ((j : ℤ) + 1)) by ring, qInt_neg, qInt_neg,
      qInt_one] at hc
    have h' : E (F ((F ^ (j + 1)) x)) = F (E ((F ^ (j + 1)) x)) +
        qInt v (m - 2 * ((j + 1 : ℕ) : ℤ)) • (F ^ (j + 1)) x := by
      rw [← h]; abel
    rw [e1, e2, h', ih, map_add, map_smul, ← e3, add_assoc, ← add_smul]
    congr 2
    push_cast at hc ⊢
    rw [show (j : ℤ) + 1 + 1 = (j : ℤ) + 2 by ring]
    linear_combination (-1 : K) * hc

/-- A vector of negative weight that is killed by `E` vanishes, when `F` is locally nilpotent. -/
theorem eq_zero_of_raise_eq_zero_of_neg (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {m : ℤ} (hm : m < 0) {u : V} (hu : T u = ((v ^ m : Kˣ) : K) • u) (hEu : E u = 0) : u = 0 := by
  obtain ⟨N, hN⟩ := hF u
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    apply ih
    have h := raise_pow_lower_succ hTF hEF hu N
    rw [hN, map_zero, hEu, map_zero, zero_add] at h
    have hc : qInt v ((N : ℤ) + 1) * qInt v (m - N) ≠ 0 :=
      mul_ne_zero (qInt_ne_zero_of_not_root hv (by omega)) (qInt_ne_zero_of_not_root hv (by omega))
    exact (smul_eq_zero.mp h.symm).resolve_left hc

/-- A vector of weight `m ≥ 0` killed by `E` is killed by `F ^ (m + 1)`. -/
theorem lower_pow_succ_eq_zero (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {m : ℕ} {u : V} (hu : T u = ((v ^ (m : ℤ) : Kˣ) : K) • u) (hEu : E u = 0) :
    (F ^ (m + 1)) u = 0 := by
  refine eq_zero_of_raise_eq_zero_of_neg hv hTF hEF hF (m := (m : ℤ) - 2 * ((m + 1 : ℕ) : ℤ))
    (by push_cast; omega) (weight_pow_lower hTF hu (m + 1)) ?_
  rw [raise_pow_lower_succ hTF hEF hu m, hEu, map_zero, sub_self, qInt_zero, mul_zero, zero_smul,
    add_zero]

/-- On a vector `u` of weight `m` killed by `E`, the operator `E ^ j F ^ j` acts as the scalar
`∏_{s < j} [s+1] [m-s]`. -/
theorem raise_pow_lower_pow
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {m : ℤ} {u : V} (hu : T u = ((v ^ m : Kˣ) : K) • u) (hEu : E u = 0) (j : ℕ) :
    (E ^ j) ((F ^ j) u) =
      (∏ s ∈ Finset.range j, qInt v ((s : ℤ) + 1) * qInt v (m - s)) • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ E, Module.End.mul_apply, raise_pow_lower_succ hTF hEF hu j, hEu, map_zero,
      zero_add, map_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm]

/-- On a vector `u` killed by `E`, the operator `E ^ J F ^ j` vanishes for `j < J`. -/
theorem raise_pow_lower_pow_of_lt
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {m : ℤ} {u : V} (hu : T u = ((v ^ m : Kˣ) : K) • u) (hEu : E u = 0) {j J : ℕ} (hj : j < J) :
    (E ^ J) ((F ^ j) u) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 + j := ⟨J - j - 1, by omega⟩
  rw [pow_add, Module.End.mul_apply, raise_pow_lower_pow hTF hEF hu hEu j, map_smul, pow_succ,
    Module.End.mul_apply, hEu, map_zero, smul_zero]

/-- The span of the vectors `F ^ j u` of weight `w`, where `u` is killed by `E` and has weight
`m ≥ j` (so that `w = m - 2 j`).  An auxiliary subspace for the proof that the strings span. -/
def stringSpan (v : Kˣ) (E F T : Module.End K V) (w : ℤ) : Submodule K V :=
  Submodule.span K {y | ∃ (j m : ℕ) (u : V), j ≤ m ∧ (m : ℤ) - 2 * j = w ∧ E u = 0 ∧
    T u = ((v ^ (m : ℤ) : Kˣ) : K) • u ∧ y = (F ^ j) u}

/-- The vectors of `Crystal.stringSpan v E F T w` have weight `w`. -/
theorem weight_of_mem_stringSpan
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    {w : ℤ} {x : V} (hx : x ∈ stringSpan v E F T w) : T x = ((v ^ w : Kˣ) : K) • x := by
  refine Submodule.span_induction (p := fun x _ => T x = ((v ^ w : Kˣ) : K) • x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, m, u, -, hw, -, hu, rfl⟩
    rw [← hw]
    exact weight_pow_lower hTF hu j
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, smul_add]
  · intro a x _ hx
    rw [map_smul, hx, smul_comm]

/-- `F` maps `Crystal.stringSpan v E F T w` into `Crystal.stringSpan v E F T (w - 2)`. -/
theorem lower_mem_stringSpan (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {w : ℤ} {x : V} (hx : x ∈ stringSpan v E F T w) : F x ∈ stringSpan v E F T (w - 2) := by
  refine Submodule.span_induction (p := fun x _ => F x ∈ stringSpan v E F T (w - 2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, m, u, hjm, hw, hEu, hu, rfl⟩
    have e : F ((F ^ j) u) = (F ^ (j + 1)) u := by rw [pow_succ', Module.End.mul_apply]
    rw [e]
    rcases Nat.lt_or_ge j m with h | h
    · exact Submodule.subset_span ⟨j + 1, m, u, h, by push_cast; omega, hEu, hu, rfl⟩
    · obtain rfl : j = m := le_antisymm hjm h
      rw [lower_pow_succ_eq_zero hv hTF hEF hF hu hEu]
      exact Submodule.zero_mem _
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- `F ^ j` maps `Crystal.stringSpan v E F T w` into `Crystal.stringSpan v E F T (w - 2 j)`. -/
theorem lower_pow_mem_stringSpan (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {w : ℤ} {x : V} (hx : x ∈ stringSpan v E F T w) (j : ℕ) :
    (F ^ j) x ∈ stringSpan v E F T (w - 2 * j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h := lower_mem_stringSpan hv hTF hEF hF ih
    rw [pow_succ', Module.End.mul_apply]
    rw [show w - 2 * ((j + 1 : ℕ) : ℤ) = w - 2 * j - 2 by push_cast; ring]
    exact h

/-- `E` maps `Crystal.stringSpan v E F T w` into `Crystal.stringSpan v E F T (w + 2)`. -/
theorem raise_mem_stringSpan
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {w : ℤ} {x : V} (hx : x ∈ stringSpan v E F T w) : E x ∈ stringSpan v E F T (w + 2) := by
  refine Submodule.span_induction (p := fun x _ => E x ∈ stringSpan v E F T (w + 2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, m, u, hjm, hw, hEu, hu, rfl⟩
    cases j with
    | zero =>
      rw [pow_zero, Module.End.one_apply, hEu]
      exact Submodule.zero_mem _
    | succ j =>
      rw [raise_pow_lower_succ hTF hEF hu j, hEu, map_zero, zero_add]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, m, u, by omega, by push_cast at hw; omega, hEu, hu, rfl⟩)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- For `w ≥ 0`, every vector of `Crystal.stringSpan v E F T (w + 2)` is `E s` for some `s` in
`Crystal.stringSpan v E F T w`. -/
theorem exists_raise_eq_of_mem_stringSpan (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {w : ℤ} (hw : 0 ≤ w) {z : V} (hz : z ∈ stringSpan v E F T (w + 2)) :
    ∃ s ∈ stringSpan v E F T w, E s = z := by
  refine Submodule.span_induction (p := fun z _ => ∃ s ∈ stringSpan v E F T w, E s = z)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨j, m, u, hjm, hm, hEu, hu, rfl⟩
    have hc : qInt v ((j : ℤ) + 1) * qInt v (m - j) ≠ 0 :=
      mul_ne_zero (qInt_ne_zero_of_not_root hv (by omega)) (qInt_ne_zero_of_not_root hv (by omega))
    refine ⟨(qInt v ((j : ℤ) + 1) * qInt v (m - j))⁻¹ • (F ^ (j + 1)) u,
      Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j + 1, m, u, by omega, by push_cast; omega, hEu, hu, rfl⟩), ?_⟩
    rw [map_smul, raise_pow_lower_succ hTF hEF hu j, hEu, map_zero, zero_add, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · rintro x y _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, Submodule.add_mem _ hs ht, map_add _ _ _⟩
  · rintro a x _ ⟨s, hs, rfl⟩
    exact ⟨a • s, Submodule.smul_mem _ a hs, map_smul _ _ _⟩

/-- A vector of weight `m` killed by `E` lies in `Crystal.stringSpan v E F T m`. -/
theorem mem_stringSpan_of_raise_eq_zero (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {m : ℤ} {u : V} (hu : T u = ((v ^ m : Kˣ) : K) • u) (hEu : E u = 0) :
    u ∈ stringSpan v E F T m := by
  rcases lt_or_ge m 0 with h | h
  · rw [eq_zero_of_raise_eq_zero_of_neg hv hTF hEF hF h hu hEu]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact Submodule.subset_span ⟨0, k, u, Nat.zero_le _, by simp, hEu, hu, by simp⟩

/-- Every vector of weight `w` lies in `Crystal.stringSpan v E F T w`, when `E` and `F` are
locally nilpotent. -/
theorem mem_stringSpan_of_weight (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTE : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (E x) = ((v ^ (m + 2) : Kˣ) : K) • E x)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {w : ℤ} {x : V} (hx : T x = ((v ^ w : Kˣ) : K) • x) : x ∈ stringSpan v E F T w := by
  obtain ⟨N, hN⟩ := hE x
  induction N generalizing w x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hN
    rw [hN]
    exact Submodule.zero_mem _
  | succ N ih =>
    rw [pow_succ, Module.End.mul_apply] at hN
    have hEx : E x ∈ stringSpan v E F T (w + 2) := ih (hTE w x hx) hN
    rcases lt_or_ge w 0 with hw | hw
    · obtain ⟨M, hM⟩ := hF x
      have key : ∀ d j : ℕ, j + d = M → (F ^ j) x ∈ stringSpan v E F T (w - 2 * j) := by
        intro d
        induction d with
        | zero =>
          intro j hj
          obtain rfl : j = M := by omega
          rw [hM]
          exact Submodule.zero_mem _
        | succ d ihd =>
          intro j hj
          have h1 := ihd (j + 1) (by omega)
          have h2 := raise_mem_stringSpan hTF hEF h1
          have h3 := lower_pow_mem_stringSpan hv hTF hEF hF hEx (j + 1)
          rw [raise_pow_lower_succ hTF hEF hx j] at h2
          rw [show w - 2 * ((j + 1 : ℕ) : ℤ) + 2 = w - 2 * j by push_cast; ring] at h2
          rw [show w + 2 - 2 * ((j + 1 : ℕ) : ℤ) = w - 2 * j by push_cast; ring] at h3
          have h4 := (Submodule.add_mem_iff_right _ h3).mp h2
          have hc : qInt v ((j : ℤ) + 1) * qInt v (w - j) ≠ 0 :=
            mul_ne_zero (qInt_ne_zero_of_not_root hv (by omega))
              (qInt_ne_zero_of_not_root hv (by omega))
          exact (Submodule.smul_mem_iff _ hc).mp h4
      simpa using key M 0 (by omega)
    · obtain ⟨s, hs, hsE⟩ := exists_raise_eq_of_mem_stringSpan hv hTF hEF hw hEx
      have h1 : x - s ∈ stringSpan v E F T w := by
        apply mem_stringSpan_of_raise_eq_zero hv hTF hEF hF
        · rw [map_sub, hx, weight_of_mem_stringSpan hTF hs, smul_sub]
        · rw [map_sub, hsE, sub_self]
      have h2 := Submodule.add_mem _ h1 hs
      rwa [sub_add_cancel] at h2

/-- The vectors `F ^ j u` with `u` a head of a string of length at least `j` lie in the range of
the string sum. -/
theorem stringSpan_le_range (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (w : ℤ) :
    stringSpan v E F T w ≤ LinearMap.range (stringSum v (stringHead v E T) F 0) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, m, u, hjm, -, hEu, hu, rfl⟩
  have hmem : u ∈ stringHead v E T j := by
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hjm ⟨hEu, ?_⟩)
    change u ∈ Module.End.eigenspace T ((v : K) ^ m)
    rw [Module.End.mem_eigenspace_iff, hu]
    simp
  have h : stringSum v (stringHead v E T) F 0
      (DirectSum.lof K ℕ (fun n => stringHead v E T n) j ⟨u, hmem⟩) =
      (qFactorial v j)⁻¹ • (F ^ j) u := by
    unfold stringSum
    rw [DirectSum.toModule_lof]
    simp [dividedPowerInt]
  have h2 : (F ^ j) u = qFactorial v j • stringSum v (stringHead v E T) F 0
      (DirectSum.lof K ℕ (fun n => stringHead v E T n) j ⟨u, hmem⟩) := by
    rw [h, smul_smul, mul_inv_cancel₀ (qFactorial_ne_zero_of_not_root hv j), one_smul]
  change (F ^ j) u ∈ LinearMap.range (stringSum v (stringHead v E T) F 0)
  rw [h2]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

/-- Existence of the decomposition into strings: every vector is a finite sum `∑ j, F^(j) u_j`
with `u_j` a head of a string of length at least `j`. -/
theorem stringSum_surjective (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTE : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (E x) = ((v ^ (m + 2) : Kˣ) : K) • E x)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    (hT : ⨆ m : ℤ, Module.End.eigenspace T ((v ^ m : Kˣ) : K) = ⊤) :
    Function.Surjective (stringSum v (stringHead v E T) F 0) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hT]
  refine iSup_le fun m x hx => ?_
  rw [Module.End.mem_eigenspace_iff] at hx
  exact stringSpan_le_range hv m (mem_stringSpan_of_weight hv hTE hTF hEF hE hF hx)

/-- Eigenvectors of a linear operator for distinct eigenvalues that sum to zero all vanish. -/
theorem eq_zero_of_sum_eigenvectors_eq_zero {ι : Type*} (T : Module.End K V) (μ : ι → K)
    (s : Finset ι) (hμ : Set.InjOn μ s) (y : ι → V) (hy : ∀ i ∈ s, T (y i) = μ i • y i)
    (hsum : ∑ i ∈ s, y i = 0) : ∀ i ∈ s, y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∑ i ∈ s, (μ i - μ a) • y i = 0 := by
      have h2 : ∑ i ∈ insert a s, (μ i - μ a) • y i = 0 := by
        have h3 : ∑ i ∈ insert a s, μ i • y i = 0 := by
          rw [← Finset.sum_congr rfl hy, ← map_sum, hsum, map_zero]
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [h3, ← Finset.smul_sum, hsum, smul_zero, sub_zero]
      rwa [Finset.sum_insert ha, sub_self, zero_smul, zero_add] at h2
    have h4 : ∀ i ∈ s, (μ i - μ a) • y i = 0 := by
      refine ih
        (fun i hi j hj h => hμ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) h)
        (fun i => (μ i - μ a) • y i) (fun i hi => ?_) h1
      rw [map_smul, hy i (Finset.mem_insert_of_mem hi), smul_comm]
    have h5 : ∀ i ∈ s, y i = 0 := by
      intro i hi
      refine (smul_eq_zero.mp (h4 i hi)).resolve_left (sub_ne_zero.mpr fun h => ?_)
      have := hμ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) h
      exact ha (this ▸ hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert ha, Finset.sum_eq_zero h5, add_zero] at hsum
      exact hsum
    · exact h5 i hi

/-- If `v` is not a root of unity, its natural powers are pairwise distinct. -/
theorem pow_injective_of_not_root (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) :
    Function.Injective fun m : ℕ => (v : K) ^ m := by
  intro a b hab
  by_contra hne
  apply hv ((a : ℤ) - b) (by omega)
  ext
  have h : (v : K) ^ a = (v : K) ^ b := hab
  rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]
  rw [h]
  exact mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero)

/-- On a head of a string of length at least `j`, the operator `E ^ J F ^ j` vanishes for
`j < J`. -/
theorem raise_pow_lower_pow_stringHead_of_lt
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {j J : ℕ} (hj : j < J) {u : V} (hu : u ∈ stringHead v E T j) : (E ^ J) ((F ^ j) u) = 0 := by
  have h : stringHead v E T j ≤ LinearMap.ker (E ^ J * F ^ j) := by
    refine iSup_le fun m => iSup_le fun _ => ?_
    rintro x ⟨hEx, hTx⟩
    rw [LinearMap.mem_ker, Module.End.mul_apply]
    refine raise_pow_lower_pow_of_lt hTF hEF (m := m) ?_ hEx hj
    have h2 := Module.End.mem_eigenspace_iff.mp hTx
    rw [h2]
    simp
  have h2 := h hu
  rwa [LinearMap.mem_ker, Module.End.mul_apply] at h2

/-- On the heads of the strings of length at least `J`, the operator `E ^ J F ^ J` is
injective. -/
theorem eq_zero_of_raise_pow_lower_pow_eq_zero (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    {J : ℕ} {u : V} (hu : u ∈ stringHead v E T J) (h0 : (E ^ J) ((F ^ J) u) = 0) : u = 0 := by
  unfold stringHead at hu
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hu
  obtain ⟨g, hg, rfl⟩ := hu
  have hg1 : ∀ m, J ≤ m → E (g m) = 0 ∧ T (g m) = ((v ^ (m : ℤ) : Kˣ) : K) • g m := by
    intro m hm
    have h := hg m
    rw [iSup_pos hm] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rw [Module.End.mem_eigenspace_iff.mp h2]
    simp
  have hg2 : ∀ m, ¬ J ≤ m → g m = 0 := by
    intro m hm
    have h := hg m
    rw [iSup_neg hm] at h
    exact (Submodule.mem_bot K).mp h
  have key : ∀ m ∈ g.support,
      (∏ s ∈ Finset.range J, qInt v ((s : ℤ) + 1) * qInt v ((m : ℤ) - s)) • g m = 0 := by
    refine eq_zero_of_sum_eigenvectors_eq_zero T (fun m : ℕ => (v : K) ^ m) g.support
      (fun a _ b _ h => pow_injective_of_not_root hv h) _ (fun m _ => ?_) ?_
    · by_cases hm : J ≤ m
      · rw [map_smul, (hg1 m hm).2, smul_comm]
        simp
      · rw [hg2 m hm]
        simp
    · rw [Finsupp.sum, map_sum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : J ≤ m
      · rw [raise_pow_lower_pow hTF hEF (hg1 m hm).2 (hg1 m hm).1]
      · rw [hg2 m hm]
        simp
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  by_cases hJ : J ≤ m
  · refine (smul_eq_zero.mp (key m hm)).resolve_left ?_
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have := Finset.mem_range.mp hs
    exact mul_ne_zero (qInt_ne_zero_of_not_root hv (by omega))
      (qInt_ne_zero_of_not_root hv (by omega))
  · exact hg2 m hJ

/-- The string sum of a family whose members of index at least `N` vanish, as a finite sum. -/
theorem stringSum_eq_sum_range (v : Kˣ) (H : ℕ → Submodule K V) (f : Module.End K V) (d : ℤ)
    (x : DirectSum ℕ fun n => H n) (N : ℕ) (hx : ∀ j, N ≤ j → x j = 0) :
    stringSum v H f d x = ∑ j ∈ Finset.range N, dividedPowerInt v f (j + d) (x j : V) := by
  classical
  have h : x = ∑ j ∈ Finset.range N, DirectSum.of (fun n => H n) j (x j) := by
    have h1 := DirectSum.sum_support_of x
    have h2 : DFinsupp.support x ⊆ Finset.range N := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hcon
      exact (DFinsupp.mem_support_iff.mp hj) (hx j (not_lt.mp hcon))
    have h3 : ∑ i ∈ DFinsupp.support x, DirectSum.of (fun i => H i) i (x i) =
        ∑ i ∈ Finset.range N, DirectSum.of (fun i => H i) i (x i) :=
      Finset.sum_subset h2 fun j _ hj => by rw [DFinsupp.notMem_support_iff.mp hj, map_zero]
    rw [h3] at h1
    exact h1.symm
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => stringSum_of v H f d j (x j)

/-- Uniqueness of the decomposition into strings. -/
theorem stringSum_injective (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x) :
    Function.Injective (stringSum v (stringHead v E T) F 0) := by
  classical
  rw [injective_iff_map_eq_zero]
  have key : ∀ (N : ℕ) (x : DirectSum ℕ fun n => stringHead v E T n),
      (∀ j, N ≤ j → x j = 0) → stringSum v (stringHead v E T) F 0 x = 0 → x = 0 := by
    intro N
    induction N with
    | zero =>
      intro x hx _
      exact DFinsupp.ext fun j => hx j (Nat.zero_le j)
    | succ N ih =>
      intro x hx hsum
      have hN : ((x N : stringHead v E T N) : V) = 0 := by
        have e := stringSum_eq_sum_range v (stringHead v E T) F 0 x (N + 1) hx
        rw [hsum] at e
        have e2 := congrArg (E ^ N) e.symm
        rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, map_zero, add_zero,
          dividedPowerInt_natCast, LinearMap.smul_apply, map_smul] at e2
        · refine eq_zero_of_raise_pow_lower_pow_eq_zero hv hTF hEF (x N).2
            ((smul_eq_zero.mp e2).resolve_left ?_)
          exact inv_ne_zero (qFactorial_ne_zero_of_not_root hv N)
        · intro j hj
          rw [add_zero, dividedPowerInt_natCast, LinearMap.smul_apply, map_smul,
            raise_pow_lower_pow_stringHead_of_lt hTF hEF (Finset.mem_range.mp hj) (x j).2,
            smul_zero]
      refine ih x (fun j hj => ?_) hsum
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Subtype.ext hN
      · exact hx j h
  intro x hx
  refine key (x.support.sup id + 1) x (fun j hj => ?_) hx
  by_contra hcon
  have h1 : j ∈ x.support := DFinsupp.mem_support_iff.mpr hcon
  have h2 : id j ≤ x.support.sup id := Finset.le_sup h1
  simp only [id] at h2
  omega

/-- The decomposition into strings of an integrable module of quantum `sl₂`: every vector is in
exactly one way a finite sum `∑ j, F^(j) u_j` with `u_j` a head of a string of length at least
`j`. -/
theorem stringSum_bijective (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTE : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (E x) = ((v ^ (m + 2) : Kˣ) : K) • E x)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    (hT : ⨆ m : ℤ, Module.End.eigenspace T ((v ^ m : Kˣ) : K) = ⊤) :
    Function.Bijective (stringSum v (stringHead v E T) F 0) :=
  ⟨stringSum_injective hv hTF hEF, stringSum_surjective hv hTE hTF hEF hE hF hT⟩

end Crystal
