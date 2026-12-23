/-
Helling's theorem: a function on a group satisfying the `SL₂` trace identity is the character
of a representation in `SL(2, ℂ)`.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree

/-!
# Helling's theorem

Let `G` be a group and `f : G → ℂ` a function with `f 1 = 2` and
`f (g * h) + f (g * h⁻¹) = f g * f h` for all `g h`.  Then `f` is the character of a
representation `ρ : G →* SL(2, ℂ)`: `f g = tr (ρ g)`
(`CharacterVariety.exists_rep_of_traceIdentity`).  No finiteness assumption is made on `G`.

## Outline of the proof

Extend `f` linearly to a linear form `T` on the group algebra `ℂ[G]` and let `H` be the quotient
of `ℂ[G]` by the radical of the symmetric pairing `(x, y) ↦ T (x * y)`.  In `H` every group
element satisfies `g + g⁻¹ = f g`, which gives the polarised Cayley–Hamilton identity
`x * y + y * x = T x • y + T y • x + (T (x * y) - T x * T y) • 1` for all `x y : H`
(`CharacterVariety.Helling.QC`).

The second half is about any `ℂ`-algebra `H` with a linear form `T` such that `T 1 = 2`, the
identity above holds and the pairing is non-degenerate.
* If `H` is commutative, a maximal ideal gives a character `χ : H →ₐ[ℂ] ℂ`, and
  `x ↦ diag (χ x, χ (T x - x))` is a representation with trace `T`.
* Otherwise some commutator `k` is invertible with `k * k` a non-zero scalar; its eigenprojections
  `e`, `e'` are complementary idempotents with `e * H * e = ℂ e`, and non-degeneracy produces
  `x ∈ e * H * e'`, `y ∈ e' * H * e` with `x * y = e`, `y * x = e'`.  The matrix units
  `e, x, y, e'` give the representation `u ↦ !![T (e u), T (y u); T (x u), T (e' u)]`.
-/

namespace CharacterVariety

namespace Helling

section Abstract

variable {H : Type*} [Ring H] [Algebra ℂ H]

/-- The polarised Cayley–Hamilton identity of `2 × 2` matrices, as a property of a linear form
`T` on a `ℂ`-algebra: `x * y + y * x = T x • y + T y • x + (T (x * y) - T x * T y) • 1`. -/
def QC (T : H →ₗ[ℂ] ℂ) : Prop :=
  ∀ x y : H, x * y + y * x = T x • y + T y • x + (T (x * y) - T x * T y) • (1 : H)

variable {T : H →ₗ[ℂ] ℂ}

/-- Under the polarised Cayley–Hamilton identity the form `T` is a trace:
`T (x * y) = T (y * x)`. -/
theorem T_mul_comm (h1 : T 1 = 2) (hqc : QC T) (x y : H) : T (x * y) = T (y * x) := by
  have h := hqc x y
  have h' := hqc y x
  have e : (T (x * y) - T (y * x)) • (1 : H) = 0 := by
    linear_combination (norm := module) h' - h
  have := congrArg T e
  simp only [map_smul, h1, smul_eq_mul, map_zero] at this
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2)

/-- The norm attached to the form `T`: `(T x ^ 2 - T (x * x)) / 2`, the determinant in the case
of `2 × 2` matrices with their trace. -/
noncomputable def nrm (T : H →ₗ[ℂ] ℂ) (x : H) : ℂ := (T x ^ 2 - T (x * x)) / 2

/-- The Cayley–Hamilton identity `x * x = T x • x - nrm T x • 1`. -/
theorem mul_self_eq (hqc : QC T) (x : H) : x * x = T x • x - nrm T x • (1 : H) := by
  have h := hqc x x
  unfold nrm
  have h2 : (2 : ℂ) • (x * x) = (2 : ℂ) • (T x • x - ((T x ^ 2 - T (x * x)) / 2) • (1 : H)) := by
    linear_combination (norm := module) h
  exact smul_right_injective H (two_ne_zero (α := ℂ)) h2

/-- The standard involution `x ↦ T x • 1 - x` attached to the form `T` (the adjugate, in the case
of `2 × 2` matrices). -/
noncomputable def sig (T : H →ₗ[ℂ] ℂ) (x : H) : H := T x • (1 : H) - x

/-- The standard involution reverses products. -/
theorem sig_mul (hqc : QC T) (x y : H) : sig T (x * y) = sig T y * sig T x := by
  have h := hqc x y
  unfold sig
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) -h

/-- `x * sig T x` is the scalar `nrm T x`. -/
theorem mul_sig (hqc : QC T) (x : H) : x * sig T x = nrm T x • (1 : H) := by
  have h := mul_self_eq hqc x
  unfold sig
  simp only [mul_sub, mul_smul_comm, mul_one]
  linear_combination (norm := module) -h

/-- The norm is multiplicative. -/
theorem nrm_mul (h1 : T 1 = 2) (hqc : QC T) (x y : H) : nrm T (x * y) = nrm T x * nrm T y := by
  have e : nrm T (x * y) • (1 : H) = (nrm T x * nrm T y) • (1 : H) := by
    rw [← mul_sig hqc (x * y), sig_mul hqc, ← mul_assoc, mul_assoc x y, mul_sig hqc y,
      mul_smul_comm, mul_one, smul_mul_assoc, mul_sig hqc x, smul_smul, mul_comm]
  have := congrArg T e
  simp only [map_smul, h1, smul_eq_mul] at this
  exact mul_right_cancel₀ (two_ne_zero (α := ℂ)) this

/-- For complementary idempotents `e`, `e'` with `T e = 1`, the corner `e * H * e` is the line
spanned by `e`: `e * z * e = T (e * z) • e`. -/
theorem peirce_diag (h1 : T 1 = 2) (hqc : QC T) {e e' : H} (h0 : e * e' = 0) (hsum : e + e' = 1)
    (hTe : T e = 1) (he : e * e = e) (z : H) : e * z * e = T (e * z) • e := by
  have hs : sig T e = e' := by
    unfold sig
    rw [hTe, one_smul, ← hsum]
    abel
  have hx : sig T (e * z * e) = e' * (sig T z * e') := by
    rw [sig_mul hqc, sig_mul hqc, hs]
  have hT : T (e * z * e) = T (e * z) := by
    rw [T_mul_comm h1 hqc, ← mul_assoc, he]
  have key : e * (e * z * e) + e * sig T (e * z * e) = T (e * z * e) • e := by
    unfold sig
    rw [mul_sub, mul_smul_comm, mul_one]
    abel
  rw [hx, ← mul_assoc e e', h0, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, he, hT] at key
  exact key

/-- Given complementary idempotents `e`, `e'` with `T e = 1` and a non-zero element of the corner
`e * H * e'`, non-degeneracy of the trace pairing yields matrix units and hence a representation
of `H` by `2 × 2` matrices with trace `T`. -/
theorem exists_algHom_of_offdiag (h1 : T 1 = 2) (hqc : QC T)
    (hnd : ∀ x : H, (∀ y, T (x * y) = 0) → x = 0)
    {e e' : H} (he : e * e = e) (he' : e' * e' = e') (h0 : e * e' = 0) (h0' : e' * e = 0)
    (hsum : e + e' = 1) (hTe : T e = 1) (z : H) (hz : e * z * e' ≠ 0) :
    ∃ φ : H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, ∀ u, (φ u).trace = T u := by
  have hsum' : e' + e = 1 := by rw [add_comm]; exact hsum
  have hTe' : T e' = 1 := by
    have := congrArg T hsum
    rw [map_add, hTe, h1] at this
    linear_combination this
  have comm := T_mul_comm h1 hqc
  have pd := fun u => peirce_diag h1 hqc h0 hsum hTe he u
  have pd' := fun u => peirce_diag h1 hqc h0' hsum' hTe' he' u
  obtain ⟨w, hw⟩ : ∃ w, T (e * z * e' * w) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (hnd _ hcon)
  obtain ⟨x, hx⟩ : ∃ x, x = e * z * e' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = T (x * w) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc, hx]; exact hw
  obtain ⟨y, hy⟩ : ∃ y, y = c⁻¹ • (e' * w * e) := ⟨_, rfl⟩
  have ex : e * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, he]
  have xe' : x * e' = x := by rw [hx, mul_assoc, he']
  have e'y : e' * y = y := by rw [hy, mul_smul_comm, ← mul_assoc, ← mul_assoc, he']
  have ye : y * e = y := by rw [hy, smul_mul_assoc, mul_assoc, he]
  have xe : x * e = 0 := by rw [hx, mul_assoc, h0', mul_zero]
  have ey : e * y = 0 := by
    rw [hy, mul_smul_comm, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul, smul_zero]
  have xy : x * y = e := by
    have h3 : x * (e' * w * e) = e * (x * w) * e := by
      rw [← mul_assoc, ← mul_assoc, xe', ← mul_assoc, ex]
    rw [hy, mul_smul_comm, h3, pd, ← mul_assoc, ex, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have yx : y * x = e' := by
    have h3 : e' * w * e * x = e' * (w * x) * e' := by
      rw [mul_assoc, mul_assoc, ex, mul_assoc, mul_assoc, xe']
    have h4 : T (e' * (w * x)) = c := by
      rw [comm, mul_assoc, xe', comm, hc]
    rw [hy, smul_mul_assoc, h3, pd', h4, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have p4 : ∀ u, e * u * e' = T (y * u) • x := by
    intro u
    have h3 : e * u * e' = e * (u * y) * e * x := by
      rw [mul_assoc e (u * y) e, mul_assoc u y e, ye, mul_assoc, mul_assoc, mul_assoc, yx]
    have h4 : T (e * (u * y)) = T (y * u) := by
      rw [comm, mul_assoc, ye, comm]
    rw [h3, pd, h4, smul_mul_assoc, ex]
  have p5 : ∀ u, e' * u * e = T (x * u) • y := by
    intro u
    have h3 : e' * u * e = e' * (u * x) * e' * y := by
      rw [mul_assoc e' (u * x) e', mul_assoc u x e', xe', mul_assoc, mul_assoc, mul_assoc, xy]
    have h4 : T (e' * (u * x)) = T (x * u) := by
      rw [comm, mul_assoc, xe', comm]
    rw [h3, pd', h4, smul_mul_assoc, e'y]
  have split : ∀ a u v : H, a * (u * v) = a * u * e * v + a * u * e' * v := by
    intro a u v
    rw [← add_mul, ← mul_add, hsum, mul_one, mul_assoc]
  have m11 : ∀ u v, T (e * (u * v)) = T (e * u) * T (e * v) + T (y * u) * T (x * v) := by
    intro u v
    rw [split, pd, p4, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  have m12 : ∀ u v, T (y * (u * v)) = T (e * u) * T (y * v) + T (y * u) * T (e' * v) := by
    intro u v
    have h3 : y * u * e = T (e * u) • y := by
      calc y * u * e = y * (e * u * e) := by rw [← mul_assoc, ← mul_assoc, ye]
        _ = T (e * u) • y := by rw [pd, mul_smul_comm, ye]
    have h4 : y * u * e' = T (y * u) • e' := by
      calc y * u * e' = y * (e * u * e') := by rw [← mul_assoc, ← mul_assoc, ye]
        _ = T (y * u) • e' := by rw [p4, mul_smul_comm, yx]
    rw [split, h3, h4, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  have m21 : ∀ u v, T (x * (u * v)) = T (x * u) * T (e * v) + T (e' * u) * T (x * v) := by
    intro u v
    have h3 : x * u * e = T (x * u) • e := by
      calc x * u * e = x * (e' * u * e) := by rw [← mul_assoc, ← mul_assoc, xe']
        _ = T (x * u) • e := by rw [p5, mul_smul_comm, xy]
    have h4 : x * u * e' = T (e' * u) • x := by
      calc x * u * e' = x * (e' * u * e') := by rw [← mul_assoc, ← mul_assoc, xe']
        _ = T (e' * u) • x := by rw [pd', mul_smul_comm, xe']
    rw [split, h3, h4, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  have m22 : ∀ u v, T (e' * (u * v)) = T (x * u) * T (y * v) + T (e' * u) * T (e' * v) := by
    intro u v
    rw [split, pd', p5, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  have hTx : T x = 0 := by rw [← ex, comm, xe, map_zero]
  have hTy : T y = 0 := by rw [← ye, comm, ey, map_zero]
  let φl : H →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun u => !![T (e * u), T (y * u); T (x * u), T (e' * u)]
      map_add' := by
        intro u v
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_add]
      map_smul' := by
        intro a u
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
  have hφ : ∀ u, φl u = !![T (e * u), T (y * u); T (x * u), T (e' * u)] := fun u => rfl
  refine ⟨AlgHom.ofLinearMap φl ?_ ?_, ?_⟩
  · rw [hφ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hTe, hTe', hTx, hTy]
  · intro u v
    rw [hφ, hφ, hφ, Matrix.mul_fin_two, m11, m12, m21, m22]
  · intro u
    rw [AlgHom.ofLinearMap_apply, hφ, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_add, ← add_mul, hsum, one_mul]

/-- In a non-commutative algebra with the polarised Cayley–Hamilton identity and non-degenerate
trace pairing there is an element `j` of trace zero with `j * j = 1`. -/
theorem exists_mul_self_eq_one (h1 : T 1 = 2) (hqc : QC T)
    (hnd : ∀ x : H, (∀ y, T (x * y) = 0) → x = 0) (hnc : ∃ a b : H, a * b ≠ b * a) :
    ∃ j : H, j * j = 1 ∧ T j = 0 := by
  have comm := T_mul_comm h1 hqc
  -- it suffices to find `k` of trace zero whose square is a non-zero scalar
  suffices hk : ∃ k : H, T k = 0 ∧ ∃ κ : ℂ, κ ≠ 0 ∧ k * k = κ • (1 : H) by
    obtain ⟨k, hTk, κ, hκ, hkk⟩ := hk
    obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq κ (n := 2) (by norm_num)
    have hν0 : ν ≠ 0 := by
      rintro rfl
      exact hκ (by rw [← hν]; norm_num)
    refine ⟨ν⁻¹ • k, ?_, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, hkk, smul_smul, smul_smul, ← hν]
      have : ν⁻¹ * ν⁻¹ * ν ^ 2 = 1 := by field_simp
      rw [this, one_smul]
    · rw [map_smul, hTk, smul_zero]
  obtain ⟨a, b, hab⟩ := hnc
  obtain ⟨m, hm⟩ : ∃ m, m = a * b - b * a := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by rw [hm]; exact sub_ne_zero.mpr hab
  have hTm : T m = 0 := by rw [hm, map_sub, comm a b, sub_self]
  have hmm : m * m = -nrm T m • (1 : H) := by
    rw [mul_self_eq hqc m, hTm, zero_smul, zero_sub, neg_smul]
  by_cases hn : nrm T m = 0
  · -- the commutator `m` is nilpotent: replace it by a commutator of `m`
    have hmm0 : m * m = 0 := by rw [hmm, hn, neg_zero, zero_smul]
    obtain ⟨w, hw⟩ : ∃ w, T (m * w) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm0 (hnd _ hcon)
    have hnmw : nrm T (m * w) = 0 := by rw [nrm_mul h1 hqc, hn, zero_mul]
    have hmwmw : (m * w) * (m * w) = T (m * w) • (m * w) := by
      rw [mul_self_eq hqc (m * w), hnmw, zero_smul, sub_zero]
    have hTk : T (m * w - w * m) = 0 := by rw [map_sub, comm m w, sub_self]
    refine ⟨m * w - w * m, hTk, T (m * w) ^ 2, pow_ne_zero 2 hw, ?_⟩
    have e1 : T ((m * w - w * m) * (m * w - w * m)) = 2 * T (m * w) ^ 2 := by
      have t1 : T (m * w * (m * w)) = T (m * w) ^ 2 := by
        rw [hmwmw, map_smul, smul_eq_mul, sq]
      have t2 : T (m * w * (w * m)) = 0 := by
        rw [comm, mul_assoc, ← mul_assoc m m w, hmm0, zero_mul, mul_zero, map_zero]
      have t3 : T (w * m * (m * w)) = 0 := by
        rw [mul_assoc, ← mul_assoc m m w, hmm0, zero_mul, mul_zero, map_zero]
      have t4 : T (w * m * (w * m)) = T (m * w) ^ 2 := by
        have e2 : w * m * (w * m) = w * (m * w * m) := by simp only [mul_assoc]
        have e3 : m * w * m * w = m * w * (m * w) := by simp only [mul_assoc]
        rw [e2, comm, e3, t1]
      simp only [sub_mul, mul_sub, map_sub, t1, t2, t3, t4]
      ring
    rw [mul_self_eq hqc (m * w - w * m), hTk, zero_smul, zero_sub, ← neg_smul]
    congr 1
    unfold nrm
    rw [hTk, e1]
    ring
  · exact ⟨m, hTm, -nrm T m, neg_ne_zero.mpr hn, hmm⟩

/-- The non-commutative case: a representation by `2 × 2` matrices with trace `T`. -/
theorem exists_algHom_of_not_comm (h1 : T 1 = 2) (hqc : QC T)
    (hnd : ∀ x : H, (∀ y, T (x * y) = 0) → x = 0) (hnc : ∃ a b : H, a * b ≠ b * a) :
    ∃ φ : H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, ∀ u, (φ u).trace = T u := by
  obtain ⟨j, hjj, hTj⟩ := exists_mul_self_eq_one h1 hqc hnd hnc
  obtain ⟨e, hedef⟩ : ∃ e, e = (2⁻¹ : ℂ) • ((1 : H) + j) := ⟨_, rfl⟩
  obtain ⟨e', he'def⟩ : ∃ e', e' = (2⁻¹ : ℂ) • ((1 : H) - j) := ⟨_, rfl⟩
  have he : e * e = e := by
    rw [hedef]
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, hjj]
    module
  have he' : e' * e' = e' := by
    rw [he'def]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, hjj]
    module
  have h0 : e * e' = 0 := by
    rw [hedef, he'def]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, add_mul, mul_one, one_mul, hjj]
    module
  have h0' : e' * e = 0 := by
    rw [hedef, he'def]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, mul_one, one_mul, hjj]
    module
  have hsum : e + e' = 1 := by
    rw [hedef, he'def]
    module
  have hsum' : e' + e = 1 := by rw [add_comm]; exact hsum
  have hTe : T e = 1 := by
    rw [hedef, map_smul, map_add, h1, hTj, smul_eq_mul]
    norm_num
  have hTe' : T e' = 1 := by
    rw [he'def, map_smul, map_sub, h1, hTj, smul_eq_mul]
    norm_num
  by_cases hz : ∃ z, e * z * e' ≠ 0
  · obtain ⟨z, hz⟩ := hz
    exact exists_algHom_of_offdiag h1 hqc hnd he he' h0 h0' hsum hTe z hz
  by_cases hz' : ∃ z, e' * z * e ≠ 0
  · obtain ⟨z, hz'⟩ := hz'
    exact exists_algHom_of_offdiag h1 hqc hnd he' he h0' h0 hsum' hTe' z hz'
  exfalso
  push Not at hz hz'
  have dec : ∀ u : H, u = T (e * u) • e + T (e' * u) • e' := by
    intro u
    have : u = e * u * e + e * u * e' + (e' * u * e + e' * u * e') := by
      rw [← mul_add, ← mul_add, hsum, mul_one, mul_one, ← add_mul, hsum, one_mul]
    rw [hz, hz', add_zero, zero_add, peirce_diag h1 hqc h0 hsum hTe he,
      peirce_diag h1 hqc h0' hsum' hTe' he'] at this
    exact this
  obtain ⟨a, b, hab⟩ := hnc
  apply hab
  rw [dec a, dec b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, he, he', h0, h0', smul_zero,
    add_zero, zero_add, smul_smul, mul_comm]

/-- A commutative algebra with the polarised Cayley–Hamilton identity and `T 1 = 2` has a
character: it is non-zero and integral over `ℂ`, so the quotient by a maximal ideal is `ℂ`. -/
theorem exists_character_of_comm (h1 : T 1 = 2) (hqc : QC T) (hcomm : ∀ a b : H, a * b = b * a) :
    Nonempty (H →ₐ[ℂ] ℂ) := by
  have hnt : Nontrivial H := ⟨⟨1, 0, fun h => by
    have := congrArg T h
    rw [h1, map_zero] at this
    exact two_ne_zero this⟩⟩
  let _ : CommRing H := { (inferInstance : Ring H) with mul_comm := hcomm }
  obtain ⟨m, hm⟩ := Ideal.exists_maximal H
  let _ : Field (H ⧸ m) := Ideal.Quotient.field m
  have hint : Algebra.IsIntegral ℂ (H ⧸ m) := ⟨fun q => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (T x) * Polynomial.X + Polynomial.C (nrm T x), ?_, ?_⟩
    · monicity!
    · have h := mul_self_eq hqc x
      have h2 : (Ideal.Quotient.mk m) (x * x) =
          (Ideal.Quotient.mk m) (T x • x - nrm T x • (1 : H)) := congrArg _ h
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, sq]
      rw [← map_mul, h2, map_sub, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_one,
        mul_one]
      have e1 : (Ideal.Quotient.mk m) (algebraMap ℂ H (T x)) = algebraMap ℂ (H ⧸ m) (T x) := rfl
      have e2 : (Ideal.Quotient.mk m) (algebraMap ℂ H (nrm T x)) =
          algebraMap ℂ (H ⧸ m) (nrm T x) := rfl
      rw [e1, e2]
      ring⟩
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := H ⧸ m)
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId ℂ (H ⧸ m)) hbij).symm : (H ⧸ m) →ₐ[ℂ] ℂ).comp
    (Ideal.Quotient.mkₐ ℂ m)⟩

/-- The commutative case: the diagonal representation `x ↦ diag (χ x, χ (T x - x))` attached to
a character `χ` has trace `T`. -/
theorem exists_algHom_of_comm (h1 : T 1 = 2) (hqc : QC T) (hcomm : ∀ a b : H, a * b = b * a) :
    ∃ φ : H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, ∀ u, (φ u).trace = T u := by
  obtain ⟨χ⟩ := exists_character_of_comm h1 hqc hcomm
  have hsig_mul : ∀ u v, sig T (u * v) = sig T u * sig T v := fun u v => by
    rw [sig_mul hqc, hcomm]
  have hsig_add : ∀ u v, sig T (u + v) = sig T u + sig T v := by
    intro u v
    unfold sig
    rw [map_add]
    module
  have hsig_smul : ∀ (a : ℂ) u, sig T (a • u) = a • sig T u := by
    intro a u
    unfold sig
    rw [map_smul, smul_eq_mul]
    module
  have hsig_one : sig T 1 = 1 := by
    unfold sig
    rw [h1]
    module
  let φl : H →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun u => !![χ u, 0; 0, χ (sig T u)]
      map_add' := by
        intro u v
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hsig_add]
      map_smul' := by
        intro a u
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hsig_smul] }
  have hφ : ∀ u, φl u = !![χ u, 0; 0, χ (sig T u)] := fun u => rfl
  refine ⟨AlgHom.ofLinearMap φl ?_ ?_, ?_⟩
  · rw [hφ, hsig_one, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro u v
    rw [hφ, hφ, hφ, Matrix.mul_fin_two, hsig_mul, map_mul, map_mul]
    simp
  · intro u
    rw [AlgHom.ofLinearMap_apply, hφ, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_add]
    have : u + sig T u = T u • (1 : H) := by unfold sig; module
    rw [this, map_smul, map_one, smul_eq_mul, mul_one]

/-- A `ℂ`-algebra with a linear form `T` such that `T 1 = 2`, satisfying the polarised
Cayley–Hamilton identity and with non-degenerate trace pairing `(x, y) ↦ T (x * y)`, has a
representation by `2 × 2` complex matrices whose trace is `T`. -/
theorem exists_algHom (h1 : T 1 = 2) (hqc : QC T)
    (hnd : ∀ x : H, (∀ y, T (x * y) = 0) → x = 0) :
    ∃ φ : H →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, ∀ u, (φ u).trace = T u := by
  by_cases hc : ∀ a b : H, a * b = b * a
  · exact exists_algHom_of_comm h1 hqc hc
  · push Not at hc
    exact exists_algHom_of_not_comm h1 hqc hnd hc

end Abstract

section LinearExtension

open MonoidAlgebra

variable {G : Type*} {f : G → ℂ}

/-- The linear extension of a function on `G` to the group algebra `ℂ[G]`. -/
noncomputable def traceForm (f : G → ℂ) : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ f).comp (coeffLinearEquiv ℂ).toLinearMap

/-- The value of the linear extension on a monomial. -/
theorem traceForm_single (g : G) (c : ℂ) : traceForm f (single g c) = c * f g := by
  simp [traceForm]

end LinearExtension

section Construction

open MonoidAlgebra

variable {G : Type*} [Group G] {f : G → ℂ}

/-- A function satisfying the trace identity takes the same value on `g` and `g⁻¹`. -/
theorem map_inv_eq (h1 : f 1 = 2) (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h) (g : G) :
    f g⁻¹ = f g := by
  have := h 1 g
  rw [one_mul, one_mul, h1] at this
  linear_combination this

/-- A function satisfying the trace identity is a class function. -/
theorem map_mul_comm (h1 : f 1 = 2) (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h)
    (a b : G) : f (a * b) = f (b * a) := by
  have e1 := h a b
  have e2 := h b a
  have e3 : f (b * a⁻¹) = f (a * b⁻¹) := by
    rw [← map_inv_eq h1 h (a * b⁻¹), mul_inv_rev, inv_inv]
  rw [e3] at e2
  linear_combination e1 - e2

/-- The linear extension of a class function is a trace on the group algebra. -/
theorem traceForm_mul_comm (hf : ∀ a b : G, f (a * b) = f (b * a)) (x y : MonoidAlgebra ℂ G) :
    traceForm f (x * y) = traceForm f (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [add_mul, mul_add, map_add, map_add, ih₁, ih₂]
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => rw [add_mul, mul_add, map_add, map_add, ih₁, ih₂]
    | single k d =>
      rw [single_mul_single, single_mul_single, traceForm_single, traceForm_single, hf g k,
        mul_comm c d]

/-- The radical of the pairing `(x, y) ↦ traceForm f (x * y)` on the group algebra, for a class
function `f`. -/
def radical (f : G → ℂ) (hf : ∀ a b : G, f (a * b) = f (b * a)) : Ideal (MonoidAlgebra ℂ G) where
  carrier := {x | ∀ y, traceForm f (x * y) = 0}
  add_mem' := by
    intro a b ha hb y
    rw [add_mul, map_add, ha y, hb y, add_zero]
  zero_mem' := by
    intro y
    rw [zero_mul, map_zero]
  smul_mem' := by
    intro c x hx y
    rw [smul_eq_mul, traceForm_mul_comm hf, ← mul_assoc, traceForm_mul_comm hf]
    exact hx (y * c)

instance (hf : ∀ a b : G, f (a * b) = f (b * a)) : (radical f hf).IsTwoSided :=
  ⟨fun {x} y hx z => by rw [mul_assoc]; exact hx (y * z)⟩

variable (hf : ∀ a b : G, f (a * b) = f (b * a))

/-- The projection of the group algebra onto its quotient by the radical of the pairing. -/
noncomputable abbrev proj : MonoidAlgebra ℂ G →ₐ[ℂ] MonoidAlgebra ℂ G ⧸ radical f hf :=
  Ideal.Quotient.mkₐ ℂ (radical f hf)

/-- The projection onto the quotient is surjective. -/
theorem proj_surjective : Function.Surjective (proj hf) :=
  Ideal.Quotient.mkₐ_surjective ℂ (radical f hf)

/-- The kernel of the projection is the radical. -/
theorem proj_eq_zero {x : MonoidAlgebra ℂ G} : proj hf x = 0 ↔ x ∈ radical f hf :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The linear extension of `f` is constant on the fibres of the projection. -/
theorem traceForm_eq_of_proj_eq {x y : MonoidAlgebra ℂ G} (hxy : proj hf x = proj hf y) :
    traceForm f x = traceForm f y := by
  have h0 : proj hf (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h2 := (proj_eq_zero hf).mp h0 1
  rw [mul_one, map_sub] at h2
  exact sub_eq_zero.mp h2

/-- A chosen preimage under the projection projects back to the given element. -/
theorem proj_surjInv (q : MonoidAlgebra ℂ G ⧸ radical f hf) :
    proj hf (Function.surjInv (proj_surjective hf) q) = q :=
  Function.surjInv_eq (proj_surjective hf) q

/-- The linear form induced by `f` on the quotient of the group algebra by the radical. -/
noncomputable def traceBar : (MonoidAlgebra ℂ G ⧸ radical f hf) →ₗ[ℂ] ℂ where
  toFun q := traceForm f (Function.surjInv (proj_surjective hf) q)
  map_add' := by
    intro a b
    rw [← map_add]
    apply traceForm_eq_of_proj_eq hf
    rw [map_add, proj_surjInv, proj_surjInv, proj_surjInv]
  map_smul' := by
    intro c a
    rw [RingHom.id_apply, ← map_smul]
    apply traceForm_eq_of_proj_eq hf
    rw [map_smul, proj_surjInv, proj_surjInv]

/-- The induced form on the quotient, composed with the projection, is the linear extension
of `f`. -/
theorem traceBar_proj (x : MonoidAlgebra ℂ G) : traceBar hf (proj hf x) = traceForm f x :=
  traceForm_eq_of_proj_eq hf (proj_surjInv hf _)

/-- The trace pairing on the quotient by the radical is non-degenerate. -/
theorem traceBar_nondegenerate (q : MonoidAlgebra ℂ G ⧸ radical f hf)
    (hq : ∀ y, traceBar hf (q * y) = 0) : q = 0 := by
  obtain ⟨x, rfl⟩ := proj_surjective hf q
  rw [proj_eq_zero]
  intro y
  have := hq (proj hf y)
  rwa [← map_mul, traceBar_proj] at this

/-- The image of a group element in the quotient algebra. -/
noncomputable def img (g : G) : MonoidAlgebra ℂ G ⧸ radical f hf := proj hf (single g 1)

/-- The images of group elements multiply as in the group. -/
theorem img_mul (g k : G) : img hf (g * k) = img hf g * img hf k := by
  unfold img
  rw [← map_mul, single_mul_single, mul_one]

/-- The induced form takes the value `f g` on the image of `g`. -/
theorem traceBar_img (g : G) : traceBar hf (img hf g) = f g := by
  unfold img
  rw [traceBar_proj, traceForm_single, one_mul]

/-- The induced form takes the value `f (g * k)` on the product of the images of `g` and `k`. -/
theorem traceBar_img_mul (g k : G) : traceBar hf (img hf g * img hf k) = f (g * k) := by
  rw [← img_mul, traceBar_img]

/-- The projection of a monomial is a multiple of the image of the group element. -/
theorem proj_single (g : G) (c : ℂ) : proj hf (single g c) = c • img hf g := by
  unfold img
  rw [← map_smul, smul_single', mul_one]

/-- In the quotient by the radical, `g⁻¹ = f g - g`. -/
theorem img_inv (h1 : f 1 = 2) (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h) (g : G) :
    img hf g⁻¹ = f g • 1 - img hf g := by
  have hmem : single g⁻¹ (1 : ℂ) + single g 1 - f g • (1 : MonoidAlgebra ℂ G) ∈ radical f hf := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
    | single w c =>
      simp only [sub_mul, add_mul, single_mul_single, smul_mul_assoc, one_mul, map_sub, map_add,
        map_smul, traceForm_single, smul_eq_mul]
      have e1 : f (g⁻¹ * w) = f (g * w⁻¹) := by
        rw [← map_inv_eq h1 h (g⁻¹ * w), mul_inv_rev, inv_inv, hf]
      have e2 := h g w
      rw [e1]
      linear_combination c * e2
  have := (proj_eq_zero hf).mpr hmem
  rw [map_sub, map_add, map_smul, map_one] at this
  unfold img
  linear_combination (norm := module) this

/-- The polarised Cayley–Hamilton identity for the images of two group elements. -/
theorem qc_img (h1 : f 1 = 2) (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h) (g k : G) :
    img hf g * img hf k + img hf k * img hf g =
      f g • img hf k + f k • img hf g + (f (g * k) - f g * f k) • 1 := by
  have e1 := img_inv hf h1 h (g * k)
  rw [mul_inv_rev, img_mul, img_inv hf h1 h g, img_inv hf h1 h k, img_mul] at e1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1
  linear_combination (norm := module) e1

/-- The polarised Cayley–Hamilton identity holds in the quotient of the group algebra by the
radical. -/
theorem qc_traceBar (h1 : f 1 = 2) (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h) :
    QC (traceBar hf) := by
  intro x y
  obtain ⟨a, rfl⟩ := proj_surjective hf x
  obtain ⟨b, rfl⟩ := proj_surjective hf y
  induction a using MonoidAlgebra.induction_linear generalizing b with
  | zero => simp
  | add a₁ a₂ ih₁ ih₂ =>
    have e1 := ih₁ b
    have e2 := ih₂ b
    simp only [map_add, add_mul, mul_add]
    linear_combination (norm := module) e1 + e2
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, mul_add]
      linear_combination (norm := module) ih₁ + ih₂
    | single k d =>
      have e := qc_img hf h1 h g k
      rw [proj_single, proj_single]
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, traceBar_img,
        traceBar_img_mul]
      linear_combination (norm := module) (c * d) • e

end Construction

end Helling

/-- **Helling's theorem.**  A complex-valued function `f` on a group `G` with `f 1 = 2` that
satisfies the trace identity `f (g * h) + f (g * h⁻¹) = f g * f h` is the character of a
representation of `G` in `SL(2, ℂ)`. -/
theorem exists_rep_of_traceIdentity {G : Type*} [Group G] (f : G → ℂ) (h1 : f 1 = 2)
    (h : ∀ g h : G, f (g * h) + f (g * h⁻¹) = f g * f h) :
    ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ g, Matrix.trace (ρ g).1 = f g := by
  have hf := Helling.map_mul_comm h1 h
  have hT1 : Helling.traceBar hf 1 = 2 := by
    rw [← map_one (Helling.proj hf), Helling.traceBar_proj, MonoidAlgebra.one_def,
      Helling.traceForm_single, one_mul, h1]
  obtain ⟨φ, hφ⟩ := Helling.exists_algHom hT1 (Helling.qc_traceBar hf h1 h)
    (Helling.traceBar_nondegenerate hf)
  have htr : ∀ g, (φ (Helling.img hf g)).trace = f g := fun g => by
    rw [hφ, Helling.traceBar_img]
  have hdet : ∀ g, (φ (Helling.img hf g)).det = 1 := by
    intro g
    have e1 := htr g
    have e2 := htr (g * g)
    rw [Helling.img_mul, map_mul] at e2
    have e3 := h g g
    rw [mul_inv_cancel, h1] at e3
    rw [Matrix.trace_fin_two] at e1
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at e2
    rw [Matrix.det_fin_two]
    linear_combination ((φ (Helling.img hf g) 0 0 + φ (Helling.img hf g) 1 1 + f g) / 2) * e1
      - (1 / 2) * e2 - (1 / 2) * e3
  obtain ⟨r, hr⟩ : ∃ r : G → Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ∀ g, (r g).1 = φ (Helling.img hf g) := ⟨fun g => ⟨φ (Helling.img hf g), hdet g⟩, fun g => rfl⟩
  refine ⟨MonoidHom.mk' r fun g k => Subtype.ext ?_, fun g => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_mul, hr, hr, hr, Helling.img_mul, map_mul]
  · change Matrix.trace (r g).1 = f g
    rw [hr, htr]

end CharacterVariety
