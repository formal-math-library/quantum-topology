/-
String decompositions: the shift operators, ladders of operators, twisted derivations.
-/
import Canon.Crystal.StringShift
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Max
import Canon.QuantumGroup.DividedPower
import Mathlib.Algebra.Algebra.Bilinear

/-!
# String decompositions

Lemmas on the shift operators `Crystal.stringShift` along strings, and two ways of proving that
every vector is in exactly one way a finite sum `∑ n, f^(n) u_n`: for a ladder of operators
`D n` with a lowering operator `E`, and for a twisted derivation `E` of an algebra with
`E (θ x) = x + v⁻² θ E x`.  Nothing here mentions a quantum group.
-/

section

/-!
## Lemmas on the string shift operators

Working rules for `Crystal.dividedPowerInt`, `Crystal.stringSum` and `Crystal.stringShift`.

* For any family of subspaces `H`: the value of the string sum on a single entry
  (`Crystal.stringSum_of`); when the string decomposition holds, the value of the shift on
  `f^(n) u` (`Crystal.stringShift_apply`), its uniqueness (`Crystal.eq_stringShift`) and an
  induction principle (`Crystal.string_induction`).
* For a constant family `H n = W`: the comparison with sums over finitely supported sequences
  (`Crystal.stringSum_const`, `Crystal.stringSum_const_bijective`), the composites of the shifts
  by `1` and `-1`, and the kernel of the shift by `-1` (`Crystal.ker_stringShift_neg_one`).
-/

namespace Crystal

open scoped DirectSum
open QuantumGroup

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable (v : kˣ) (H : ℕ → Submodule k V) (f : Module.End k V)

/-- For a natural exponent, `dividedPowerInt` is the divided power `f ^ n / [n]_v!`. -/
theorem dividedPowerInt_natCast (n : ℕ) :
    dividedPowerInt v f (n : ℤ) = (qFactorial v n)⁻¹ • f ^ n := by
  simp [dividedPowerInt]

/-- For a negative exponent, `dividedPowerInt` is zero. -/
theorem dividedPowerInt_of_neg {m : ℤ} (h : m < 0) : dividedPowerInt v f m = 0 := by
  simp [dividedPowerInt, not_le.mpr h]

/-- The divided power with exponent `0` is the identity. -/
theorem dividedPowerInt_zero : dividedPowerInt v f 0 = 1 := by
  simp [dividedPowerInt]

/-- The divided power with exponent `1` is the operator itself. -/
theorem dividedPowerInt_one : dividedPowerInt v f 1 = f := by
  simp [dividedPowerInt]

/-- The string sum on a sequence with a single entry `u` at `n` is `f^(n+d) u`. -/
theorem stringSum_of (d : ℤ) (n : ℕ) (u : H n) :
    stringSum v H f d (DirectSum.of (fun n => H n) n u) = dividedPowerInt v f (n + d) (u : V) := by
  rw [← DirectSum.lof_eq_of k, stringSum, DirectSum.toModule_lof]
  rfl

/-- When the string decomposition holds, the shift by `d` sends `f^(n) u`, for `u` in `H n`, to
`f^(n+d) u`. -/
theorem stringShift_apply (hbij : Function.Bijective (stringSum v H f 0)) (d : ℤ) (n : ℕ)
    {u : V} (hu : u ∈ H n) :
    stringShift v H f d (dividedPowerInt v f n u) = dividedPowerInt v f (n + d) u := by
  have h0 := stringSum_of v H f 0 n ⟨u, hu⟩
  rw [add_zero] at h0
  have hsymm : (LinearEquiv.ofBijective (stringSum v H f 0) hbij).symm (dividedPowerInt v f n u) =
      DirectSum.of (fun n => H n) n ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, h0]
  unfold stringShift
  rw [dif_pos hbij, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, stringSum_of]

/-- When the string decomposition fails, the shift is zero. -/
theorem stringShift_of_not_bijective (hbij : ¬ Function.Bijective (stringSum v H f 0)) (d : ℤ) :
    stringShift v H f d = 0 := by
  unfold stringShift
  rw [dif_neg hbij]

/-- If every vector is a string sum, an additive property that holds for all `f^(n) u` with `u`
in `H n` holds for all vectors. -/
theorem string_induction (hsurj : Function.Surjective (stringSum v H f 0)) {P : V → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hH : ∀ (n : ℕ) (u : V), u ∈ H n → P (dividedPowerInt v f n u)) (x : V) : P x := by
  obtain ⟨l, rfl⟩ := hsurj x
  induction l using DirectSum.induction_on with
  | zero => simpa using h0
  | of n u =>
    rw [stringSum_of, add_zero]
    exact hH n u u.2
  | add a b ha hb =>
    rw [map_add]
    exact hadd _ _ ha hb

/-- When the string decomposition holds, the shift by `d` is the only linear operator sending
`f^(n) u` to `f^(n+d) u` for all `n` and all `u` in `H n`. -/
theorem eq_stringShift (hbij : Function.Bijective (stringSum v H f 0)) (d : ℤ)
    (T : Module.End k V)
    (hT : ∀ (n : ℕ) (u : V), u ∈ H n → T (dividedPowerInt v f n u) = dividedPowerInt v f (n + d) u) :
    T = stringShift v H f d := by
  ext x
  refine string_induction v H f hbij.2 (P := fun x => T x = stringShift v H f d x) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro n u hu
    rw [hT n u hu, stringShift_apply v H f hbij d n hu]

/-! ### A constant family of subspaces -/

/-- For a constant family of subspaces, the string sum is the sum over finitely supported
sequences, read through the identification of the two kinds of direct sum. -/
theorem stringSum_const (W : Submodule k V) (d : ℤ) :
    stringSum v (fun _ => W) f d =
      (Finsupp.lsum k fun n : ℕ => dividedPowerInt v f (n + d) ∘ₗ W.subtype :
          (ℕ →₀ W) →ₗ[k] V) ∘ₗ
        ((finsuppLEquivDirectSum k W ℕ).symm : (⨁ _ : ℕ, W) →ₗ[k] (ℕ →₀ W)) := by
  refine DirectSum.linearMap_ext k fun n => ?_
  ext u
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    finsuppLEquivDirectSum_symm_lof]
  rw [DirectSum.lof_eq_of, stringSum_of]
  simp

/-- For a constant family of subspaces, the string decomposition holds as soon as the sum over
finitely supported sequences is bijective. -/
theorem stringSum_const_bijective (W : Submodule k V)
    (h : Function.Bijective (Finsupp.lsum k fun n : ℕ => dividedPowerInt v f n ∘ₗ W.subtype :
      (ℕ →₀ W) →ₗ[k] V)) :
    Function.Bijective (stringSum v (fun _ => W) f 0) := by
  rw [stringSum_const]
  simp only [add_zero]
  exact h.comp (finsuppLEquivDirectSum k W ℕ).symm.bijective

/-- For a constant family, shifting up by one step and then down by one step is the identity. -/
theorem stringShift_neg_one_comp_one (W : Submodule k V)
    (hbij : Function.Bijective (stringSum v (fun _ => W) f 0)) :
    stringShift v (fun _ => W) f (-1) ∘ₗ stringShift v (fun _ => W) f 1 = LinearMap.id := by
  ext x
  refine string_induction v (fun _ => W) f hbij.2
    (P := fun x => (stringShift v (fun _ => W) f (-1) ∘ₗ stringShift v (fun _ => W) f 1) x =
      LinearMap.id x) ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro n u hu
    have h1 := stringShift_apply v (fun _ => W) f hbij 1 n hu
    have h2 := stringShift_apply v (fun _ => W) f hbij (-1) (n + 1) hu
    rw [LinearMap.comp_apply, h1, LinearMap.id_apply]
    push_cast at h2
    rw [h2]
    congr 2
    ring

/-- For a constant family, shifting down by one step and then up by one step fixes `f^(n+1) u`
and kills `f^(0) u = u`, for `u` in the subspace. -/
theorem stringShift_one_neg_one_apply_succ (W : Submodule k V)
    (hbij : Function.Bijective (stringSum v (fun _ => W) f 0)) (n : ℕ) {u : V} (hu : u ∈ W) :
    stringShift v (fun _ => W) f 1 (stringShift v (fun _ => W) f (-1)
      (dividedPowerInt v f ((n : ℤ) + 1) u)) = dividedPowerInt v f ((n : ℤ) + 1) u := by
  have h2 := stringShift_apply v (fun _ => W) f hbij (-1) (n + 1) hu
  push_cast at h2
  rw [h2]
  have e : (n : ℤ) + 1 + -1 = (n : ℤ) := by ring
  rw [e, stringShift_apply v (fun _ => W) f hbij 1 n hu]

/-- For a constant family, shifting down by one step kills the subspace. -/
theorem stringShift_neg_one_apply_of_mem (W : Submodule k V)
    (hbij : Function.Bijective (stringSum v (fun _ => W) f 0)) {u : V} (hu : u ∈ W) :
    stringShift v (fun _ => W) f (-1) u = 0 := by
  have h2 := stringShift_apply v (fun _ => W) f hbij (-1) 0 hu
  simp only [Nat.cast_zero, zero_add] at h2
  have h0 : dividedPowerInt v f 0 = 1 := by simp [dividedPowerInt]
  have hneg : dividedPowerInt v f (-1) = 0 := by simp [dividedPowerInt]
  rwa [h0, hneg, Module.End.one_apply, LinearMap.zero_apply] at h2

/-- For a constant family, every vector differs from the result of shifting it down and up
again by an element of the subspace (its component of string length zero). -/
theorem sub_stringShift_one_neg_one_mem (W : Submodule k V)
    (hbij : Function.Bijective (stringSum v (fun _ => W) f 0)) (x : V) :
    x - stringShift v (fun _ => W) f 1 (stringShift v (fun _ => W) f (-1) x) ∈ W := by
  refine string_induction v (fun _ => W) f hbij.2
    (P := fun x => x - stringShift v (fun _ => W) f 1 (stringShift v (fun _ => W) f (-1) x) ∈ W)
    ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  · intro n u hu
    rcases n with _ | n
    · have h0 : dividedPowerInt v f 0 = 1 := dividedPowerInt_zero v f
      simp only [Nat.cast_zero]
      rw [h0, Module.End.one_apply, stringShift_neg_one_apply_of_mem v f W hbij hu, map_zero,
        sub_zero]
      exact hu
    · push_cast
      rw [stringShift_one_neg_one_apply_succ v f W hbij n hu, sub_self]
      exact zero_mem _

/-- For a constant family `H n = W`, the kernel of the shift by `-1` is `W`. -/
theorem ker_stringShift_neg_one (W : Submodule k V)
    (hbij : Function.Bijective (stringSum v (fun _ => W) f 0)) :
    LinearMap.ker (stringShift v (fun _ => W) f (-1)) = W := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have := sub_stringShift_one_neg_one_mem v f W hbij x
    rwa [h, map_zero, sub_zero] at this
  · exact fun h => stringShift_neg_one_apply_of_mem v f W hbij h

end Crystal


end

section

/-!
## String decomposition along a ladder

Let `E` be a locally nilpotent endomorphism of a vector space `V` and let `D n`, `n : ℕ`, be
endomorphisms with `D 0 = 1` and `E ∘ D (n + 1) = a n • D (n + 1) ∘ E + b n • D n`, all `b n`
nonzero.  Then `V` is the direct sum of the subspaces `D n (ker E)`: the map
`(u n) ↦ ∑ n, D n (u n)` from finitely supported sequences in `ker E` to `V` is bijective.

This is the linear algebra behind Kashiwara's operators: there `E` is the twisted derivation
`e'_i` of the negative part of a quantum group and `D n` is left multiplication by the divided
power `f_i^(n)`, with `E ∘ D (n + 1) = q_i^(-2 (n + 1)) • D (n + 1) ∘ E + q_i^(-n) • D n`.

## Main results

* `Crystal.ladder_lsum_injective`, `Crystal.ladder_lsum_surjective`,
  `Crystal.ladder_lsum_bijective`: the string decomposition.
-/

namespace Crystal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {E : Module.End K V} {D : ℕ → Module.End K V} {a b : ℕ → K}

/-- Along a ladder, `E` lowers `D (n + 1) u` to a multiple of `D n u` when `E u = 0`. -/
theorem ladder_apply_succ (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    {u : V} (hu : E u = 0) (n : ℕ) : E (D (n + 1) u) = b n • D n u := by
  have h := LinearMap.congr_fun (hD n) u
  simpa [hu] using h

/-- Iterating: `E ^ m` sends `D (n + m) u` to a nonzero multiple of `D n u` when `E u = 0`. -/
theorem ladder_pow_apply_add (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    (hb : ∀ n, b n ≠ 0) {u : V} (hu : E u = 0) (n m : ℕ) :
    ∃ c : K, c ≠ 0 ∧ (E ^ m) (D (n + m) u) = c • D n u := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * b (n + m), mul_ne_zero hc (hb _), ?_⟩
    rw [pow_succ, Module.End.mul_apply, ← add_assoc, ladder_apply_succ hD hu, map_smul, h, smul_smul,
      mul_comm]

/-- `E ^ m` kills `D n u` when `E u = 0`, `D 0 = 1` and `n < m`. -/
theorem ladder_pow_apply_of_lt (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    (hD0 : D 0 = 1) {u : V} (hu : E u = 0) {n m : ℕ} (h : n < m) : (E ^ m) (D n u) = 0 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
    rw [hD0, pow_succ, Module.End.mul_apply, Module.End.one_apply, hu, map_zero]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h))
    rw [pow_succ, Module.End.mul_apply, ladder_apply_succ hD hu, map_smul,
      ih (Nat.lt_of_succ_lt_succ h), smul_zero]


/-- The string map of a ladder is injective: a finite sum `∑ n, D n (u n)` with all `u n` in
`ker E` vanishes only if all `u n` vanish. -/
theorem ladder_lsum_injective (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    (hb : ∀ n, b n ≠ 0) (hD0 : D 0 = 1) :
    Function.Injective
      (Finsupp.lsum K fun n => D n ∘ₗ (LinearMap.ker E).subtype :
        (ℕ →₀ LinearMap.ker E) →ₗ[K] V) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set m := l.support.max' hsupp with hm
  have hmem : m ∈ l.support := Finset.max'_mem _ _
  have key : (E ^ m) ((Finsupp.lsum K fun n => D n ∘ₗ (LinearMap.ker E).subtype) l) =
      (E ^ m) (D m (l m : V)) := by
    rw [Finsupp.lsum_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_single_of_mem m hmem ?_
    intro n hn hnm
    have hlt : n < m := lt_of_le_of_ne (Finset.le_max' _ _ hn) hnm
    simpa using ladder_pow_apply_of_lt hD hD0 (l n).2 hlt
  rw [hl, map_zero] at key
  obtain ⟨c, hc, h⟩ := ladder_pow_apply_add hD hb (l m).2 0 m
  rw [zero_add] at h
  rw [h, hD0, Module.End.one_apply] at key
  have : (l m : V) = 0 := by
    rcases smul_eq_zero.mp key.symm with h0 | h0
    · exact absurd h0 hc
    · exact h0
  exact (Finsupp.mem_support_iff.mp hmem) (Subtype.ext this)

/-- The string map of a ladder is surjective when `E` is locally nilpotent: every vector is a
finite sum `∑ n, D n (u n)` with all `u n` in `ker E`. -/
theorem ladder_lsum_surjective (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    (hb : ∀ n, b n ≠ 0) (hD0 : D 0 = 1) (hnil : ∀ x, ∃ n, (E ^ n) x = 0) :
    Function.Surjective
      (Finsupp.lsum K fun n => D n ∘ₗ (LinearMap.ker E).subtype :
        (ℕ →₀ LinearMap.ker E) →ₗ[K] V) := by
  have step : ∀ n x, (E ^ n) x = 0 →
      x ∈ LinearMap.range (Finsupp.lsum K fun n => D n ∘ₗ (LinearMap.ker E).subtype :
        (ℕ →₀ LinearMap.ker E) →ₗ[K] V) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, Module.End.one_apply] at hx
      rw [hx]
      exact zero_mem _
    | succ n ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      obtain ⟨l, hl⟩ := ih (E x) hx
      -- the lift of `E x` one step up the ladder
      set x' := (Finsupp.lsum K fun n => ((b n)⁻¹ • D (n + 1)) ∘ₗ (LinearMap.ker E).subtype) l
        with hx'
      have hEx' : E x' = E x := by
        rw [← hl, hx', Finsupp.lsum_apply, Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearMap.smul_apply, map_smul]
        rw [ladder_apply_succ hD (l k).2, smul_smul, inv_mul_cancel₀ (hb k), one_smul]
      have hker : x - x' ∈ LinearMap.ker E := by
        rw [LinearMap.mem_ker, map_sub, hEx', sub_self]
      have hx'range : x' ∈ LinearMap.range (Finsupp.lsum K fun n =>
          D n ∘ₗ (LinearMap.ker E).subtype : (ℕ →₀ LinearMap.ker E) →ₗ[K] V) := by
        rw [hx', Finsupp.lsum_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        refine ⟨Finsupp.single (k + 1) ((b k)⁻¹ • l k), ?_⟩
        simp
      have h0 : x - x' ∈ LinearMap.range (Finsupp.lsum K fun n =>
          D n ∘ₗ (LinearMap.ker E).subtype : (ℕ →₀ LinearMap.ker E) →ₗ[K] V) :=
        ⟨Finsupp.single 0 ⟨x - x', hker⟩, by simp [hD0]⟩
      have := add_mem h0 hx'range
      rwa [sub_add_cancel] at this
  intro x
  obtain ⟨n, hn⟩ := hnil x
  exact step n x hn

/-- **String decomposition along a ladder.** Let `E` be a locally nilpotent endomorphism and
`D n` endomorphisms with `D 0 = 1` and `E ∘ D (n + 1) = a n • D (n + 1) ∘ E + b n • D n`, where
all `b n` are nonzero.  Then every vector is uniquely a finite sum `∑ n, D n (u n)` with all
`u n` in `ker E`; that is, the map `(u n) ↦ ∑ n, D n (u n)` is bijective. -/
theorem ladder_lsum_bijective (hD : ∀ n, E ∘ₗ D (n + 1) = a n • (D (n + 1) ∘ₗ E) + b n • D n)
    (hb : ∀ n, b n ≠ 0) (hD0 : D 0 = 1) (hnil : ∀ x, ∃ n, (E ^ n) x = 0) :
    Function.Bijective
      (Finsupp.lsum K fun n => D n ∘ₗ (LinearMap.ker E).subtype :
        (ℕ →₀ LinearMap.ker E) →ₗ[K] V) :=
  ⟨ladder_lsum_injective hD hb hD0, ladder_lsum_surjective hD hb hD0 hnil⟩

/-! ### Operators on the strings

For a bijective string map `S`, with inverse `S⁻¹`, relabelling the strings along `g : ℕ → ℕ`
gives the operator `S ∘ mapDomain g ∘ S⁻¹`, and lowering them by one step gives
`S ∘ comapDomain (· + 1) ∘ S⁻¹`.  Kashiwara's operators `f̃_i` and `ẽ_i` have this form, with
`g = (· + 1)`. -/

end Crystal


end

section

/-!
## String decomposition for a twisted derivation

Let `A` be an algebra over a field `K`, `θ` an element of `A`, `v` a unit of `K` and `E` a
linear endomorphism of `A` with `E (θ x) = x + v⁻² θ E x` (for the negative part of a quantum
group: `θ = f_i`, `E = e'_i`, `v = q_i`).  If `E` is locally nilpotent and no quantum integer
`[n]_v`, `n ≥ 1`, vanishes, then `A` is the direct sum of the subspaces `θ^(n) ker E`, where
`θ^(n) = θ^n / [n]_v!`.

## Main results

* `Crystal.qder_pow_mul`, `Crystal.qder_dividedPower_mul`: the commutation of `E` with powers
  and divided powers of `θ`.
* `Crystal.qder_lsum_bijective`, `Crystal.qder_stringSum_bijective`: the string decomposition.
* `Crystal.qder_stringShift_apply`: the values of the shift operators on `θ^(n) u`, `E u = 0`.
-/

namespace Crystal

open QuantumGroup

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {E : A →ₗ[K] A} {θ : A} {v : Kˣ}

/-- A twisted derivation `E` with `E (θ x) = x + v⁻² θ E x` satisfies
`E (θ^(n+1) x) = v^(-2(n+1)) θ^(n+1) E x + v^(-n) [n+1]_v θ^n x`. -/
theorem qder_pow_mul
    (hE : ∀ x, E (θ * x) = x + ((v ^ (-2 : ℤ) : Kˣ) : K) • (θ * E x)) (n : ℕ) (x : A) :
    E (θ ^ (n + 1) * x) = ((v ^ (-2 * ((n : ℤ) + 1)) : Kˣ) : K) • (θ ^ (n + 1) * E x) +
      (((v ^ (-(n : ℤ)) : Kˣ) : K) * qInt v ((n : ℤ) + 1)) • (θ ^ n * x) := by
  induction n with
  | zero => simp [hE, add_comm]
  | succ n ih =>
    have e0 : ((v ^ (-2 : ℤ) : Kˣ) : K) * ((v ^ (-2 * ((n : ℤ) + 1)) : Kˣ) : K) =
        ((v ^ (-2 * (((n + 1 : ℕ) : ℤ) + 1)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add, Nat.cast_succ]
      congr 2
      ring
    have e1 : ((v ^ (-2 : ℤ) : Kˣ) : K) * (((v ^ (-(n : ℤ)) : Kˣ) : K) * qInt v ((n : ℤ) + 1)) =
        ((v ^ (-((n : ℤ) + 1)) : Kˣ) : K) * (((v⁻¹ : Kˣ) : K) * qInt v ((n : ℤ) + 1)) := by
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
        ← zpow_neg_one, ← zpow_add]
      congr 3
      ring
    have e2 : (1 : K) = ((v ^ (-((n : ℤ) + 1)) : Kˣ) : K) * ((v ^ ((n : ℤ) + 1) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]
      simp
    have e3 : (1 : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) *
        (((v ^ (-(n : ℤ)) : Kˣ) : K) * qInt v ((n : ℤ) + 1)) =
        ((v ^ (-(((n + 1 : ℕ) : ℤ))) : Kˣ) : K) * qInt v (((n + 1 : ℕ) : ℤ) + 1) := by
      have h := qInt_add_one' v ((n : ℤ) + 1)
      rw [Nat.cast_succ, h, e1, mul_add, ← e2, add_comm]
    have p1 : θ * (θ ^ (n + 1) * E x) = θ ^ (n + 1 + 1) * E x := by
      rw [← mul_assoc, ← pow_succ']
    have p2 : θ * (θ ^ n * x) = θ ^ (n + 1) * x := by
      rw [← mul_assoc, ← pow_succ']
    have key : E (θ * (θ ^ (n + 1) * x)) =
        ((v ^ (-2 * (((n + 1 : ℕ) : ℤ) + 1)) : Kˣ) : K) • (θ ^ (n + 1 + 1) * E x) +
        (((v ^ (-(((n + 1 : ℕ) : ℤ))) : Kˣ) : K) * qInt v (((n + 1 : ℕ) : ℤ) + 1)) •
          (θ ^ (n + 1) * x) := by
      rw [hE, ih, mul_add, smul_add, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, p1, p2,
        e0, ← e3, add_smul, one_smul]
      abel
    rw [← key, ← mul_assoc, ← pow_succ']

/-- The same rule for divided powers: if no quantum integer `[n+1]_v` vanishes, then
`E (θ^(n+1) x) = v^(-2(n+1)) θ^(n+1) E x + v^(-n) θ^(n) x` for the divided powers
`θ^(n) = θ^n / [n]_v!`. -/
theorem qder_dividedPower_mul
    (hE : ∀ x, E (θ * x) = x + ((v ^ (-2 : ℤ) : Kˣ) : K) • (θ * E x))
    (hv : ∀ n : ℕ, qInt v ((n : ℤ) + 1) ≠ 0) (n : ℕ) (x : A) :
    E (dividedPowerB v θ (n + 1) * x) =
      ((v ^ (-2 * ((n : ℤ) + 1)) : Kˣ) : K) • (dividedPowerB v θ (n + 1) * E x) +
        ((v ^ (-(n : ℤ)) : Kˣ) : K) • (dividedPowerB v θ n * x) := by
  simp only [dividedPowerB, Ring.inverse_eq_inv']
  rw [smul_mul_assoc, map_smul, qder_pow_mul hE, smul_add, smul_smul, smul_smul, smul_mul_assoc,
    smul_mul_assoc, smul_smul, smul_smul, qFactorial_succ, mul_comm ((qFactorial v n * _)⁻¹)]
  congr 2
  rw [mul_inv, mul_comm (((v ^ (-(n : ℤ)) : Kˣ) : K)), ← mul_assoc, mul_assoc _ _ (qInt v _),
    inv_mul_cancel₀ (hv n), mul_one, mul_comm]

/-- **String decomposition for a twisted derivation.** Let `E` be a locally nilpotent linear
endomorphism of an algebra with `E (θ x) = x + v⁻² θ E x`, where no quantum integer `[n+1]_v`
vanishes.  Then every element is uniquely a finite sum `∑ n, θ^(n) u_n` with `E u_n = 0`, where
`θ^(n) = θ^n / [n]_v!`: the map `(u_n) ↦ ∑ n, θ^(n) u_n` is bijective. -/
theorem qder_lsum_bijective
    (hE : ∀ x, E (θ * x) = x + ((v ^ (-2 : ℤ) : Kˣ) : K) • (θ * E x))
    (hv : ∀ n : ℕ, qInt v ((n : ℤ) + 1) ≠ 0) (hnil : ∀ x, ∃ n, (E ^ n) x = 0) :
    Function.Bijective
      (Finsupp.lsum K fun n => LinearMap.mulLeft K (dividedPowerB v θ n) ∘ₗ
        (LinearMap.ker E).subtype : (ℕ →₀ LinearMap.ker E) →ₗ[K] A) := by
  refine ladder_lsum_bijective (E := E) (D := fun n => LinearMap.mulLeft K (dividedPowerB v θ n))
    (a := fun n => ((v ^ (-2 * ((n : ℤ) + 1)) : Kˣ) : K))
    (b := fun n => ((v ^ (-(n : ℤ)) : Kˣ) : K)) ?_ (fun n => Units.ne_zero _) ?_ hnil
  · intro n
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.add_apply, LinearMap.smul_apply]
    exact qder_dividedPower_mul hE hv n x
  · ext x
    simp [dividedPowerB]

/-- The divided power of the operator of left multiplication by `θ` is left multiplication by
the divided power of `θ`. -/
theorem dividedPowerInt_mulLeft (v : Kˣ) (θ : A) (n : ℕ) :
    dividedPowerInt v (LinearMap.mulLeft K θ) (n : ℤ) = LinearMap.mulLeft K (dividedPowerB v θ n) := by
  have hpow : ∀ m : ℕ, (LinearMap.mulLeft K θ) ^ m = LinearMap.mulLeft K (θ ^ m) := by
    intro m
    induction m with
    | zero => simp [Module.End.one_eq_id]
    | succ m ih => rw [pow_succ, ih, pow_succ, LinearMap.mulLeft_mul]; rfl
  rw [dividedPowerInt_natCast, hpow]
  ext x
  simp [dividedPowerB]

/-- **String decomposition for a twisted derivation**, in the form used by the shift operators:
the string sum of the constant family `ker E` for left multiplication by `θ` is bijective. -/
theorem qder_stringSum_bijective
    (hE : ∀ x, E (θ * x) = x + ((v ^ (-2 : ℤ) : Kˣ) : K) • (θ * E x))
    (hv : ∀ n : ℕ, qInt v ((n : ℤ) + 1) ≠ 0) (hnil : ∀ x, ∃ n, (E ^ n) x = 0) :
    Function.Bijective (stringSum v (fun _ => LinearMap.ker E) (LinearMap.mulLeft K θ) 0) := by
  refine stringSum_const_bijective v (LinearMap.mulLeft K θ) (LinearMap.ker E) ?_
  have h := qder_lsum_bijective hE hv hnil
  have e : (fun n : ℕ => dividedPowerInt v (LinearMap.mulLeft K θ) (n : ℤ) ∘ₗ
      (LinearMap.ker E).subtype) =
      fun n : ℕ => LinearMap.mulLeft K (dividedPowerB v θ n) ∘ₗ (LinearMap.ker E).subtype := by
    funext n
    rw [dividedPowerInt_mulLeft]
  rw [e]
  exact h

/-- The shift by `d` along the strings of a twisted derivation sends `θ^(n) u`, for `E u = 0`, to
`θ^(n+d) u`, read as `0` when `n + d` is negative. -/
theorem qder_stringShift_apply
    (hE : ∀ x, E (θ * x) = x + ((v ^ (-2 : ℤ) : Kˣ) : K) • (θ * E x))
    (hv : ∀ n : ℕ, qInt v ((n : ℤ) + 1) ≠ 0) (hnil : ∀ x, ∃ n, (E ^ n) x = 0) (d : ℤ) (n : ℕ)
    {u : A} (hu : E u = 0) :
    stringShift v (fun _ => LinearMap.ker E) (LinearMap.mulLeft K θ) d (dividedPowerB v θ n * u) =
      if 0 ≤ (n : ℤ) + d then dividedPowerB v θ ((n : ℤ) + d).toNat * u else 0 := by
  have h := stringShift_apply v (fun _ => LinearMap.ker E) (LinearMap.mulLeft K θ)
    (qder_stringSum_bijective hE hv hnil) d n (LinearMap.mem_ker.mpr hu)
  rw [dividedPowerInt_mulLeft, LinearMap.mulLeft_apply] at h
  rw [h]
  split_ifs with hd
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hd
    rw [hm, dividedPowerInt_mulLeft, LinearMap.mulLeft_apply, Int.toNat_natCast]
  · rw [dividedPowerInt_of_neg v _ (not_le.mp hd), LinearMap.zero_apply]

end Crystal


end
