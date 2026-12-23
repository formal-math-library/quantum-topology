/-
Tests for the Kashiwara operators of a quantum group, on a module and on the negative part.
-/
import Canon.Crystal.KashiwaraPair
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.UqCommutatorDer
import Canon.Lemmas.Crystal.UqStringSum
import Canon.Lemmas.Crystal.UqRootOfUnity
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.TorusKashiwara
import Canon.Lemmas.Crystal.WeightLatticeSl2
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.QuantumGroup.IntegrableTorus
import Canon.Lemmas.QuantumGroup.IntegrableBridge

/-!
# Tests for the Kashiwara operators `ẽ_i`, `f̃_i`

For `kashiwaraOperators q R M i`, the component `.1` is the pair `(ẽ_i, f̃_i)` of the module `M`
and `.2` is the pair `(ẽ_i, f̃_i)` of the negative part.

* **Integrable modules.**  On a module of type 1 on which `E_i` and `F_i` are locally nilpotent,
  `q` not a root of unity, the module pair has the values of the source on sums of strings of
  weight vectors, it is the only pair of linear operators with these values, it moves the weights
  by the simple root, and it can be read from the lowest vectors of the strings as well.  Outside
  that domain both operators are zero as soon as a quantum factorial vanishes.
* **The negative part.**  The string decomposition along `θ_i` exists and is unique, the pair has
  the values of the source on sums of strings and is the only pair with these values, `ẽ_i`
  undoes `f̃_i`, and neither is the naive operator.  The twisted derivation `e'_i` used there is
  the one of the source: it computes the commutator of `E_i` with the negative part.
* **Highest weight modules.**  On `V(λ)`, among them the modules `V(N)` of quantum `sl₂`: the
  string through the highest weight vector, which is the image of the string through `1` of the
  negative part, the vectors `F_j u_λ`, and the difference between `(ẽ_i, f̃_i)` and the
  generators `(E_i, F_i)`.
-/

namespace QuantumGroup

namespace KashiwaraPairSanity

section Generic

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The defining formulas of the source.  Let `V` be an integrable module, `q` not a root of
unity, and let `u_n`, for `n` in a finite set, be vectors of weight `λ + n α_i` killed by `E_i`
with `n ≤ ⟨h_i, λ + n α_i⟩`; the weight `α_i` is `R.pairing i`, and `⟨h_i, μ⟩ = μ (root i) / d_i`.
Then `f̃_i (∑ n, F_i^(n) u_n) = ∑ n, F_i^(n+1) u_n` and
`ẽ_i (∑ n, F_i^(n) u_n) = ∑ n ≥ 1, F_i^(n-1) u_n`, where `F_i^(n) = F_i ^ n / [n]_(q_i)!`. -/
theorem module_sum_weight_strings (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0)
    (wt : Λ →+ ℤ) (s : Finset ℕ) (u : ℕ → V)
    (hu : ∀ n ∈ s, u n ∈ weightSpace q R V (wt + n • R.pairing i))
    (hE : ∀ n ∈ s, Uq.E k q R i • u n = 0)
    (hn : ∀ n ∈ s, (C.d i : ℤ) * n ≤ (wt + n • R.pairing i) (R.root i)) :
    (kashiwaraOperators q R V i).1.2
        (∑ n ∈ s, (qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u n) =
      ∑ n ∈ s, (qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.F k q R i ^ (n + 1) • u n ∧
    (kashiwaraOperators q R V i).1.1
        (∑ n ∈ s, (qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u n) =
      ∑ n ∈ s.erase 0, (qFactorial (q ^ C.d i) (n - 1))⁻¹ • Uq.F k q R i ^ (n - 1) • u n :=
  ⟨Uq.kashiwaraF_sum_weight_strings hq i hV hnE hnF wt s u hu hE hn,
    Uq.kashiwaraE_sum_weight_strings hq i hV hnE hnF wt s u hu hE hn⟩

/-- One string.  On an integrable module, if `E_i u = 0` and `K_i u = q_i ^ l • u`, then
`f̃_i (F_i^(n) u) = F_i^(n+1) u` for `n ≤ l`, `ẽ_i (F_i^(n+1) u) = F_i^(n) u` for `n + 1 ≤ l`, and
`ẽ_i u = 0`. -/
theorem module_string (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {l : ℕ} {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    (∀ n ≤ l, (kashiwaraOperators q R V i).1.2
          ((qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u) =
        (qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.F k q R i ^ (n + 1) • u) ∧
    (∀ n, n + 1 ≤ l → (kashiwaraOperators q R V i).1.1
        ((qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.F k q R i ^ (n + 1) • u) =
        (qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u) ∧
    (kashiwaraOperators q R V i).1.1 u = 0 := by
  refine ⟨fun n hnl => ?_, fun n hnl => ?_, ?_⟩
  · have h := Uq.kashiwaraF_dividedF i hq hV hnE hnF hnl hE hK
    have h2 := Uq.dividedF_natCast_apply (q := q) (R := R) i (n + 1) u
    rw [Nat.cast_add, Nat.cast_one] at h2
    rw [Uq.dividedF_natCast_apply, h2] at h
    exact h
  · have h := Uq.kashiwaraE_dividedF i hq hV hnE hnF hnl hE hK
    have e : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
    rw [e, Uq.dividedF_natCast_apply, Uq.dividedF_natCast_apply] at h
    exact h
  · exact Uq.kashiwaraE_apply_of_E_smul_eq_zero i hq hV hnE hnF hE hK

/-- On the head of a string of an integrable module the operator `f̃_i` is the generator `F_i`:
if `E_i u = 0` and `K_i u = q_i ^ l • u`, then `f̃_i u = F_i u`. -/
theorem module_snd_head (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {l : ℕ} {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    (kashiwaraOperators q R V i).1.2 u = Uq.F k q R i • u :=
  Uq.kashiwaraF_apply_of_E_smul_eq_zero i hq hV hnE hnF hE hK

/-- Along the string of a head `u` with `K_i u = q_i ^ l • u`, the operator `ẽ_i ^ m` undoes
`f̃_i ^ m` for `m ≤ l`, and `f̃_i ^ (l + 1)` kills `u`: the string has `l + 1` members. -/
theorem module_fst_pow_snd_pow (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {l : ℕ} {u : V}
    (hE : Uq.E k q R i • u = 0)
    (hK : Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u) :
    (∀ m ≤ l,
        ((kashiwaraOperators q R V i).1.1 ^ m) (((kashiwaraOperators q R V i).1.2 ^ m) u) = u) ∧
      ((kashiwaraOperators q R V i).1.2 ^ (l + 1)) u = 0 := by
  refine ⟨fun m hml => Uq.kashiwaraE_pow_kashiwaraF_pow_apply i hq hV hnE hnF hE hK hml, ?_⟩
  have h := Uq.kashiwaraF_pow_apply i hq hV hnE hnF hE hK (l + 1)
  have h2 := Uq.dividedF_natCast_apply (q := q) (R := R) i (l + 1) u
  rw [Uq.F_pow_succ_smul_eq_zero i hq hnF hE hK, smul_zero] at h2
  exact h.trans h2

/-- The pair is determined by the formulas of the source: on an integrable module, linear
operators `e`, `f` with `f (F_i^(n) u) = F_i^(n+1) u` for `n ≤ l`, `e u = 0` and
`e (F_i^(n+1) u) = F_i^(n) u` for `n + 1 ≤ l`, for all `u` with `E_i u = 0` and
`K_i u = q_i ^ l • u`, are the Kashiwara operators. -/
theorem module_unique (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (e f : Module.End k V)
    (hf : ∀ (n l : ℕ) (u : V), n ≤ l → Uq.E k q R i • u = 0 →
      Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u →
      f ((qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u) =
        (qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.F k q R i ^ (n + 1) • u)
    (he0 : ∀ (l : ℕ) (u : V), Uq.E k q R i • u = 0 →
      Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u → e u = 0)
    (he : ∀ (n l : ℕ) (u : V), n + 1 ≤ l → Uq.E k q R i • u = 0 →
      Uq.K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u →
      e ((qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.F k q R i ^ (n + 1) • u) =
        (qFactorial (q ^ C.d i) n)⁻¹ • Uq.F k q R i ^ n • u) :
    (e, f) = (kashiwaraOperators q R V i).1 :=
  Prod.ext (Uq.eq_kashiwaraE_of_strings i hq hV hnE hnF e he0 he)
    (Uq.eq_kashiwaraF_of_strings i hq hV hnE hnF f hf)

/-- On an integrable module `f̃_i` lowers the weight by the simple root `α_i` and `ẽ_i` raises it
by `α_i`; the weight `α_i` is `R.pairing i`. -/
theorem module_weight (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {wt : Λ →+ ℤ} {x : V}
    (hx : x ∈ weightSpace q R V wt) :
    (kashiwaraOperators q R V i).1.2 x ∈ weightSpace q R V (wt - R.pairing i) ∧
      (kashiwaraOperators q R V i).1.1 x ∈ weightSpace q R V (wt + R.pairing i) :=
  ⟨Uq.kashiwaraF_mem_weightSpace i hq hV hnE hnF hx,
    Uq.kashiwaraE_mem_weightSpace i hq hV hnE hnF hx⟩

/-- The same operators from the lowest vectors of the strings (Kamnitzer–Tingley, Comment 6.3):
on an integrable module, for a weight vector `w` with `F_i w = 0`, `ẽ_i (E_i^(n) w) = E_i^(n+1) w`
for every `n`, and `f̃_i (E_i^(n+1) w) = E_i^(n) w` whenever `E_i^(n+1) w ≠ 0`; here
`E_i^(n) = E_i ^ n / [n]_(q_i)!`. -/
theorem module_lowest (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) {wt : Λ →+ ℤ} {w : V}
    (hw : w ∈ weightSpace q R V wt) (hF : Uq.F k q R i • w = 0) (n : ℕ) :
    (kashiwaraOperators q R V i).1.1 ((qFactorial (q ^ C.d i) n)⁻¹ • Uq.E k q R i ^ n • w) =
        (qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.E k q R i ^ (n + 1) • w ∧
      ((qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.E k q R i ^ (n + 1) • w ≠ 0 →
        (kashiwaraOperators q R V i).1.2
            ((qFactorial (q ^ C.d i) (n + 1))⁻¹ • Uq.E k q R i ^ (n + 1) • w) =
          (qFactorial (q ^ C.d i) n)⁻¹ • Uq.E k q R i ^ n • w) := by
  have key : ∀ m : ℕ, Crystal.dividedPowerInt (q ^ C.d i) (Uq.toEnd q R V (Uq.E k q R i)) m w =
      (qFactorial (q ^ C.d i) m)⁻¹ • Uq.E k q R i ^ m • w := fun m => by
    rw [Crystal.dividedPowerInt_natCast, LinearMap.smul_apply, Uq.toEnd_pow_apply]
  have h1 := Uq.kashiwaraE_dividedPowerInt_E_of_mem_weightSpace hq i hV hnE hnF hw hF n
  have h2 := Uq.kashiwaraF_dividedPowerInt_E_of_mem_weightSpace hq i hV hnE hnF hw hF (n + 1)
  have k1 := key (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at k1
  rw [key n, k1] at h1
  have e : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
  rw [e, key (n + 1), key n] at h2
  exact ⟨h1, h2⟩

section

variable {V' : Type*} [AddCommGroup V'] [Module k V'] [Module (Uq k q R) V']
  [IsScalarTower k (Uq k q R) V']

/-- The operators are natural: a homomorphism of integrable modules commutes with `ẽ_i` and with
`f̃_i`. -/
theorem module_map (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (φ : V →ₗ[Uq k q R] V') (x : V) :
    (kashiwaraOperators q R V' i).1.1 (φ x) = φ ((kashiwaraOperators q R V i).1.1 x) ∧
      (kashiwaraOperators q R V' i).1.2 (φ x) = φ ((kashiwaraOperators q R V i).1.2 x) :=
  ⟨Uq.kashiwaraE_map i hq hV hnE hnF hV' hnE' hnF' φ x,
    Uq.kashiwaraF_map i hq hV hnE hnF hV' hnE' hnF' φ x⟩

/-- An integrable module that is not a highest weight module: the product of two integrable
modules is integrable, and its Kashiwara operators act on each factor. -/
theorem module_prod (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V) (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (hV' : IsTypeOne q R V')
    (hnE' : ∀ v : V', ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF' : ∀ v : V', ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (x : V × V') :
    IsTypeOne q R (V × V') ∧
      (kashiwaraOperators q R (V × V') i).1.1 x =
        ((kashiwaraOperators q R V i).1.1 x.1, (kashiwaraOperators q R V' i).1.1 x.2) ∧
      (kashiwaraOperators q R (V × V') i).1.2 x =
        ((kashiwaraOperators q R V i).1.2 x.1, (kashiwaraOperators q R V' i).1.2 x.2) :=
  ⟨hV.prod hV', Uq.kashiwaraE_prod i hq hV hnE hnF hV' hnE' hnF' x,
    Uq.kashiwaraF_prod i hq hV hnE hnF hV' hnE' hnF' x⟩

end

/-- Outside the domain of the source: if a quantum factorial `[m]_(q_i)!` vanishes, then `q_i` is
a root of unity and both components of the pair are zero, on every module. -/
theorem module_eq_zero_of_qFactorial_eq_zero (i : I) {m : ℕ}
    (h : qFactorial (q ^ C.d i) m = 0) :
    (∃ N : ℕ, 0 < N ∧ ((q ^ C.d i : kˣ) : k) ^ N = 1) ∧ (kashiwaraOperators q R V i).1 = (0, 0) :=
  ⟨exists_pow_eq_one_of_qFactorial_eq_zero _ h,
    Prod.ext (Uq.stringShift_eq_zero_of_qFactorial_eq_zero i h (-1))
      (Uq.stringShift_eq_zero_of_qFactorial_eq_zero i h 1)⟩

end Generic

section NegativePart

open LusztigAlgebraB

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The string decomposition of the negative part: every element of `f` is in exactly one way a
finite sum `∑ n, θ_i^(n) u_n` with `e'_i (u_n) = 0`.  So the value `0` kept for a failing
decomposition is never used there. -/
theorem negPart_string_decomposition (i : I) : Function.Bijective (stringSum C i 0) :=
  stringSum_bijective C i

/-- The defining formulas of the source on the negative part.  Let `u_n`, for `n` in a finite
set, be elements of `f` with `e'_i (u_n) = 0`.  Then
`f̃_i (∑ n, θ_i^(n) u_n) = ∑ n, θ_i^(n+1) u_n` and
`ẽ_i (∑ n, θ_i^(n) u_n) = ∑ n ≥ 1, θ_i^(n-1) u_n`, where `θ_i^(n) = θ_i ^ n / [n]_(q_i)!`. -/
theorem negPart_sum_strings (i : I) (s : Finset ℕ) (u : ℕ → LusztigAlgebraB C)
    (hu : ∀ n ∈ s, der C i (u n) = 0) :
    (kashiwaraOperators q R V i).2.2
        (∑ n ∈ s,
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) n * u n) =
      ∑ n ∈ s,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) (n + 1) * u n ∧
    (kashiwaraOperators q R V i).2.1
        (∑ n ∈ s,
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) n * u n) =
      ∑ n ∈ s.erase 0,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) (n - 1) * u n := by
  refine ⟨?_, ?_⟩
  · change kashiwaraF C i _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun n hn => kashiwaraF_dividedPower_mul C i n (hu n hn)
  · change kashiwaraE C i _ = _
    rw [map_sum]
    have hs : ∀ n ∈ s.erase 0,
        kashiwaraE C i
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (theta C i) n * u n) =
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) (n - 1) * u n := fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hn)
      exact kashiwaraE_dividedPower_succ_mul C i m (hu _ (Finset.mem_of_mem_erase hn))
    by_cases h0 : 0 ∈ s
    · rw [← Finset.add_sum_erase s _ h0, dividedPower_zero, one_mul,
        kashiwaraE_apply_of_der_eq_zero C i (hu 0 h0), zero_add]
      exact Finset.sum_congr rfl hs
    · rw [Finset.erase_eq_of_notMem h0] at hs ⊢
      exact Finset.sum_congr rfl hs

/-- The pair of the negative part is determined by the formulas of the source: linear operators
`e`, `f` of `f` with `f (θ_i^(n) u) = θ_i^(n+1) u`, `e u = 0` and `e (θ_i^(n+1) u) = θ_i^(n) u`
for all `u` with `e'_i (u) = 0` are the Kashiwara operators. -/
theorem negPart_unique (i : I) (e f : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
    (hf : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      f (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u)
    (he0 : ∀ u : LusztigAlgebraB C, der C i u = 0 → e u = 0)
    (he : ∀ (n : ℕ) (u : LusztigAlgebraB C), der C i u = 0 →
      e (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1) * u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u) :
    (e, f) = (kashiwaraOperators q R V i).2 :=
  Prod.ext (eq_kashiwaraE C i e he0 he) (eq_kashiwaraF C i f hf)

/-- On the negative part `ẽ_i f̃_i = 1`, so `f̃_i` is injective, and `ẽ_i` kills exactly the
elements killed by `e'_i`. -/
theorem negPart_fst_snd (i : I) :
    (∀ x : LusztigAlgebraB C,
      (kashiwaraOperators q R V i).2.1 ((kashiwaraOperators q R V i).2.2 x) = x) ∧
    Function.Injective (kashiwaraOperators q R V i).2.2 ∧
    ∀ x : LusztigAlgebraB C, (kashiwaraOperators q R V i).2.1 x = 0 ↔ der C i x = 0 :=
  ⟨kashiwaraE_kashiwaraF_apply C i, kashiwaraF_injective C i, kashiwaraE_eq_zero_iff C i⟩

/-- The string through `1`: `f̃_i ^ n 1 = θ_i^(n)`, `ẽ_i θ_i^(n+1) = θ_i^(n)` and `ẽ_i 1 = 0`. -/
theorem negPart_string_one (i : I) (n : ℕ) :
    ((kashiwaraOperators q R V i).2.2 ^ n) 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∧
    (kashiwaraOperators q R V i).2.1
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (n + 1)) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∧
    (kashiwaraOperators q R V i).2.1 (1 : LusztigAlgebraB C) = 0 :=
  ⟨kashiwaraF_pow_one C i n, kashiwaraE_dividedPower_succ C i n, kashiwaraE_one C i⟩

/-- On the generators: `f̃_i θ_i = θ_i ^ 2 / (q_i + q_i⁻¹)` and `ẽ_i (θ_i ^ 2) = (q_i + q_i⁻¹) θ_i`,
and for `j ≠ i`, `f̃_i θ_j = θ_i θ_j`, `ẽ_i θ_j = 0` and `ẽ_i (θ_j θ_i) = q ^ (-i·j) θ_j`. -/
theorem negPart_theta (i : I) :
    (kashiwaraOperators q R V i).2.2 (theta C i) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ • theta C i ^ 2 ∧
    (kashiwaraOperators q R V i).2.1 (theta C i ^ 2) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) • theta C i ∧
    ∀ j : I, j ≠ i →
      (kashiwaraOperators q R V i).2.2 (theta C j) = theta C i * theta C j ∧
      (kashiwaraOperators q R V i).2.1 (theta C j) = 0 ∧
      (kashiwaraOperators q R V i).2.1 (theta C j * theta C i) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • theta C j := by
  refine ⟨?_, ?_, fun j h => ⟨kashiwaraF_theta_of_ne C h, kashiwaraE_theta_of_ne C h,
    kashiwaraE_theta_mul_theta_of_ne' C h⟩⟩
  · change kashiwaraF C i (theta C i) = _
    rw [kashiwaraF_theta, dividedPower_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0]
  · change kashiwaraE C i (theta C i ^ 2) = _
    rw [kashiwaraE_theta_sq, qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0]

/-- The operators of the negative part are not the naive ones: `ẽ_i` is not the twisted
derivation `e'_i`, and `f̃_i` is not left multiplication by `θ_i`. -/
theorem negPart_ne (i : I) :
    (kashiwaraOperators q R V i).2.1 ≠ der C i ∧
      (kashiwaraOperators q R V i).2.2 ≠ LinearMap.mulLeft (RatFunc ℚ) (theta C i) :=
  ⟨kashiwaraE_ne_der C i, kashiwaraF_ne_mulLeft C i⟩

/-- On the negative part `f̃_i` maps the weight space `f_ν` into `f_(ν+i)` and `ẽ_i` maps
`f_(ν+i)` into `f_ν`. -/
theorem negPart_weight (i : I) (ν : I →₀ ℕ) :
    (∀ x ∈ LusztigAlgebraB.weightSpace C ν,
      (kashiwaraOperators q R V i).2.2 x ∈ LusztigAlgebraB.weightSpace C (ν + Finsupp.single i 1)) ∧
    ∀ x ∈ LusztigAlgebraB.weightSpace C (ν + Finsupp.single i 1),
      (kashiwaraOperators q R V i).2.1 x ∈ LusztigAlgebraB.weightSpace C ν :=
  ⟨fun _ hx => kashiwaraF_mem_weightSpace C i hx, fun _ hx => kashiwaraE_mem_weightSpace C i hx⟩

/-- The twisted derivation `e'_i` of the negative part is the one of the source.  In the quantum
group over `ℚ(q)`, for every noncommutative polynomial `P` in the generators `F_j`,
`E_i P - P E_i = (K_i e''_i (P) - K_i⁻¹ e'_i (P)) / (q_i - q_i⁻¹)`, where `e'_i` is the
derivation `LusztigFree.der C i` of the free algebra, of which `LusztigAlgebraB.der C i` is the
class, and `e''_i` is its conjugate by the bar involution. -/
theorem negPart_commutator (R : LatticeDatum C Λ) (i : I) (P : FreeAlgebra (RatFunc ℚ) I) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i *
          FreeAlgebra.lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P -
        FreeAlgebra.lift (RatFunc ℚ)
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P *
          Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.bar (LusztigFree.der C i (LusztigFree.bar P))) -
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (-R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.der C i P)) ∧
    der C i (mk C P) = mk C (LusztigFree.der C i P) :=
  ⟨Uq.E_mul_lift_F_sub R i P, der_mk C i P⟩

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`): `ẽ_0 (θ_1 θ_0) = q θ_1`, and the operators `f̃_0`
and `f̃_1` do not commute. -/
theorem negPart_typeA_two
    {V : Type*} [AddCommGroup V] [Module k V]
    {R : LatticeDatum (CartanDatum.typeA 2) Λ} [Module (Uq k q R) V]
    [IsScalarTower k (Uq k q R) V] :
    (kashiwaraOperators q R V 0).2.1
        (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 ∧
    (kashiwaraOperators q R V 0).2.2 ((kashiwaraOperators q R V 1).2.2 1) ≠
      (kashiwaraOperators q R V 1).2.2 ((kashiwaraOperators q R V 0).2.2 1) := by
  refine ⟨?_, kashiwaraF_kashiwaraF_one_ne (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
    (by rw [typeA_two_pairing_zero_one]; decide)⟩
  have h := kashiwaraE_theta_mul_theta_of_ne' (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
  rwa [typeA_two_pairing_zero_one, neg_neg, zpow_one] at h

end NegativePart

section HighestWeight

open IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The integrable highest weight module `V(λ)` is in the domain of the source: it is of type 1,
the generators `E_i` and `F_i` act on it locally nilpotently, and `q = RatFunc.X` is not a root
of unity. -/
theorem integrableModule_integrable (i : I) :
    IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) ∧
      (∀ x : IntegrableModule W lam hlam, ∃ N : ℕ,
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
          x = 0) ∧
      (∀ x : IntegrableModule W lam hlam, ∃ N : ℕ,
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ N •
          x = 0) ∧
      ∀ m : ℤ, m ≠ 0 → Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m ≠ 1 :=
  ⟨RootForm.isTypeOne_uqModule C (labels W lam) W.torusDatum (eval_torus_root W lam hlam),
    RootForm.exists_E_pow_uqModule_smul_eq_zero C (labels W lam) W.torusDatum
      (eval_torus_root W lam hlam) i,
    RootForm.exists_F_pow_uqModule_smul_eq_zero C (labels W lam) W.torusDatum
      (eval_torus_root W lam hlam) i,
    mk0_X_zpow_ne_one⟩

/-- On the highest weight vector: `ẽ_i u_λ = 0` and `f̃_i u_λ = F_i u_λ`. -/
theorem module_vector (i : I) :
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.1 (vector W lam hlam) = 0 ∧
      (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 (vector W lam hlam) =
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
          vector W lam hlam :=
  ⟨(LinearMap.congr_fun (congrFun (kashiwaraE_eq W lam hlam) i) (vector W lam hlam)).trans
      (RootForm.kashiwaraE_vector C (labels W lam) i),
    ((LinearMap.congr_fun (congrFun (kashiwaraF_eq W lam hlam) i) (vector W lam hlam)).trans
      (RootForm.kashiwaraF_vector C (labels W lam) i)).trans
      (uqModule_F_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i _).symm⟩

/-- The string through the highest weight vector: `f̃_i ^ k u_λ = F_i ^ k u_λ / [k]_(q_i)!`. -/
theorem module_snd_pow_vector (i : I) (k : ℕ) :
    ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ k) (vector W lam hlam) =
      (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k)⁻¹ •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ k •
          vector W lam hlam := by
  have h1 : (RootForm.kashiwaraF C (labels W lam) i ^ k) (RootForm.vector C (labels W lam)) =
      (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k)⁻¹ •
        LusztigAlgebraB.theta C i ^ k • RootForm.vector C (labels W lam) := by
    rw [RootForm.kashiwaraF_pow_vector, dividedPower_eq_inv_smul, smul_assoc]
  exact ((congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
      (T ^ k) (vector W lam hlam)) (congrFun (kashiwaraF_eq W lam hlam) i)).trans h1).trans
    (congrArg (fun x : IntegrableModule W lam hlam =>
      (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k)⁻¹ • x)
      (uqModule_F_pow_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i k _).symm)

/-- The second member of the string through the highest weight vector is
`f̃_i ^ 2 u_λ = F_i ^ 2 u_λ / (q_i + q_i⁻¹)`, not `F_i ^ 2 u_λ`. -/
theorem module_snd_pow_two_vector (i : I) :
    ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ 2) (vector W lam hlam) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i ^ 2 •
          vector W lam hlam :=
  ((congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
      (T ^ 2) (vector W lam hlam)) (congrFun (kashiwaraF_eq W lam hlam) i)).trans
    (RootForm.kashiwaraF_pow_two_vector C (labels W lam) i)).trans
    (congrArg (fun x : IntegrableModule W lam hlam =>
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ • x)
      (uqModule_F_pow_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i 2 _).symm)

/-- The string through the highest weight vector has `⟨h_i, λ⟩ + 1` members: `f̃_i ^ k u_λ ≠ 0`
for `k ≤ ⟨h_i, λ⟩`, and `f̃_i ^ (⟨h_i, λ⟩ + 1) u_λ = 0`. -/
theorem module_snd_pow_vector_ne_zero (i : I) :
    (∀ k : ℕ, (k : ℤ) ≤ W.coroot i lam →
      ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ k) (vector W lam hlam) ≠ 0) ∧
    ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ ((W.coroot i lam).toNat + 1)) (vector W lam hlam) =
      0 :=
  ⟨fun k hk h => RootForm.kashiwaraF_pow_vector_ne_zero C (labels W lam) i
      ((le_labels_iff W hlam i k).mpr hk)
      ((congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
        (T ^ k) (vector W lam hlam)) (congrFun (kashiwaraF_eq W lam hlam) i)).symm.trans h),
    (congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
        (T ^ ((W.coroot i lam).toNat + 1)) (vector W lam hlam))
        (congrFun (kashiwaraF_eq W lam hlam) i)).trans
      (RootForm.kashiwaraF_pow_vector_eq_zero C (labels W lam) i)⟩

/-- Along the string through the highest weight vector `ẽ_i` undoes `f̃_i`:
`ẽ_i (f̃_i ^ (k + 1) u_λ) = f̃_i ^ k u_λ` for `k < ⟨h_i, λ⟩`. -/
theorem module_fst_snd_pow_vector (i : I) (k : ℕ) (hk : (k : ℤ) < W.coroot i lam) :
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.1
      (((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ (k + 1)) (vector W lam hlam)) =
      ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ k) (vector W lam hlam) := by
  have hk' : k < labels W lam i := by
    have h := (le_labels_iff W hlam i (k + 1)).mpr (by push_cast; omega)
    omega
  have hE := congrFun (kashiwaraE_eq W lam hlam) i
  have hF := congrFun (kashiwaraF_eq W lam hlam) i
  exact ((congrArg₂ (fun S T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
      S ((T ^ (k + 1)) (vector W lam hlam))) hE hF).trans
    (RootForm.kashiwaraE_kashiwaraF_pow_vector C (labels W lam) i hk')).trans
    (congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) =>
      (T ^ k) (vector W lam hlam)) hF).symm

/-- The Kashiwara operators are not the generators: for `⟨h_i, λ⟩ ≥ 2` the operator `f̃_i` is not
the action of `F_i` and `ẽ_i` is not the action of `E_i`. -/
theorem module_ne_generators (i : I) (hn : 2 ≤ W.coroot i lam) :
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ≠
      Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i) ∧
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.1 ≠
      Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          i) := by
  have h2 : 2 ≤ labels W lam i := (le_labels_iff W hlam i 2).mpr hn
  refine ⟨fun h => RootForm.kashiwaraF_ne_opF C (labels W lam) i h2 ?_,
    fun h => RootForm.kashiwaraE_ne_opE C (labels W lam) i h2 ?_⟩
  · refine ((congrFun (kashiwaraF_eq W lam hlam) i).symm.trans h).trans ?_
    exact LinearMap.ext fun x =>
      uqModule_F_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i x
  · refine ((congrFun (kashiwaraE_eq W lam hlam) i).symm.trans h).trans ?_
    exact LinearMap.ext fun x =>
      uqModule_E_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i x

/-- On the vectors `F_j u_λ` with `j ≠ i`, which are heads of `i`-strings:
`ẽ_i (F_j u_λ) = 0` and `f̃_i (F_j u_λ) = F_i F_j u_λ`. -/
theorem module_F_smul_vector_of_ne (i j : I) (h : j ≠ i) :
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.1
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
        vector W lam hlam) = 0 ∧
    (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
        vector W lam hlam) =
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
          vector W lam hlam := by
  have hj : Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
      vector W lam hlam = LusztigAlgebraB.theta C j • vector W lam hlam :=
    uqModule_F_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) j _
  have hi : Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
      LusztigAlgebraB.theta C j • vector W lam hlam =
      LusztigAlgebraB.theta C i • LusztigAlgebraB.theta C j • vector W lam hlam :=
    uqModule_F_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i _
  rw [hj, hi]
  exact ⟨(LinearMap.congr_fun (congrFun (kashiwaraE_eq W lam hlam) i) _).trans
      (RootForm.kashiwaraE_theta_smul_vector_of_ne C (labels W lam) h),
    ((LinearMap.congr_fun (congrFun (kashiwaraF_eq W lam hlam) i) _).trans
      (RootForm.kashiwaraF_theta_smul_vector_of_ne C (labels W lam) h)).trans (mul_smul _ _ _)⟩

/-- Quantum `sl₂`, the module `V(N)`: the powers `f̃ ^ k u`, `k ≤ N`, of the highest weight vector
are non-zero, `f̃ ^ (N + 1) u = 0`, and `ẽ (f̃ ^ (k + 1) u) = f̃ ^ k u` for `k < N`. -/
theorem sl2_module (N : ℕ) (hN : WeightLattice.sl2.IsDominant (N : ℤ)) :
    (∀ k ≤ N, ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum (IntegrableModule WeightLattice.sl2 (N : ℤ) hN) 0).1.2 ^ k)
        (vector WeightLattice.sl2 (N : ℤ) hN) ≠ 0) ∧
    ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum (IntegrableModule WeightLattice.sl2 (N : ℤ) hN) 0).1.2 ^
          (N + 1))
        (vector WeightLattice.sl2 (N : ℤ) hN) = 0 ∧
    ∀ k < N, (kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum (IntegrableModule WeightLattice.sl2 (N : ℤ) hN) 0).1.1
      (((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum (IntegrableModule WeightLattice.sl2 (N : ℤ) hN) 0).1.2 ^
          (k + 1))
        (vector WeightLattice.sl2 (N : ℤ) hN)) =
      ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        WeightLattice.sl2.torusDatum (IntegrableModule WeightLattice.sl2 (N : ℤ) hN) 0).1.2 ^ k)
        (vector WeightLattice.sl2 (N : ℤ) hN) := by
  have hc : WeightLattice.sl2.coroot 0 (N : ℤ) = N := rfl
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
  · exact (module_snd_pow_vector_ne_zero WeightLattice.sl2 (N : ℤ) hN 0).1 k
      (by rw [hc]; exact_mod_cast hk)
  · have h := (module_snd_pow_vector_ne_zero WeightLattice.sl2 (N : ℤ) hN 0).2
    rwa [hc, Int.toNat_natCast] at h
  · exact module_fst_snd_pow_vector WeightLattice.sl2 (N : ℤ) hN 0 k
      (by rw [hc]; exact_mod_cast hk)

/-- The two places agree along the string of the highest weight vector: the string through `1`
of the negative part acts on `u_λ` as the string through `u_λ` of the module,
`(f̃_i ^ k 1) • u_λ = f̃_i ^ k u_λ`. -/
theorem negPart_pow_one_smul_vector (i : I) (k : ℕ) :
    ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).2.2 ^ k) 1 • vector W lam hlam =
      ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i).1.2 ^ k) (vector W lam hlam) := by
  have h1 : ((kashiwaraOperators (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum (IntegrableModule W lam hlam) i).2.2 ^ k) 1 =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k :=
    LusztigAlgebraB.kashiwaraF_pow_one C i k
  rw [h1, module_snd_pow_vector, dividedPower_eq_inv_smul, smul_assoc]
  exact congrArg (fun x : IntegrableModule W lam hlam =>
      (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k)⁻¹ • x)
    (uqModule_F_pow_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i k _).symm

end HighestWeight

end KashiwaraPairSanity

end QuantumGroup
